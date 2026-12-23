module

public import WhichStep.Structural.GallowNetworks

/-! # Omitting one copy in Gallow's theory

Suppose each reader of a variable reads all its parents directly as well. In the network of
all paths with this variable fixed, every outside path between network variables must enter
the fixed variable immediately and leave it on the last step.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical
namespace RestWitness

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {z x y : κ} {w : W z}

/-- Remove a visit to the fixed variable by taking the direct arrow instead. -/
theorem skip_path (cut : ∀ j k, Reads N u z j → Reads N u k z → Reads N u k j)
    {a b : κ} (p : Relation.TransGen (Arrow N u) a b) (last : b ≠ z) :
    Relation.TransGen (Arrow (N.fix z w) u) a b := by
  let R := Arrow (N.fix z w) u
  have step : ∀ i j, Arrow N u i j → j ≠ z → R i j :=
    fun _ _ h q => reads_fix.mpr ⟨q, h⟩
  have key : Relation.TransGen R a b ∨
      (b = z ∧ ∃ i, Reads N u z i ∧ (a = i ∨ Relation.TransGen R a i)) := by
    clear last
    induction p with
    | @single j h =>
      by_cases q : j = z
      · exact .inr ⟨q, _, q ▸ h, .inl rfl⟩
      · exact .inl (.single (step _ _ h q))
    | @tail i j _ h ih =>
      rcases ih with p | ⟨rfl, k, hk, p⟩
      · by_cases q : j = z
        · exact .inr ⟨q, i, q ▸ h, .inr p⟩
        · exact .inl (p.tail (step _ _ h q))
      · have ne : j ≠ i := fun q => Nat.lt_irrefl _ (q ▸ Reads.before h)
        exact .inl (path_snoc p (step _ _ (cut k j hk h) ne))
  exact key.resolve_right fun t => last t.1

/-- If the fixed variable is held at its actual value, the causal network lifts whenever
each parent and reader has an actual value more deviant than its contrast. -/
theorem lift_network (dev : Deviance W) (fin : FiniteBefore (N.fix z w))
    (actual : (N.fix z w).actual u = N.actual u) (xy : x ≠ y) (xz : x ≠ z)
    (cut : ∀ j k, Reads N u z j → Reads N u k z → Reads N u k j)
    {s : (k : κ) → W k} (ne : s y ≠ N.actual u y)
    (sol : s = (N.fix z w).solve u (setOne x (s x)))
    (parent : ∀ j, Reads N u z j → dev j (N.actual u j) (s j))
    (child : ∀ k, Reads N u k z → dev k (N.actual u k) (s k)) :
    CausalNetwork N dev u x y (allPaths (N.fix z w) u x y) s := by
  let F := N.fix z w
  let R := Arrow F u
  let n := allPaths F u x y
  have h : CausalNetwork F dev u x y n s := by
    have h := allPaths_causal fin dev xy (v := s x) (u := u)
      (fun q => ne ((congrFun sol y).trans (q.trans (congrFun actual y))))
    rw [← sol] at h
    exact h
  have edge : ∀ {i j}, n i j → j ≠ z ∧ Reads N u j i := fun p => reads_fix.mp p.1
  refine ⟨fun _ _ p => (edge p).2, h.onward, ⟨h.network.down, h.network.start,
    h.network.arrives, fun k p => ?_, fun q => ne q⟩, fun a b ha hb out => ?_⟩
  · have eq := h.network.contrast k p
    obtain ⟨i, hi⟩ := p
    unfold F at eq
    rw [actual] at eq
    exact eq.trans (fix_eqn_other (N := N) (u := u) w (edge hi).1 _)
  · have reach : x = a ∨ Relation.TransGen R x a :=
      ha.elim (fun ⟨_, p⟩ => .inr (path_snoc p.2.1 p.1)) fun ⟨_, p⟩ => p.2.1
    have tail : b = y ∨ Relation.TransGen R b y :=
      hb.elim (fun ⟨_, p⟩ => p.2.2) fun ⟨_, p⟩ => .inr (path_cons p.1 p.2.2)
    have bz : b ≠ z := by
      rcases h.parent hb with q | ⟨i, p⟩
      · exact q ▸ xz
      · exact (edge p).1
    obtain ⟨i, ⟨hi, off⟩, pi⟩ := path_first out
    have iz : i = z := by
      refine Classical.byContradiction fun q => off ⟨reads_fix.mpr ⟨q, hi⟩, reach, ?_⟩
      rcases pi with rfl | pi
      · exact tail
      have path : Relation.TransGen R i b :=
        skip_path cut (path_mono (fun _ _ h => h.1) pi) bz
      exact .inr (tail.elim (fun e => e ▸ path) path.trans)
    obtain ⟨j, ⟨hj, off'⟩, pj⟩ := path_last out
    have jz : j = z := by
      refine Classical.byContradiction fun q => off' ⟨reads_fix.mpr ⟨bz, hj⟩, ?_, tail⟩
      rcases pj with rfl | pj
      · exact reach
      have path : Relation.TransGen R a j :=
        skip_path cut (path_mono (fun _ _ h => h.1) pj) q
      exact .inr (reach.elim (fun e => e ▸ path) fun p => p.trans path)
    exact ⟨parent a (iz ▸ hi), child b (jz ▸ hj)⟩

end

end RestWitness

end WhichStep.Structural
