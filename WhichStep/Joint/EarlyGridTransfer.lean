module

public import WhichStep.Joint.EarlyGrid

/-! # Transferring between posterior row laws and joint laws of group grids

The group grids are coupled through the common draw of a row. In the reverse direction
the marginal LP conditional answers at the owner of a history give joint LP variables
with the prescribed grid law. This leaves the earlier law independent of the row.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyGrid

open Basic.Sequence Basic.Probability PassGrid EarlySlots
open Classical

variable {X Z V H : Type} {T m : ℕ}

/-- Marking each group before joining costs at most marking the entire union. -/
private theorem join_le [Fintype H] [DecidableEq H] [Nonempty H] {f : H → V → ℝ → ℝ}
    (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b))
    (B : X → Finset H) (A : Finset X) (u : H → V) :
    area (join A (fun i => mark m (mask (B i) f) u)) ≤ area (mark m (mask (A.biUnion B) f) u) := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => Nat.cast_le.mpr ?_)
    (sq_nonneg _)
  change (A.sup fun i => (mark m (mask (B i) f) u).val j) ≤
    (mark m (mask (A.biUnion B) f) u).val j
  refine Finset.sup_le fun i hi => ?_
  rw [Fin.le_def, mark_val hm (mask_profile hf (B i)), height_highest]
  refine Finset.sup'_le _ _ fun h _ => ?_
  by_cases hb : h ∈ B i
  · have hu := Finset.mem_biUnion.mpr ⟨i, hi, hb⟩
    simpa only [height, mask, ite_eq_left hb, ite_eq_left hu] using
      (bounds hm (mask_profile hf (A.biUnion B))).1 u h j
  · simp [height, mask, hb]

variable [Fintype V] [Inhabited V] {K : TokenKernel V} {s : Fin T → V} {r : Fin T}
  {B : X → Finset (Fin r → V)} {f : (Fin r → V) → V → ℝ → ℝ}
  [Fintype X] [DecidableEq X] [Fintype Z]

/-- Each row law produces one joint law of grids working for every early law. -/
theorem upper (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b))
    (B : X → Finset (Fin r → V)) (S : Z → Finset X)
    {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q) :
    ∃ w, Admits (feasible K s r m B f) w ∧ ∀ p, IsProbVec p →
      vectorCost p (cost m S) w ≤ rowCost B S p f q + 2 / m := by
  let M (u : StepRow V r) (x : X) := mark m (mask (B x) f) u
  refine ⟨pushMass M q, ⟨isProbVec_pushMass M hq.law, fun x => ?_⟩, fun p hp => ?_⟩
  · rw [pushMass_comp]
    exact hq.envelopes_mark (mark := mark m (mask (B x) f)) (bounds hm (mask_profile hf (B x))).1
  calc
    _ ≤ ∑ z, p z * ∑ u, q u * (value (mask ((S z).biUnion B) f) u + 2 / m) := by
      unfold vectorCost
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg z)
      rw [pushMass_integral]
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hq.law.nonneg u)
      exact (join_le hm hf B (S z) u).trans
        ((bounds hm (mask_profile hf ((S z).biUnion B))).2.2 u)
    _ = _ := by
      simp only [rowCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.law.sum_eq_one,
        hp.sum_eq_one, one_mul]

/-- A vector covers an answer if it does so in each group containing the history. -/
private def covers (B : X → Finset H) (f : H → V → ℝ → ℝ)
    (h : H) (b : V) (y : X → Grid m) : Prop :=
  ∀ x, h ∈ B x → fits f h b (y x)

variable [Nonempty X] {w : (X → Grid m) → ℝ}

omit [Inhabited V] in
/-- Lift the group LP witnesses to one LP on grid vectors. At a covered history use
the conditional answer masses of its unique group. Elsewhere any group suffices. -/
private theorem lift_lp (disj : Pairwise (fun x y => Disjoint (B x) (B y)))
    (hw : Admits (feasible K s r m B f) w) :
    ∃ J, EnvelopeLP K s r (covers B f) w J := by
  have owner (h : Fin r → V) : ∃ i, ∀ x, h ∈ B x → x = i := by
    by_cases hit : ∃ i, h ∈ B i
    · obtain ⟨i, hi⟩ := hit
      exact ⟨i, fun x hx => by_contra fun ne => Finset.disjoint_left.mp (disj ne) hx hi⟩
    exact ⟨Classical.arbitrary X, fun x hx => (hit ⟨x, hx⟩).elim⟩
  choose i owned using owner
  let W (x : X) := pushMass (fun y : X → Grid m => y x) w
  have all (x : X) : ∃ a, EnvelopeLP K s r (fits (mask (B x) f)) (W x) a := hw.2 x
  choose a lp using all
  let J (y : X → Grid m) h b := w y * (a (i h) (y (i h)) h b / W (i h) (y (i h)))
  have marg (h b) : ∑ y, J y h b = ∑ e, a (i h) e h b := by
    unfold J
    rw [← pushMass_integral (fun y => y (i h)) w (fun e => a (i h) e h b / W (i h) e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases zero : W (i h) e = 0
    · have le : a (i h) e h b ≤ W (i h) e :=
        (Finset.single_le_sum (fun c _ => (lp (i h)).nonneg e h c)
          (Finset.mem_univ b)).trans_eq ((lp (i h)).total e h)
      simp [le_antisymm (le.trans_eq zero) ((lp (i h)).nonneg e h b)]
    exact mul_div_cancel₀ _ zero
  refine ⟨J, hw.1, fun y h b => mul_nonneg (hw.1.nonneg y)
    (div_nonneg ((lp (i h)).nonneg _ h b) ((lp (i h)).law.nonneg _)), ?_, ?_, ?_, ?_⟩
  · intro y h
    unfold J
    rw [← Finset.mul_sum, ← Finset.sum_div, (lp (i h)).total]
    by_cases zero : w y = 0
    · simp [zero]
    have pos : 0 < W (i h) (y (i h)) :=
      (lt_of_le_of_ne (hw.1.nonneg y) (Ne.symm zero)).trans_le
        (le_pushMass_apply hw.1.nonneg (fun y => y (i h)) y)
    rw [div_self pos.ne', mul_one]
  · intro y b ne
    simp [J, (lp (i (past s r))).recorded _ b ne]
  · intro h b
    rw [marg]
    exact (lp (i h)).cap h b
  · intro y h b no
    have fail : ¬ fits (mask (B (i h)) f) h b (y (i h)) := by
      intro yes
      apply no
      intro x hx
      have eq := owned h x hx
      subst x
      simpa only [fits, height, mask, ite_eq_left hx] using yes
    simp [J, (lp (i h)).cover _ h b fail]

omit [Fintype V] [Inhabited V] [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem join_covers [Fintype H] [DecidableEq H] [Nonempty H]
    {f : H → V → ℝ → ℝ} {B : X → Finset H}
    (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b)) (A : Finset X)
    (u : H → V) (y : X → Grid m) (ok : ∀ h, covers B f h (u h) y) :
    value (mask (A.biUnion B) f) u ≤ area (join A y) := by
  refine (bounds hm (mask_profile hf (A.biUnion B))).2.1 u _ fun h j => ?_
  by_cases hu : h ∈ A.biUnion B
  · obtain ⟨x, hx, mem⟩ := Finset.mem_biUnion.mp hu
    have le : (y x).val j ≤ (join A y).val j := Finset.le_sup (f := fun i => (y i).val j) hx
    simpa only [height, mask, ite_eq_left hu] using (ok h x mem j).trans (Fin.le_def.mp le)
  · simp [height, mask, hu]

private theorem swap {U : Type} [Fintype U] (p : Z → ℝ) (q : U → ℝ) (F : Z → U → ℝ) :
    (∑ z, p z * ∑ u, q u * F z u) = ∑ u, q u * ∑ z, p z * F z u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

/-- One posterior row suffices for all prior answers with no increase in expected cost. -/
theorem lower (hm : 0 < m) (hf : ∀ h b, IsProfile (f h b))
    (disj : Pairwise (fun x y => Disjoint (B x) (B y))) (S : Z → Finset X)
    (hw : Admits (feasible K s r m B f) w) (p : Z → ℝ) (hp : IsProbVec p) :
    ∃ q, PosteriorRow K s r q ∧ rowCost B S p f q ≤ vectorCost p (cost m S) w := by
  obtain ⟨J, lp⟩ := lift_lp disj hw
  let F (z : Z) := value (mask ((S z).biUnion B) f)
  obtain ⟨q, hq, le⟩ := lp.realize (fun u => ∑ z, p z * F z u)
    (fun y => ∑ z, p z * cost m S z y) (fun u y ok => Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (join_covers hm hf (S z) u y ok) (hp.nonneg z))
  refine ⟨q, hq, ?_⟩
  rw [rowCost, vectorCost, swap p q F, swap p w (cost m S)]
  exact le

theorem transfers : Transfers := by
  intro X Z V _ _ _ _ _ _ T m K s r B f hm hf disj S
  exact ⟨fun _ hq => upper hm hf B S hq, fun _ hw => lower hm hf disj S hw⟩

end WhichStep.Joint.EarlyGrid
