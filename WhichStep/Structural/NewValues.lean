module

public import WhichStep.Structural.GallowNetworks

/-! # New names for the values

A model stays the same if the values of its variables get new names. This file says so for the
causal networks of Gallow (2021). Let `N'` be the model `N` with new names for the values
(`NewValues`). Suppose that one new value is more deviant than another one exactly if this holds for
the old values. Then `N` and `N'` have the same causes (`NewValues.cause`). They also refine the
same models (`NewValues.refines`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W W' : κ → Type}

/-- **New names for the values.** The model `N'` is the model `N`, in which the value `v` of the
variable `k` is now called `to k v`. The map `back` finds the old name. -/
structure NewValues (to : (k : κ) → W k → W' k) (back : (k : κ) → W' k → W k)
    (N' : Model U κ W') (N : Model U κ W) : Prop where
  /-- From an old name to the new one and back. -/
  back_to : ∀ k v, back k (to k v) = v
  /-- From a new name to the old one and back. -/
  to_back : ∀ k v, to k (back k v) = v
  /-- The variables have the same order. -/
  rank : ∀ k, N'.rank k = N.rank k
  /-- The equations are the same, up to the names of the values. -/
  eqn : ∀ u k (s : (k : κ) → W k),
    N'.eqn u k (fun j _ => to j (s j)) = to k (N.eqn u k fun j _ => s j)

/-- The model `N` with new names for the values. -/
def Model.withValues (N : Model U κ W) (to : (k : κ) → W k → W' k)
    (back : (k : κ) → W' k → W k) : Model U κ W' where
  rank := N.rank
  eqn u k a := to k (N.eqn u k fun j h => back j (a j h))

/-- This model is `N` with new names for the values, if the two maps are inverse to each other. -/
theorem Model.withValues_new (N : Model U κ W) {to : (k : κ) → W k → W' k}
    {back : (k : κ) → W' k → W k} (back_to : ∀ k v, back k (to k v) = v)
    (to_back : ∀ k v, to k (back k v) = v) : NewValues to back (N.withValues to back) N where
  back_to := back_to
  to_back := to_back
  rank _ := rfl
  eqn u k s := congrArg (fun a => to k (N.eqn u k a))
    (funext fun j => funext fun _ => back_to j (s j))

variable {to : (k : κ) → W k → W' k} {back : (k : κ) → W' k → W k} {N' : Model U κ W'}
  {N : Model U κ W} {u : U} {x y : κ}

/-- The old names are new names for the new ones. -/
theorem NewValues.symm (h : NewValues to back N' N) : NewValues back to N N' where
  back_to := h.to_back
  to_back := h.back_to
  rank k := (h.rank k).symm
  eqn u k s := (h.back_to k _).symm.trans (congrArg (back k)
    ((h.eqn u k fun j => back j (s j)).symm.trans
      (congrArg (N'.eqn u k) (funext fun j => funext fun _ => h.to_back j (s j)))))

/-- Different values have different new names. -/
theorem NewValues.inj (h : NewValues to back N' N) {k : κ} {v w : W k} (q : to k v = to k w) :
    v = w :=
  (h.back_to k v).symm.trans ((congrArg (back k) q).trans (h.back_to k w))

/-- Interventions have the same effects. -/
theorem NewValues.solve (h : NewValues to back N' N) (u : U) (d : Act W) (k : κ) :
    N'.solve u (fun k => (d k).map (to k)) k = to k (N.solve u d k) := by
  refine (congrFun (N'.solve_unique u _ (fun k => to k (N.solve u d k)) fun j => ?_) k).symm
  cases q : d j with
  | some v => exact congrArg (to j) (N.solve_set q)
  | none => exact (congrArg (to j) (N.solve_free q)).trans (h.eqn u j _).symm

/-- The actual values are the same. -/
theorem NewValues.actual (h : NewValues to back N' N) (u : U) (k : κ) :
    N'.actual u k = to k (N.actual u k) :=
  h.solve u (fun _ => none) k

/-- The models have the same arrows. -/
theorem NewValues.reads (h : NewValues to back N' N) {k j : κ} (r : Reads N u k j) :
    Reads N' u k j := by
  obtain ⟨s, t, same, ne⟩ := reads_iff.mp r
  exact Reads.of_states (s := fun i => to i (s i)) (s' := fun i => to i (t i))
    (fun i q => congrArg (to i) (same i q))
    fun q => ne (h.inj ((h.eqn u k s).symm.trans (q.trans (h.eqn u k t))))

/-- **Both models refine the same models.** Here `M'` is `M` with new names for its values. -/
theorem NewValues.refines {ι : Type} {e : ι → κ} {M : Model U ι fun i => W (e i)}
    {M' : Model U ι fun i => W' (e i)} (h : NewValues to back N' N)
    (old : NewValues (fun i => to (e i)) (fun i => back (e i)) M' M) (ref : Refines e N M) :
    Refines e N' M' := by
  intro u d D ⟨same, new⟩ i
  refine h.symm.inj ((h.symm.solve u D (e i)).symm.trans (Eq.trans ?_ (old.symm.solve u d i)))
  exact ref u _ _ ⟨fun i => congrArg (Option.map (back (e i))) (same i),
    fun k hk => congrArg (Option.map (back k)) (new k hk)⟩ i

/-! ## Causal networks -/

variable {dev : Deviance W} {dev' : Deviance W'}

/-- A causal network of `N` is one of `N'`, with the new names of the contrasts. -/
theorem NewValues.causal (h : NewValues to back N' N)
    (same : ∀ k v w, dev k v w → dev' k (to k v) (to k w)) {n : κ → κ → Prop}
    {c : (k : κ) → W k} (net : CausalNetwork N dev u x y n c) :
    CausalNetwork N' dev' u x y n fun k => to k (c k) := by
  refine ⟨fun j k hn => h.reads (net.arrows j k hn), net.onward,
    ⟨fun j k hn => ?_, net.network.start, net.network.arrives, fun k hk => ?_,
      fun q => net.network.differs (h.inj (q.trans (h.actual u y)))⟩, fun d r hd hr out => ?_⟩
  · rw [h.rank, h.rank]
    exact net.network.down j k hn
  · refine (congrArg (to k) (net.network.contrast k hk)).trans ((h.eqn u k _).symm.trans ?_)
    refine congrArg (N'.eqn u k) (funext fun j => funext fun _ => ?_)
    by_cases m : n j k
    · exact (congrArg (to j) (ite_eq_left m)).trans (ite_eq_left m).symm
    · exact (congrArg (to j) (ite_eq_right m)).trans
        ((h.actual u j).symm.trans (ite_eq_right m).symm)
  · have old : Outside N u n d r := path_mono (fun j k ⟨r, off⟩ => ⟨h.symm.reads r, off⟩) out
    obtain ⟨first, last⟩ := net.deviant d r hd hr old
    rw [h.actual, h.actual]
    exact ⟨same _ _ _ first, same _ _ _ last⟩

/-- A cause in `N` is one in `N'`, with the new names of the contrasts. -/
theorem NewValues.causesRather (h : NewValues to back N' N)
    (same : ∀ k v w, dev' k (to k v) (to k w) ↔ dev k v w) {v : W x} {w : W y}
    (cause : CausesRather N dev u x y v w) :
    CausesRather N' dev' u x y (to x v) (to y w) := by
  obtain ⟨n, c, net, least, hv, hw⟩ := cause
  refine ⟨n, _, h.causal (fun k v w => (same k v w).mpr) net, fun n' c' net' sub => ?_,
    congrArg (to x) hv, congrArg (to y) hw⟩
  refine least n' _ (h.symm.causal (fun k v w d => (same k _ _).mp ?_) net') sub
  rw [h.to_back, h.to_back]
  exact d

/-- **Both models have the same causes** in Gallow's theory. -/
theorem NewValues.cause (h : NewValues to back N' N)
    (same : ∀ k v w, dev' k (to k v) (to k w) ↔ dev k v w) :
    GallowCause N' dev' u x y ↔ GallowCause N dev u x y := by
  refine ⟨fun ⟨v, w, c⟩ => ⟨_, _, h.symm.causesRather (fun k v w => ?_) c⟩,
    fun ⟨v, w, c⟩ => ⟨_, _, h.causesRather same c⟩⟩
  have := same k (back k v) (back k w)
  rw [h.to_back, h.to_back] at this
  exact this.symm

end

end WhichStep.Structural
