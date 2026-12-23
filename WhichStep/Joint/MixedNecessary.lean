module

public import WhichStep.Joint.MixedPath

/-! # Reading the two table conditions from a minimal cause -/

@[expose] public section

namespace WhichStep.Joint.Mixed

open Basic.Sequence Basic.Probability Structural

variable {V : Type} [Inhabited V] {T : ℕ} {ν : Type} {W : ν → Type} {K : TokenKernel V}
  {s : Fin T → V} {g : List V → Bool} {u : List V → V}
  {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)} {D : Finset (Fin T)}
  {A : ν → Prop}

/-- The original and switched settings share the same recorded holds. The
minimality of the old part follows by fixing the added settings of a witness. -/
theorem read_minimum [Nontrivial V]
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (honest : Honest K g N) (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (cause : Version.modified.Cause N u (Sum.elim (group D) A) (.inl none)) :
    ∃ d : Act (Sum.elim (Value V (T := T)) W), Settings N u A d ∧
      MinimalAt s g (table N u d) D := by
  obtain ⟨d, budget, win⟩ := cause.2.1
  have allowed : Settings N u A d := fun a => budget (.inr a)
  refine ⟨d, allowed, path_of_win ref honest valid fail (follows ref) budget win, ?_⟩
  intro E sub pass i hi
  have smaller := win_of_path ref honest valid fail (follows ref) allowed pass
  have incl : ∀ k, Sum.elim (group E) A k → Sum.elim (group D) A k := by
    rintro ((_ | j) | a) mem
    · exact False.elim mem
    · exact sub mem
    · exact mem
  exact cause.2.2 _ incl smaller (.inl (some i)) hi

omit [Inhabited V] in
/-- Any successful old intervention would persist in the refinement, so
an extra field in a minimal cause excludes the old pass. -/
theorem old_loses
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (cause : Version.modified.Cause N u (Sum.elim (group D) A) (.inl none))
    (member : ∃ a, A a) : ¬ Pass g D u := by
  obtain ⟨a, ha⟩ := member
  intro pass
  have oldPass := passes_persists (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) inl_inj N (model T g) ref u none (group D) pass
  have incl : ∀ k, old (group D) k → Sum.elim (group D) A k := by
    rintro _ ⟨j, mem, rfl⟩
    exact mem
  obtain ⟨j, _, eq⟩ := cause.2.2 _ incl oldPass (.inr a) ha
  cases eq

theorem necessary [Fintype V] [Nontrivial V]
    (hK : IsRowStochastic K) (hs : Observed K s) (fail : g (List.ofFn s) = false)
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g)) (honest : Honest K g N)
    {mixed : Bool} (possible : PossibleOnRun K s (Projects N D mixed)) :
    ProjectionTest K s g D mixed := by
  obtain ⟨u, valid, C, cause, proj, extra⟩ := (possible_iff hK s _).mp possible
  let A := fun a => C (.inr a)
  have eq : C = Sum.elim (group D) A := by
    funext k
    rcases k with (_ | i) | a
    · exact propext ⟨cause.1, False.elim⟩
    · exact propext (proj i)
    · rfl
  have c : Version.modified.Cause N u (Sum.elim (group D) A) (.inl none) := eq ▸ cause
  obtain ⟨d, settings, minimal⟩ := read_minimum ref honest valid fail c
  cases mixed with
  | false =>
    refine ⟨table N u d, table_legal ref honest valid ?_, minimal⟩
    exact fun a => (settings a).resolve_left fun h => Bool.false_ne_true (extra.mp ⟨a, h⟩)
  | true =>
    refine ⟨fun forced => ?_, table N u d, table_supported honest valid d, minimal⟩
    exact old_loses ref c (extra.mpr rfl)
      ((sure_iff hK s _).mp ((sure_pass hK hs fail D).mpr forced) u valid)

end WhichStep.Joint.Mixed
