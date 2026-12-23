module

public import WhichStep.Joint.MixedNecessary
public import WhichStep.Joint.Switch

/-! # Exact old parts of minimal causes with a transcript-only grader -/

@[expose] public section

namespace WhichStep.Joint.Mixed.Switch

open Basic.Sequence Basic.Probability Structural

variable {V : Type} {T m : ℕ} {K : TokenKernel V} {s : Fin T → V}
    {g : List V → Bool} {u w : List V → V} {D : Finset (Fin T)}
    {mixed : Bool}

local notation "N" => build T m g w

theorem needs_all {A : Fin (m+1) → Prop} {d : Act (Values T m V)}
    (allowed : Settings N u A d) (on : On d) : ∀ a, A a := by
  intro a
  rcases allowed a with ha | free | held
  · exact ha
  · cases free.symm.trans (on a)
  · have low : (N).actual u (.inr a) = false := by
      rw [Model.actual, Model.solve_free _ rfl]
      rfl
    cases low.symm.trans (Option.some.inj (held.symm.trans (on a)))

variable [Inhabited V]

/-- With the bits off, the original table is used. With the bits on,
minimality among old steps is decided at the supported table. -/
theorem cause (valid : Legal K s u) (fail : g (List.ofFn s) = false)
    (support : SupportedTable K T w) (off : mixed = true → ¬ PathAt s g u D)
    (minimal : MinimalAt s g (if mixed then w else u) D) :
    Version.modified.Cause N u (Sum.elim (group D) (fun _ => mixed = true)) (.inl none) := by
  classical
  have ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g) := refines
  have good : Honest K g N := honest support
  refine ⟨fun h => h, ?_, ?_⟩
  · let d : Act (Values T m V)
      | .inl _ => none
      | .inr _ => if mixed then some true else none
    have on : On d ↔ mixed = true := by
      constructor
      · intro all
        by_contra h
        have no : d (.inr 0) = none := by simp [d, h]
        cases no.symm.trans (all 0)
      · intro h a
        simp [d, h]
    have allowed : Settings N u (fun _ => mixed = true) d := by
      intro a
      by_cases bit : mixed = true
      · exact Or.inl bit
      · exact Or.inr (Or.inl (by simp [d, bit]))
    apply win_of_path ref good valid fail (responds d) allowed
    rw [ite_congr (propext on) (fun _ => rfl) (fun _ => rfl)]
    exact minimal.1
  · intro C sub pass
    let E := Finset.univ.filter fun i : Fin T => C (.inl (some i))
    let A := fun a => C (.inr a)
    have eq : C = Sum.elim (group E) A := by
      funext k
      rcases k with (_ | i) | a
      · exact propext ⟨fun h => sub _ h, False.elim⟩
      · exact propext (by simp [group, E])
      · rfl
    have inc : E ⊆ D := fun i h => sub (.inl (some i)) (Finset.mem_filter.mp h).2
    rw [eq] at pass
    obtain ⟨d, budget, win⟩ := pass
    have walk := path_of_win ref good valid fail (responds d) budget win
    have all : On d → ∀ a, A a := needs_all (g := g) (w := w) (u := u)
      (fun a => budget (.inr a))
    have on : On d ↔ mixed = true := by
      constructor
      · exact fun active => sub (.inr 0) (all active 0)
      · intro h
        by_contra inactive
        rw [ite_eq_right inactive] at walk
        obtain ⟨x, success, path⟩ := walk
        exact off h ⟨x, success, fun i => (path i).imp (fun mem => inc mem) id⟩
    rw [ite_congr (propext on) (fun _ => rfl) (fun _ => rfl)] at walk
    have large := minimal.2 E inc walk
    rintro ((_ | i) | a) mem
    · exact False.elim mem
    · exact (Finset.mem_filter.mp (large mem)).2
    · exact all (on.mpr mem) a

theorem build_cause [Fintype V] (hK : IsRowStochastic K) (hs : Observed K s)
    (fail : g (List.ofFn s) = false) (test : ProjectionTest K s g D mixed) (m : ℕ) :
    ∃ M : Model (List V → V) (Index T m) (Values T m V),
      Refines (Sum.inl (α := Option (Fin T))) M (model T g) ∧ Honest K g M ∧
      PossibleOnRun K s (fun u => Version.modified.Cause M u
        (Sum.elim (group D) (fun _ => mixed = true)) (.inl none)) := by
  cases mixed with
  | false =>
    obtain ⟨u, valid, small⟩ := test
    have supp : SupportedTable K T u := fun h l => (valid.1 h l).1
    exact ⟨build T m g u, refines, honest supp, (possible_iff hK s _).mpr
      ⟨u, valid, cause valid fail supp (fun h => (Bool.false_ne_true h).elim) small⟩⟩
  | true =>
    obtain ⟨loses, w, supp, small⟩ := test
    rw [← sure_pass hK hs fail D, sure_iff hK] at loses
    push Not at loses
    obtain ⟨u, valid, lose⟩ := loses
    exact ⟨build T m g w, refines, honest supp, (possible_iff hK s _).mpr
      ⟨u, valid, cause valid fail supp (fun _ p => lose ((pass_iff valid fail D).mpr p)) small⟩⟩

end WhichStep.Joint.Mixed.Switch

namespace WhichStep.Joint

theorem honest_groups : HonestGroups := by
  intro V _ _ _ T K hK s hs g fail D _ mixed
  have build := Mixed.Switch.build_cause (D := D) (mixed := mixed) hK hs fail
  refine ⟨⟨?_, ?_⟩, build⟩
  · rintro ⟨ν, W, N, ref, honest, possible⟩
    exact Mixed.necessary hK hs fail ref honest possible
  · intro test
    obtain ⟨N, ref, honest, possible⟩ := build test 0
    obtain ⟨u, valid, cause⟩ := (possible_iff hK s _).mp possible
    refine ⟨Fin (0+1), fun _ => Bool, N, ref, honest, (possible_iff hK s _).mpr
      ⟨u, valid, Sum.elim (group D) (fun _ => mixed = true), cause, fun _ => Iff.rfl, ?_⟩⟩
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

end WhichStep.Joint
