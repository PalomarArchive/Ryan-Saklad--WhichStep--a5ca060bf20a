module

public import WhichStep.Joint.ContextsStatement
public import WhichStep.Joint.Refinements

/-! # Verdicts and lists depend on a context only through its response table

A model with other contexts has the same solutions at the corresponding old context. So groups
pass there as before. The theorems about refinements hold for contexts of any kind.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Structural

section Pull

variable {U U' ι κ : Type} {V : ι → Type} {W : κ → Type} (π : U' → U)

/-- A model with other contexts has the solutions of the old model. -/
theorem pull_solve (M : Model U ι V) (c : U') (d : Act V) :
    (pull π M).solve c d = M.solve (π c) d := by
  symm
  apply Model.solve_unique
  intro i
  rw [Model.solve]
  rfl

theorem pull_actual (M : Model U ι V) (c : U') : (pull π M).actual c = M.actual (π c) :=
  pull_solve π M c _

/-- A refinement stays one if both models get the new contexts. -/
theorem pull_refines {e : ι → κ} {N : Model U κ W} {M : Model U ι (fun i => W (e i))}
    (ref : Refines e N M) : Refines e (pull π N) (pull π M) := by
  intro c d D l i
  rw [pull_solve, pull_solve]
  exact ref (π c) d D l i

/-- A group passes the modified test at a context exactly if it does at the old context. -/
theorem pull_passes (M : Model U ι V) (c : U') (y : ι) (C : ι → Prop) :
    Passes (pull π M) c (Keeps (pull π M) c y) C ↔ Passes M (π c) (Keeps M (π c) y) C := by
  simp only [Passes, Budget, Keeps, pull_actual, pull_solve]

/-- Causes only depend on the solutions of a model. Two models with the same variables and the
same solutions, each at one context, have the same causes there, for each definition. -/
theorem cause_of_same_solve {N : Model U κ W} {N' : Model U' κ W} {u : U} {u' : U'}
    (same : ∀ d, N.solve u d = N'.solve u' d) (v : Version) (C : κ → Prop) (y : κ) :
    v.Cause N u C y ↔ v.Cause N' u' C y := by
  have act : N.actual u = N'.actual u' := same _
  have back (D : κ → Prop) (w : Act W) (P Z : κ → Prop) :
      reset N u D w P Z = reset N' u' D w P Z := by
    unfold reset
    rw [act]
  have cont (D : κ → Prop) (w : Act W) : Contingency N u D y w ↔ Contingency N' u' D y w := by
    constructor
    · rintro ⟨others, changes, safe⟩
      simp only [same, act, back] at changes safe
      exact ⟨others, changes, safe⟩
    · rintro ⟨others, changes, safe⟩
      refine ⟨others, ?_, ?_⟩ <;> simp only [same, act, back] <;> assumption
  have passes (D : κ → Prop) : v.Passes N u D y ↔ v.Passes N' u' D y := by
    cases v with
    | original => exact exists_congr fun w => cont D w
    | updated =>
      refine exists_congr fun w => and_congr (cont D w) ?_
      simp only [same, act, back]
    | modified => simp only [Version.Passes, Passes, Budget, Keeps, act, same]
  unfold Version.Cause
  simp only [passes]

/-- The causes at a context are those at the old context, for each definition. -/
theorem pull_cause (v : Version) (N : Model U κ W) (c : U') (C : κ → Prop) (y : κ) :
    v.Cause (pull π N) c C y ↔ v.Cause N (π c) C y :=
  cause_of_same_solve (fun d => pull_solve π N c d) v C y

end Pull

variable {V Γ : Type} {T : ℕ} {g : List V → Bool} {π : Γ → List V → V} {ν : Type}
  {W : ν → Type} {N : Model Γ (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}

/-- A no that is final at the response table is final at every context with this table. -/
theorem no_cause_at [Nontrivial V]
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (pull π (model T g))) (v : Version)
    {C : Finset (Fin T)} {c : Γ} (fixed : Fixed v g C false (π c)) :
    ¬ v.Cause N c (old (group C)) (.inl none) := by
  intro cause
  obtain ⟨_, ⟨(_ | i), hi, rfl⟩, _⟩ := Version.member cause.2.1 cause.1
  · exact hi
  have mem : i ∈ C := hi
  have many : 1 < C.card := by
    by_contra few
    have one : C.card = 1 := le_antisymm (not_lt.mp few) (Finset.card_pos.mpr ⟨i, mem⟩)
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp one
    exact singleton_no v g j _ fixed
  obtain ⟨a, b, ha, hb, ne⟩ := Finset.one_lt_card_iff.mp many
  have alone {x : Option (Fin T) ⊕ ν} (eq : old (group C) = fun k => k = x) : False := by
    have at_a := (iff_of_eq (congrFun eq (.inl (some a)))).mp ⟨some a, ha, rfl⟩
    have at_b := (iff_of_eq (congrFun eq (.inl (some b)))).mp ⟨some b, hb, rfl⟩
    exact ne (Option.some.inj (Sum.inl.inj (at_a.trans at_b.symm)))
  cases v with
  | original =>
    obtain ⟨x, eq⟩ := original_cause_single cause
    exact alone eq
  | updated =>
    have p := (pull_passes π (model T g) c none (group C)).mpr ((updated_no g many _).mp fixed)
    obtain ⟨j, eq⟩ := updated_cause_of_passing (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (pull π (model T g)) ref (model_total g) c
      p cause
    have at_a := (iff_of_eq (congrFun eq (some a))).mp ha
    have at_b := (iff_of_eq (congrFun eq (some b))).mp hb
    exact ne (Option.some.inj (at_a.trans at_b.symm))
  | modified =>
    obtain ⟨D, sub, size, pass⟩ := (modified_no g many _).mp fixed
    have pers := passes_persists (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (pull π (model T g)) ref c none (group D)
      ((pull_passes π (model T g) c none (group D)).mpr pass)
    have small : ∀ k, old (ν := ν) (group D) k → old (group C) k := by
      rintro _ ⟨(_ | j), hj, rfl⟩
      · exact False.elim hj
      · exact ⟨some j, sub hj, rfl⟩
    have rev : C ⊆ D := by
      intro j hj
      obtain ⟨k, hk, eq⟩ := cause.2.2 _ small pers (.inl (some j)) ⟨some j, hj, rfl⟩
      cases Sum.inl.inj eq
      exact hk
    have := Finset.card_le_card rev
    omega

/-- Final verdicts do not depend on what else the context carries. -/
theorem any_contexts : AnyContexts := by
  intro V _ T g Γ π v C b c
  constructor
  · intro final ν W N ref
    exact (pull_cause π v N c _ _).symm.trans (final ν W (pull π N)
      (pull_refines (W := Sum.elim (Value V) W) (e := Sum.inl (α := Option (Fin T))) π ref))
  · intro fixed ν W N ref
    cases b with
    | false => exact iff_of_false (no_cause_at ref v fixed) Bool.false_ne_true
    | true =>
      obtain ⟨one, p⟩ := (fixed_true v g C _).mp fixed
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
      refine iff_of_true ?_ rfl
      have q := (pull_passes π (model T g) c none (group {i})).mpr p
      rw [group_singleton] at q
      rw [old_single.mpr (group_singleton i)]
      exact passing_variable_persists (W := Sum.elim (Value V) W)
        (e := Sum.inl (α := Option (Fin T))) inl_inj N (pull π (model T g)) ref c
        (by intro h; cases h) q v

/-- Exactly the lists that meet every passing group occur, with one choice per context. -/
theorem lists_at_contexts : ListsAtContexts := by
  classical
  intro V _ T g Γ π
  constructor
  · intro ν W N ref v c p
    obtain ⟨i, hi, blamed⟩ := someone_blamed (W := Sum.elim (Value V) W)
      (e := Sum.inl (α := Option (Fin T))) inl_inj N (pull π (model T g)) ref (model_total g) v c
      (y := none) (G := group (listAt N v c)ᶜ) (fun k => k)
      ((pull_passes π (model T g) c none _).mpr p)
    cases i with
    | none => exact hi
    | some i =>
      exact (Finset.mem_compl.mp hi) (by simpa [listAt] using blamed)
  · intro S ok
    obtain ⟨N, ref, h⟩ := one_range_for (pull π (model T g)) none (fun c => group (S c))
      (by
        rintro c (_ | i) hi
        · exact False.elim hi
        · exact i.isLt)
      (fun _ i _ => ⟨step_alternatives i _, step_alternatives none _⟩)
      (by
        intro c G b p
        by_contra miss
        refine ok c (passes_mono _ _ _ ?_ ((pull_passes π (model T g) c none G).mp p))
        rintro (_ | i) hi
        · exact Nat.lt_irrefl _ (b none hi)
        · exact Finset.mem_compl.mpr fun mem => miss ⟨some i, hi, mem⟩)
    refine ⟨_, _, N, ref, fun v c => ⟨?_, fun i hi => (h v c).2 (some i) hi⟩⟩
    ext i
    have named : v.Blames N c (.inl (some i)) (.inl none) ↔ i ∈ S c := (h v c).1 (some i)
    simpa [listAt] using named

/-- One more coin gives a mixture of the two events that it selects. -/
theorem onRunWithCoin_eq [Inhabited V] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : List V → Ω → V) (s : Fin T → V) (θ : Measure Bool)
    [IsProbabilityMeasure θ] (P : (List V → V) × Bool → Prop) :
    onRunWithCoin μ f s θ P = onRun μ f s (fun u => P (u, true)) * θ.real {true} +
      onRun μ f s (fun u => P (u, false)) * θ.real {false} := by
  let ρ := ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
  let E := {p : (Fin T → Ω) × Bool | P (response f p.1, p.2)}
  have heads : MeasurableSet ((Set.univ : Set (Fin T → Ω)) ×ˢ ({true} : Set Bool)) :=
    MeasurableSet.univ.prod (measurableSet_singleton _)
  have yes : E ∩ (Set.univ ×ˢ {true}) = {w | P (response f w, true)} ×ˢ {true} := by
    ext ⟨w, b⟩
    cases b <;> simp [E]
  have no : E \ (Set.univ ×ˢ {true}) = {w | P (response f w, false)} ×ˢ {false} := by
    ext ⟨w, b⟩
    cases b <;> simp [E]
  change (ρ.prod θ).real E = _
  rw [← measureReal_inter_add_sdiff heads, yes, no, measureReal_prod_prod, measureReal_prod_prod]
  rfl

/-- With one more coin the attainable probabilities fill the interval. -/
theorem coin_rates : CoinRates := by
  classical
  intro V _ _ T g s Q Ω _ μ _ K f hf I
  have mono {A B : (List V → V) → Prop} (h : ∀ u, A u → B u) : onRun μ f s A ≤ onRun μ f s B :=
    measureReal_mono fun _ hw => h _ hw
  have total (θ : Measure Bool) [IsProbabilityMeasure θ] :
      θ.real {true} + θ.real {false} = 1 := by
    have split := measureReal_add_measureReal_compl (μ := θ) (measurableSet_singleton true)
    rw [probReal_univ] at split
    convert split using 3
    ext b
    cases b <;> simp
  constructor
  · intro θ _ ν W N ref v
    have feasible (c) := (lists_at_contexts (T := T) g Prod.fst).1 N ref v c
    rw [onRunWithCoin_eq]
    have low (b : Bool) : onRun μ f s (fun u => ∀ S : Finset (Fin T), ¬ Pass g Sᶜ u → Q u S) ≤
        onRun μ f s (fun u => Q u (listAt N v (u, b))) := mono fun u h => h _ (feasible (u, b))
    have high (b : Bool) : onRun μ f s (fun u => Q u (listAt N v (u, b))) ≤
        onRun μ f s (fun u => ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ Q u S) :=
      mono fun u h => ⟨_, feasible (u, b), h⟩
    have one := total θ
    have t0 : 0 ≤ θ.real {true} := measureReal_nonneg
    have f0 : 0 ≤ θ.real {false} := measureReal_nonneg
    have split (r : ℝ) : r * θ.real {true} + r * θ.real {false} = r := by
      rw [← mul_add, one, mul_one]
    constructor
    · rw [← split (onRun μ f s fun u => ∀ S : Finset (Fin T), ¬ Pass g Sᶜ u → Q u S)]
      exact add_le_add (mul_le_mul_of_nonneg_right (low true) t0)
        (mul_le_mul_of_nonneg_right (low false) f0)
    · rw [← split (onRun μ f s fun u => ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ Q u S)]
      exact add_le_add (mul_le_mul_of_nonneg_right (high true) t0)
        (mul_le_mul_of_nonneg_right (high false) f0)
  · rintro p ⟨lo, hi⟩
    -- a bias that mixes the two ends to `p`
    obtain ⟨a, b, ha, hb, ab, mix⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        a • (onRun μ f s fun u => ∀ S : Finset (Fin T), ¬ Pass g Sᶜ u → Q u S) +
          b • (onRun μ f s fun u => ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ Q u S) = p := by
      have mem : p ∈ segment ℝ
          (onRun μ f s fun u => ∀ S : Finset (Fin T), ¬ Pass g Sᶜ u → Q u S)
          (onRun μ f s fun u => ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ Q u S) := by
        rw [segment_eq_Icc (lo.trans hi)]
        exact ⟨lo, hi⟩
      exact mem
    let θ : Measure Bool := ENNReal.ofReal b • Measure.dirac true +
      ENNReal.ofReal a • Measure.dirac false
    have prob : IsProbabilityMeasure θ := by
      constructor
      simp only [θ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hb ha, add_comm, ab, ENNReal.ofReal_one]
    have heads : θ.real {true} = b := by
      simp [θ, measureReal_def, ENNReal.toReal_ofReal hb]
    have tails : θ.real {false} = a := by
      simp [θ, measureReal_def, ENNReal.toReal_ofReal ha]
    -- a list with answer yes at heads and one with answer no at tails, where they exist
    have choice (c : (List V → V) × Bool) : ∃ S : Finset (Fin T), ¬ Pass g Sᶜ c.1 ∧
        (Q c.1 S ↔ if c.2 then ∃ S : Finset (Fin T), ¬ Pass g Sᶜ c.1 ∧ Q c.1 S
          else ∀ S : Finset (Fin T), ¬ Pass g Sᶜ c.1 → Q c.1 S) := by
      have all : ¬ Pass g (Finset.univ : Finset (Fin T))ᶜ c.1 := by
        have empty : group (Finset.univ : Finset (Fin T))ᶜ = fun _ => False := by
          funext x
          cases x <;> simp [group]
        rw [Pass, empty]
        exact passes_empty _ _ _ rfl
      obtain ⟨u, _ | _⟩ := c
      · simp only [Bool.false_eq_true, ite_false]
        by_cases h : ∀ S : Finset (Fin T), ¬ Pass g Sᶜ u → Q u S
        · exact ⟨_, all, iff_of_true (h _ all) h⟩
        · push Not at h
          obtain ⟨S, ok, no⟩ := h
          exact ⟨S, ok, iff_of_false no fun h => no (h S ok)⟩
      · simp only [ite_true]
        by_cases h : ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ Q u S
        · obtain ⟨S, ok, yes⟩ := h
          exact ⟨S, ok, iff_of_true yes ⟨S, ok, yes⟩⟩
        · exact ⟨_, all, iff_of_false (fun yes => h ⟨_, all, yes⟩) h⟩
    choose S feasible answer using choice
    obtain ⟨ν, W, N, ref, lists⟩ := (lists_at_contexts (T := T) g Prod.fst).2 S feasible
    refine ⟨θ, prob, ν, W, N, ref, fun v => ⟨?_, fun c i hi => (lists v c).2 i ?_⟩⟩
    · rw [onRunWithCoin_eq, heads, tails, ← mix, smul_eq_mul, smul_eq_mul, add_comm,
        mul_comm a, mul_comm b]
      congr 2
      · exact congrArg (onRun μ f s) (funext fun u => propext
          (by rw [(lists v (u, false)).1]; simpa using answer (u, false)))
      · exact congrArg (onRun μ f s) (funext fun u => propext
          (by rw [(lists v (u, true)).1]; simpa using answer (u, true)))
    · rwa [(lists v c).1] at hi

end WhichStep.Joint
