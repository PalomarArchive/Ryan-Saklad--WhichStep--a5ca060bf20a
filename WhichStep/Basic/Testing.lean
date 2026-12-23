module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Probability.Distributions.Exponential
public import WhichStep.Basic.Probability

/-! # What methods see and pay that choose their questions one by one -/

@[expose] public section

section

/-! ## Statements: what a method pays that chooses its questions one by one

A method asks questions from a finite menu. It may choose each question after it has seen the
earlier answers, and it may stop when it likes. In the end it names a number. All chance is in a
*supply* that can be asked again and again: after every answer the rest of the supply is as good as
new, except for what is known about it.

* `AskingMethod`, `seen`, `asked`, `NamesNear`: a method, what it has seen after `n` questions, how
  often it asks a question, and when it names a number near `b`.
* `IsRenewing`: a supply that can be asked again and again. What is known about it is its *state*.
* `MeanOfTotal`: if every answer to `j` brings `m j` on average, then all answers together bring on
  average the sum of `m j` times the mean number of times that `j` is asked.
-/

namespace WhichStep.Basic.Testing

open MeasureTheory
open scoped ENNReal

universe u v w x y

section Definitions

variable {J : Type u} {A : Type v} {Ω : Type w} {S : Type x}

/-- A method that asks questions and names a number in the end. It looks at all earlier questions
with their answers, the newest first. Then it asks a question `j` (`Sum.inl j`), or it stops and
names a number `x` (`Sum.inr x`). Nothing forces it to stop. -/
abbrev AskingMethod (J : Type u) (A : Type v) := List (J × A) → J ⊕ ℝ

/-- What the method `M` has seen after at most `n` more questions, if it has already seen `past`.
All chance is in the supply `ω`: the answer to the question `j` is `(read j ω).1`, and after it the
supply `(read j ω).2` is left. -/
def seen (read : J → Ω → A × Ω) (M : AskingMethod J A) : List (J × A) → Ω → ℕ → List (J × A)
  | past, _, 0 => past
  | past, ω, n + 1 =>
    match M past with
    | .inl j => seen read M ((j, (read j ω).1) :: past) (read j ω).2 n
    | .inr _ => past

open scoped Classical in
/-- How often the method asks the question `j`. It is `∞` if the method asks `j` without end. -/
noncomputable def asked (read : J → Ω → A × Ω) (M : AskingMethod J A) (j : J) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, (((seen read M [] ω n).map Prod.fst).count j : ℝ≥0∞)

/-- The method stops and names a number at distance at most `ε` from `b`. -/
def NamesNear (read : J → Ω → A × Ω) (M : AskingMethod J A) (b ε : ℝ) (ω : Ω) : Prop :=
  ∃ n x, M (seen read M [] ω n) = .inr x ∧ |x - b| ≤ ε

/-- A supply that can be asked again and again. `P σ` is its law if it is in the state `σ`, that
is, if `σ` is known about it. The law of the answer to `j` may depend on the state. Given the answer
`a`, the rest of the supply has the law of the next state `next σ j a`. If there is only one state,
the rest has the law of the whole supply and is independent of the answer. -/
structure IsRenewing [MeasurableSpace Ω] [MeasurableSpace A] (P : S → Measure Ω)
    (read : J → Ω → A × Ω) (next : S → J → A → S) : Prop where
  measurable : ∀ j, Measurable (read j)
  law : ∀ σ j (F : A → Ω → ℝ≥0∞), (∀ a, Measurable (F a)) →
    ∫⁻ ω, F (read j ω).1 (read j ω).2 ∂P σ =
      ∫⁻ ω, ∫⁻ ω', F (read j ω).1 ω' ∂P (next σ j (read j ω).1) ∂P σ

/-- For `0 < δ < 1 / 2`, testing two laws with error at most `δ` under each of them
requires relative entropy at least `(1 - 2 δ) log ((1 - δ) / δ)`. -/
noncomputable def testingCost (δ : ℝ) : ℝ := (1 - 2 * δ) * Real.log ((1 - δ) / δ)

end Definitions

/-- **The mean of a total.** Let `φ j a ≥ 0` be what the answer `a` to the question `j` brings. If
an answer to `j` brings `m j` on average in every state, then all answers together bring on average
the sum over `j` of `m j` times the mean number of times that `j` is asked. The method may choose
its questions by what it has seen, and both sides may be `∞`. -/
def MeanOfTotal : Prop :=
  ∀ {J : Type u} {A : Type v} {Ω : Type w} {S : Type x} [Fintype J] [Countable A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω] {P : S → Measure Ω}
    [∀ σ, IsProbabilityMeasure (P σ)] {read : J → Ω → A × Ω} {next : S → J → A → S},
    IsRenewing P read next →
    ∀ {φ : J → A → ℝ≥0∞} {m : J → ℝ≥0∞}, (∀ σ j, ∫⁻ ω, φ j (read j ω).1 ∂P σ = m j) →
    ∀ (σ : S) (M : AskingMethod J A),
      ∫⁻ ω, ⨆ n, ((seen read M [] ω n).map fun p => φ p.1 p.2).sum ∂P σ =
        ∑ j, m j * ∫⁻ ω, asked read M j ω ∂P σ

end WhichStep.Basic.Testing

end

section

/-! ## Observations and costs under adaptive questioning

The next question may depend on earlier answers. Under renewal, the mean total reward is the
sum over the questions of the mean reward per answer times the expected number of times the
question is asked. Bounds on how much each question changes a conditional mean give bounds
on costs and on the probability of a wrong answer.
-/

namespace WhichStep.Basic.Testing

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u v w x

/-! ### What a method has seen -/

section Paths

variable {J : Type u} {A : Type v} {Ω : Type w} {read : J → Ω → A × Ω} {M : AskingMethod J A}

/-- If the method asks `j`, it sees the answer and goes on with the rest of the supply. -/
theorem seen_of_ask {past : List (J × A)} {j : J} (h : M past = .inl j) (ω : Ω) (n : ℕ) :
    seen read M past ω (n + 1) =
      seen read M ((j, (read j ω).1) :: past) (read j ω).2 n := by
  simp [seen, h]

/-- If the method stops at once, it sees nothing beyond `past`. -/
theorem seen_of_stop {past : List (J × A)} {x : ℝ} (h : M past = .inr x) (ω : Ω) (n : ℕ) :
    seen read M past ω n = past := by
  cases n <;> simp [seen, h]

/-- What a method sees depends only on the answers. Suppose that a map `N` of supplies keeps all
answers, and that the supply that is left after a question is mapped to the supply that is left.
Then the method sees the same for `N ω` as for `ω`. -/
theorem seen_map {Ω' : Type*} {read' : J → Ω' → A × Ω'} {N : Ω' → Ω}
    (h : ∀ j ω, read j (N ω) = Prod.map id N (read' j ω)) (past : List (J × A)) (ω : Ω') (n : ℕ) :
    seen read M past (N ω) n = seen read' M past ω n := by
  induction n generalizing past ω with
  | zero => rfl
  | succ n ih =>
    rcases hm : M past with j | x
    · rw [seen_of_ask hm, seen_of_ask hm, h]
      exact ih _ _
    · rw [seen_of_stop hm, seen_of_stop hm]

/-- The method `M` after its first question was `j` and the answer was `a`. -/
def after (M : AskingMethod J A) (j : J) (a : A) : AskingMethod J A := fun l => M (l ++ [(j, a)])

/-- What a method sees after `past` is what the method that remembers `past` sees from the start. -/
theorem seen_append (past : List (J × A)) (ω : Ω) (n : ℕ) :
    seen read M past ω n = seen read (fun l => M (l ++ past)) [] ω n ++ past := by
  suffices h : ∀ l, seen read M (l ++ past) ω n = seen read (fun l => M (l ++ past)) l ω n ++ past
    from h []
  intro l
  induction n generalizing l ω with
  | zero => simp [seen]
  | succ n ih =>
    cases h : M (l ++ past) with
    | inl j =>
      rw [seen_of_ask h, seen_of_ask (M := fun l => M (l ++ past)) h]
      exact ih _ (_ :: l)
    | inr x => rw [seen_of_stop h, seen_of_stop (M := fun l => M (l ++ past)) h]

/-- The first question and all that comes after it. -/
theorem seen_first {j : J} (h : M [] = .inl j) (ω : Ω) (n : ℕ) :
    seen read M [] ω (n + 1) =
      seen read (after M j (read j ω).1) [] (read j ω).2 n ++ [(j, (read j ω).1)] := by
  rw [seen_of_ask h, seen_append]
  rfl

/-- A method that has stopped sees nothing more. -/
theorem seen_add_of_stop {past : List (J × A)} {ω : Ω} {n : ℕ} {x : ℝ}
    (h : M (seen read M past ω n) = .inr x) (k : ℕ) :
    seen read M past ω (n + k) = seen read M past ω n := by
  induction n generalizing past ω with
  | zero => exact seen_of_stop h _ _
  | succ n ih =>
    cases hp : M past with
    | inl j =>
      rw [seen_of_ask hp] at h ⊢
      rw [show n + 1 + k = (n + k) + 1 by omega, seen_of_ask hp]
      exact ih h
    | inr y => rw [seen_of_stop hp, seen_of_stop hp]

/-- A method names at most one number. -/
theorem seen_stop_unique {past : List (J × A)} {ω : Ω} {n n' : ℕ} {x x' : ℝ}
    (h : M (seen read M past ω n) = .inr x) (h' : M (seen read M past ω n') = .inr x') :
    x = x' := by
  rcases le_total n n' with hn | hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [seen_add_of_stop h, h] at h'
    exact Sum.inr_injective h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [seen_add_of_stop h', h'] at h
    exact (Sum.inr_injective h).symm

/-- A method cannot name a number near `b` and a number near `b'` if these are far apart. -/
theorem not_namesNear_of_far {b b' ε : ℝ} (far : 2 * ε < |b - b'|) {ω : Ω}
    (h : NamesNear read M b ε ω) : ¬ NamesNear read M b' ε ω := by
  obtain ⟨n, x, stop, near⟩ := h
  rintro ⟨n', x', stop', near'⟩
  obtain rfl := seen_stop_unique stop stop'
  have := abs_sub_le b x b'
  rw [abs_sub_comm b x] at this
  linarith

/-- One more question adds at most one answer in front. -/
theorem seen_suffix_succ (past : List (J × A)) (ω : Ω) (n : ℕ) :
    seen read M past ω n <:+ seen read M past ω (n + 1) := by
  induction n generalizing past ω with
  | zero =>
    cases h : M past with
    | inl j =>
      rw [seen_of_ask h]
      exact List.suffix_cons _ _
    | inr x => rw [seen_of_stop h, seen_of_stop h]
  | succ n ih =>
    cases h : M past with
    | inl j =>
      rw [seen_of_ask h, seen_of_ask h]
      exact ih _ _
    | inr x => rw [seen_of_stop h, seen_of_stop h]

/-! ### Sums over all answers -/

/-- The sum of `φ j a` over all questions `j` in the list and their answers `a`. -/
def total (φ : J → A → ℝ≥0∞) (l : List (J × A)) : ℝ≥0∞ := (l.map fun p => φ p.1 p.2).sum

@[simp] theorem total_nil (φ : J → A → ℝ≥0∞) : total φ [] = 0 := rfl

theorem total_cons (φ : J → A → ℝ≥0∞) (p : J × A) (l : List (J × A)) :
    total φ (p :: l) = φ p.1 p.2 + total φ l := by simp [total]

theorem total_append (φ : J → A → ℝ≥0∞) (l l' : List (J × A)) :
    total φ (l ++ l') = total φ l + total φ l' := by simp [total]

/-- More questions bring more. -/
theorem monotone_total_seen (φ : J → A → ℝ≥0∞) (ω : Ω) :
    Monotone fun n => total φ (seen read M [] ω n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨l, h⟩ := seen_suffix_succ (read := read) (M := M) [] ω n
  rw [← h, total_append]
  exact le_add_self

open scoped Classical in
theorem natCast_count_eq_total (j : J) (l : List (J × A)) :
    (((l.map Prod.fst).count j : ℕ) : ℝ≥0∞) = total (fun i _ => if i = j then 1 else 0) l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [total_cons, ← ih, List.map_cons, List.count_cons]
    by_cases h : p.1 = j <;> simp [h, add_comm]

open scoped Classical in
theorem asked_eq_iSup_total (j : J) (ω : Ω) :
    asked read M j ω = ⨆ n, total (fun i _ => if i = j then 1 else 0) (seen read M [] ω n) := by
  simp only [asked, natCast_count_eq_total]

/-- If every answer to `j` brings `m j`, all answers bring the sum of `m j` times the number of
times that `j` is asked. -/
theorem sum_mul_asked [Fintype J] (m : J → ℝ≥0∞) (ω : Ω) :
    ∑ j, m j * asked read M j ω = ⨆ n, total (fun j _ => m j) (seen read M [] ω n) := by
  classical
  have fixed (l : List (J × A)) :
      ∑ j, m j * total (fun i _ => if i = j then 1 else 0) l = total (fun j _ => m j) l := by
    induction l with
    | nil => simp
    | cons p l ih => simp [total_cons, mul_add, Finset.sum_add_distrib, ih]
  simp only [asked_eq_iSup_total, ENNReal.mul_iSup]
  rw [ENNReal.finsetSum_iSup_of_monotone
    (f := fun j n => m j * total (fun i _ => if i = j then 1 else 0) (seen read M [] ω n))
    fun j n n' h => mul_le_mul_right (monotone_total_seen _ ω h) (m j)]
  exact iSup_congr fun n => fixed _

/-- The method has stopped and has named a number at distance at most `ε` from `b`. -/
def Named (M : AskingMethod J A) (b ε : ℝ) (l : List (J × A)) : Prop :=
  ∃ x, M l = .inr x ∧ |x - b| ≤ ε

theorem monotone_named (b ε : ℝ) :
    Monotone fun n => {ω : Ω | Named M b ε (seen read M [] ω n)} := by
  refine monotone_nat_of_le_succ fun n ω => ?_
  rintro ⟨x, stop, near⟩
  exact ⟨x, by rwa [seen_add_of_stop stop], near⟩

theorem iUnion_named (b ε : ℝ) :
    ⋃ n, {ω : Ω | Named M b ε (seen read M [] ω n)} = {ω | NamesNear read M b ε ω} := by
  ext ω
  simp [Named, NamesNear]

end Paths

/-! ### Measurability -/

section Measurability

variable {J : Type u} {A : Type v} {Ω : Type w} {O : Type x} {read : J → Ω → A × Ω}
  {M : AskingMethod J A} [Countable J] [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
  [MeasurableSpace Ω] [MeasurableSpace O]

/-- What a method has seen after `n` questions is measurable in the supply and in a parameter `o`,
if for every past the next move of the method is a measurable function of `o`. -/
theorem measurable_seen [MeasurableSpace J] [MeasurableSingletonClass J]
    (hr : ∀ j, Measurable (read j)) {N : O → AskingMethod J A}
    (hN : ∀ past, Measurable fun o => N o past) {β : Type*} [MeasurableSpace β]
    (F : List (J × A) → β) (past : List (J × A)) (n : ℕ) :
    Measurable fun p : O × Ω => F (seen read (N p.1) past p.2 n) := by
  induction n generalizing past with
  | zero =>
    simp only [seen]
    exact measurable_const
  | succ n ih =>
    have next (j : J) : Measurable fun p : O × Ω =>
        F (seen read (N p.1) ((j, (read j p.2).1) :: past) (read j p.2).2 n) := by
      have pair : Measurable fun q : A × (O × Ω) =>
          F (seen read (N q.2.1) ((j, q.1) :: past) q.2.2 n) :=
        measurable_from_prod_countable_right fun a => ih ((j, a) :: past)
      exact pair.comp (((hr j).comp measurable_snd).fst.prodMk
        (measurable_fst.prodMk ((hr j).comp measurable_snd).snd))
    have move : Measurable fun p : O × Ω => N p.1 past := (hN past).comp measurable_fst
    intro B hB
    have split : (fun p : O × Ω => F (seen read (N p.1) past p.2 (n + 1))) ⁻¹' B =
        (⋃ j, (fun p : O × Ω => N p.1 past) ⁻¹' (Sum.inl '' {j}) ∩ (fun p : O × Ω =>
          F (seen read (N p.1) ((j, (read j p.2).1) :: past) (read j p.2).2 n)) ⁻¹' B) ∪
        ((fun p : O × Ω => N p.1 past) ⁻¹' range Sum.inr ∩ {_p | F past ∈ B}) := by
      ext p
      cases h : N p.1 past with
      | inl j => simp [seen_of_ask h, h]
      | inr x => simp [seen_of_stop h, h]
    rw [split]
    exact .union (.iUnion fun j => .inter (move (measurableSet_singleton j).inl_image)
      (next j hB)) (.inter (move measurableSet_range_inr) (.const _))

/-- The next move of the method after `n` questions is measurable. -/
theorem measurable_move [MeasurableSpace J] [MeasurableSingletonClass J]
    (hr : ∀ j, Measurable (read j)) {N : O → AskingMethod J A}
    (hN : ∀ past, Measurable fun o => N o past) (n : ℕ) :
    Measurable fun p : O × Ω => N p.1 (seen read (N p.1) [] p.2 n) := by
  intro B hB
  have split : (fun p : O × Ω => N p.1 (seen read (N p.1) [] p.2 n)) ⁻¹' B =
      ⋃ l, {p : O × Ω | seen read (N p.1) [] p.2 n = l} ∩ {p | N p.1 l ∈ B} := by
    ext p
    simp
  rw [split]
  exact .iUnion fun l => .inter
    (measurableSet_setOfPred.mpr (measurable_seen hr hN (· = l) [] n))
    ((hN l).comp measurable_fst hB)

/-- Whether a method names a number near `b` is measurable in the supply and the parameter. -/
theorem measurableSet_namesNear [MeasurableSpace J] [MeasurableSingletonClass J]
    (hr : ∀ j, Measurable (read j)) {N : O → AskingMethod J A}
    (hN : ∀ past, Measurable fun o => N o past) (b ε : ℝ) :
    MeasurableSet {p : O × Ω | NamesNear read (N p.1) b ε p.2} := by
  have split : {p : O × Ω | NamesNear read (N p.1) b ε p.2} =
      ⋃ n, (fun p : O × Ω => N p.1 (seen read (N p.1) [] p.2 n)) ⁻¹'
        (Sum.inr '' Metric.closedBall b ε) := by
    ext p
    simp only [NamesNear, Set.mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image,
      Metric.mem_closedBall, Real.dist_eq]
    exact exists_congr fun n => exists_congr fun x => by
      rw [and_comm, eq_comm]
  rw [split]
  exact .iUnion fun n => measurable_move hr hN n Metric.isClosed_closedBall.measurableSet.inr_image

/-- How often a question is asked is measurable in the supply and the parameter. -/
theorem measurable_asked [MeasurableSpace J] [MeasurableSingletonClass J]
    (hr : ∀ j, Measurable (read j)) {N : O → AskingMethod J A}
    (hN : ∀ past, Measurable fun o => N o past) (j : J) :
    Measurable fun p : O × Ω => asked read (N p.1) j p.2 := by
  classical
  simp only [asked_eq_iSup_total]
  exact .iSup fun n => measurable_seen hr hN (total _) [] n

/-- For a fixed method everything that it has seen is measurable in the supply. -/
theorem measurable_seen_of_fixed (hr : ∀ j, Measurable (read j)) {β : Type*} [MeasurableSpace β]
    (F : List (J × A) → β) (n : ℕ) : Measurable fun ω => F (seen read M [] ω n) := by
  let _ : MeasurableSpace J := ⊤
  exact (measurable_seen (O := Unit) (N := fun _ => M) hr (fun _ => measurable_const) F [] n).comp
    (measurable_const.prodMk measurable_id (f := fun _ => ()))

theorem measurableSet_named (hr : ∀ j, Measurable (read j)) (b ε : ℝ) (n : ℕ) :
    MeasurableSet {ω | Named M b ε (seen read M [] ω n)} :=
  measurableSet_setOfPred.mpr (measurable_seen_of_fixed hr (Named M b ε) n)

theorem measurableSet_namesNear_of_fixed (hr : ∀ j, Measurable (read j)) (b ε : ℝ) :
    MeasurableSet {ω | NamesNear read M b ε ω} := by
  rw [← iUnion_named]
  exact .iUnion fun n => measurableSet_named hr b ε n

theorem measurable_asked_of_fixed (hr : ∀ j, Measurable (read j)) (j : J) :
    Measurable (asked read M j) := by
  classical
  have : asked read M j = fun ω => ⨆ n, total (fun i _ => if i = j then 1 else 0)
      (seen read M [] ω n) := funext fun ω => asked_eq_iSup_total j ω
  rw [this]
  exact .iSup fun n => measurable_seen_of_fixed hr (total _) n

end Measurability

/-! ### The mean of a total -/

section Mean

variable {J : Type u} {A : Type v} {Ω : Type w} {S : Type x} [Countable J] [Countable A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω] {P : S → Measure Ω}
  [∀ σ, IsProbabilityMeasure (P σ)] {read : J → Ω → A × Ω} {next : S → J → A → S}

omit [∀ σ, IsProbabilityMeasure (P σ)] in
/-- What the first question brings, and what all later ones bring. -/
theorem lintegral_total_seen_succ (renew : IsRenewing P read next) (ψ : J → A → ℝ≥0∞) (n : ℕ)
    {M : AskingMethod J A} {j : J} (h : M [] = .inl j) (σ : S) :
    ∫⁻ ω, total ψ (seen read M [] ω (n + 1)) ∂P σ =
      (∫⁻ ω, ∫⁻ ω', total ψ (seen read (after M j (read j ω).1) [] ω' n)
        ∂P (next σ j (read j ω).1) ∂P σ) + ∫⁻ ω, ψ j (read j ω).1 ∂P σ := by
  have first : Measurable fun ω => total ψ [(j, (read j ω).1)] :=
    (Measurable.of_discrete (f := fun a => total ψ [(j, a)])).comp (renew.measurable j).fst
  simp only [seen_first h, total_append]
  rw [lintegral_add_right _ first]
  congr 1
  · exact renew.law σ j (fun a ω' => total ψ (seen read (after M j a) [] ω' n)) fun a =>
      measurable_seen_of_fixed renew.measurable (total ψ) n
  · simp [total]

/-- **The mean of a total, up to a fixed number of questions.** If an answer to `j` brings `m j` on
average in every state, then `n` questions bring on average as much as if every answer to `j`
brought exactly `m j`. -/
theorem lintegral_total_seen_eq (renew : IsRenewing P read next) {φ : J → A → ℝ≥0∞} {m : J → ℝ≥0∞}
    (mean : ∀ σ j, ∫⁻ ω, φ j (read j ω).1 ∂P σ = m j) (n : ℕ) (M : AskingMethod J A) (σ : S) :
    ∫⁻ ω, total φ (seen read M [] ω n) ∂P σ =
      ∫⁻ ω, total (fun j _ => m j) (seen read M [] ω n) ∂P σ := by
  induction n generalizing M σ with
  | zero => simp [seen]
  | succ n ih =>
    cases h : M [] with
    | inr x => simp [seen_of_stop h]
    | inl j =>
      rw [lintegral_total_seen_succ renew φ n h, lintegral_total_seen_succ renew _ n h, mean]
      simp only [ih]
      simp

/-- The mean of the sum of all answers, for a menu of questions of any size. -/
theorem lintegral_iSup_total_seen_eq (renew : IsRenewing P read next) {φ : J → A → ℝ≥0∞}
    {m : J → ℝ≥0∞} (mean : ∀ σ j, ∫⁻ ω, φ j (read j ω).1 ∂P σ = m j) (M : AskingMethod J A)
    (σ : S) :
    ∫⁻ ω, ⨆ n, total φ (seen read M [] ω n) ∂P σ =
      ∫⁻ ω, ⨆ n, total (fun j _ => m j) (seen read M [] ω n) ∂P σ := by
  rw [lintegral_iSup (fun n => measurable_seen_of_fixed renew.measurable (total φ) n)
      fun n n' h ω => monotone_total_seen φ ω h,
    lintegral_iSup (fun n => measurable_seen_of_fixed renew.measurable (total _) n)
      fun n n' h ω => monotone_total_seen _ ω h]
  exact iSup_congr fun n => lintegral_total_seen_eq renew mean n M σ

end Mean

theorem meanOfTotal : MeanOfTotal.{u, v, w, x} := by
  intro J A Ω S _ _ _ _ _ P _ read next renew φ m mean σ M
  calc _ = ∫⁻ ω, ⨆ n, total (fun j _ => m j) (seen read M [] ω n) ∂P σ :=
        lintegral_iSup_total_seen_eq renew mean M σ
    _ = ∫⁻ ω, ∑ j, m j * asked read M j ω ∂P σ := by simp only [sum_mul_asked]
    _ = _ := by
        rw [lintegral_finsetSum _ fun j _ =>
          (measurable_asked_of_fixed renew.measurable j).const_mul (m j)]
        exact Finset.sum_congr rfl fun j _ =>
          lintegral_const_mul (m j) (measurable_asked_of_fixed renew.measurable j)

/-! ### Quantities whose mean does not grow -/

section Potential

variable {J : Type u} {A : Type v} {Ω : Type w} {S : Type x} [Countable A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω] {P : S → Measure Ω}
  [∀ σ, IsProbabilityMeasure (P σ)] {read : J → Ω → A × Ω} {next : S → J → A → S}
  {M : AskingMethod J A}

/-- **A quantity whose mean does not grow.** Let `H` be a number that depends on what the method has
seen. Suppose that, in every state, no question of the method raises the mean of `H`. Then the mean
of `H` after `n` questions is at most its value at the start. -/
theorem lintegral_seen_le [Countable J] (renew : IsRenewing P read next) {H : List (J × A) → ℝ≥0∞}
    (step : ∀ σ past j, M past = .inl j → ∫⁻ ω, H ((j, (read j ω).1) :: past) ∂P σ ≤ H past)
    (past : List (J × A)) (n : ℕ) (σ : S) : ∫⁻ ω, H (seen read M past ω n) ∂P σ ≤ H past := by
  induction n generalizing past σ with
  | zero => simp [seen]
  | succ n ih =>
    rcases h : M past with j | x
    · have meas (a : A) : Measurable fun ω => H (seen read M ((j, a) :: past) ω n) := by
        simp only [seen_append (M := M) ((j, a) :: past)]
        exact measurable_seen_of_fixed renew.measurable (fun l => H (l ++ (j, a) :: past)) n
      simp only [seen_of_ask h]
      rw [renew.law σ j (fun a ω' => H (seen read M ((j, a) :: past) ω' n)) meas]
      exact (lintegral_mono fun ω => ih _ _).trans (step σ past j h)
    · simp [seen_of_stop h]

/-- **A quantity whose mean does not fall.** If no question of the method lowers the mean of `H`,
then the mean of `H` after `n` questions is at least its value at the start. -/
theorem le_lintegral_seen [Countable J] (renew : IsRenewing P read next) {H : List (J × A) → ℝ≥0∞}
    (step : ∀ σ past j, M past = .inl j → H past ≤ ∫⁻ ω, H ((j, (read j ω).1) :: past) ∂P σ)
    (past : List (J × A)) (n : ℕ) (σ : S) : H past ≤ ∫⁻ ω, H (seen read M past ω n) ∂P σ := by
  induction n generalizing past σ with
  | zero => simp [seen]
  | succ n ih =>
    rcases h : M past with j | x
    · have meas (a : A) : Measurable fun ω => H (seen read M ((j, a) :: past) ω n) := by
        simp only [seen_append (M := M) ((j, a) :: past)]
        exact measurable_seen_of_fixed renew.measurable (fun l => H (l ++ (j, a) :: past)) n
      simp only [seen_of_ask h]
      rw [renew.law σ j (fun a ω' => H (seen read M ((j, a) :: past) ω' n)) meas]
      exact (step σ past j h).trans (lintegral_mono fun ω => ih _ _)
    · simp [seen_of_stop h]

/-- **A bound for the price.** A question `j` costs `cost j`. Let `G` be a number that depends on
what the method has seen. Suppose that, in every state, the price of the next question and the mean
of `G` after it are together at most `G` before it. Then all questions together cost at most `G []`
on average. -/
theorem lintegral_sum_mul_asked_le [Fintype J] (renew : IsRenewing P read next) {cost : J → ℝ≥0∞}
    {G : List (J × A) → ℝ≥0∞} (step : ∀ σ past j, M past = .inl j →
      cost j + ∫⁻ ω, G ((j, (read j ω).1) :: past) ∂P σ ≤ G past) (σ : S) :
    ∫⁻ ω, ∑ j, cost j * asked read M j ω ∂P σ ≤ G [] := by
  simp only [sum_mul_asked]
  rw [lintegral_iSup (fun n => measurable_seen_of_fixed renew.measurable (total _) n)
    fun n n' h ω => monotone_total_seen _ ω h]
  refine iSup_le fun n => ?_
  have bound := lintegral_seen_le (M := M) renew (H := fun l => total (fun j _ => cost j) l + G l)
    (fun σ past j h => by
      simp only [total_cons]
      calc _ = cost j + total (fun j _ => cost j) past +
              ∫⁻ ω, G ((j, (read j ω).1) :: past) ∂P σ := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = total (fun j _ => cost j) past +
              (cost j + ∫⁻ ω, G ((j, (read j ω).1) :: past) ∂P σ) := by ring
        _ ≤ _ := by
            gcongr
            exact step σ past j h) [] n σ
  rw [total_nil, zero_add] at bound
  exact (lintegral_mono fun ω => le_self_add).trans bound

omit [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω] in
/-- A method that does not stop asks one question after the other. -/
theorem length_seen_of_never {past : List (J × A)} {ω : Ω}
    (never : ∀ n x, M (seen read M past ω n) ≠ .inr x) (n : ℕ) :
    (seen read M past ω n).length = past.length + n := by
  induction n generalizing past ω with
  | zero => rfl
  | succ n ih =>
    rcases h : M past with j | x
    · rw [seen_of_ask h, ih fun k x => by
        have := never (k + 1) x
        rwa [seen_of_ask h] at this, List.length_cons]
      omega
    · exact absurd h (never 0 x)

omit [∀ σ, IsProbabilityMeasure (P σ)] in
/-- **A method with finitely many questions on average stops**, almost surely. -/
theorem ae_exists_stop [Fintype J] (renew : IsRenewing P read next) {σ : S}
    (fin : ∫⁻ ω, ∑ j, asked read M j ω ∂P σ ≠ ∞) :
    ∀ᵐ ω ∂P σ, ∃ n x, M (seen read M [] ω n) = .inr x := by
  have meas : Measurable fun ω => ∑ j, asked read M j ω :=
    Finset.measurable_sum _ fun j _ => measurable_asked_of_fixed renew.measurable j
  filter_upwards [ae_lt_top meas fin] with ω finite
  by_contra never
  push Not at never
  have count (l : List (J × A)) : total (fun _ _ => 1) l = l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [total_cons, ih, List.length_cons]
      push_cast
      ring
  have all := sum_mul_asked (read := read) (M := M) (fun _ => 1) ω
  simp only [one_mul, count, length_seen_of_never never, List.length_nil, zero_add,
    ENNReal.iSup_natCast] at all
  exact finite.ne all

/-- **A lower bound for the price.** Let `G` be a bounded number that depends on what the method has
seen and that is zero when the method stops. Suppose that, in every state, the price of the next
question and the mean of `G` after it are together at least `G` before it. If the method stops
almost surely, all questions together cost at least `G []` on average. -/
theorem le_lintegral_sum_mul_asked [Fintype J] (renew : IsRenewing P read next) {cost : J → ℝ≥0∞}
    {G : List (J × A) → ℝ≥0∞} (step : ∀ σ past j, M past = .inl j →
      G past ≤ cost j + ∫⁻ ω, G ((j, (read j ω).1) :: past) ∂P σ)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (le : ∀ past, G past ≤ C)
    (last : ∀ past x, M past = .inr x → G past = 0) {σ : S}
    (stop : ∀ᵐ ω ∂P σ, ∃ n x, M (seen read M [] ω n) = .inr x) :
    G [] ≤ ∫⁻ ω, ∑ j, cost j * asked read M j ω ∂P σ := by
  classical
  let going (n : ℕ) : Set Ω := {ω | ∀ x, M (seen read M [] ω n) ≠ .inr x}
  have meas (n : ℕ) : MeasurableSet (going n) := by
    have h := measurable_seen_of_fixed (M := M) renew.measurable (β := Prop)
      (fun l => ∀ x, M l ≠ .inr x) n
    exact measurableSet_setOfPred.mpr h
  have anti : Antitone going := antitone_nat_of_succ_le fun n ω h x h' =>
    h x (by rwa [seen_add_of_stop h'])
  have gone : Tendsto (fun n => P σ (going n)) atTop (𝓝 0) := by
    have null : P σ (⋂ n, going n) = 0 := by
      refine measure_mono_null (fun ω h => ?_) (ae_iff.mp stop)
      rintro ⟨n, x, h'⟩
      exact mem_iInter.mp h n x h'
    rw [← null]
    exact tendsto_measure_iInter_atTop (fun n => (meas n).nullMeasurableSet) anti
      ⟨0, measure_ne_top _ _⟩
  have bound (n : ℕ) : G [] ≤ ∫⁻ ω, ∑ j, cost j * asked read M j ω ∂P σ + C * P σ (going n) := by
    have low := le_lintegral_seen (M := M) renew
      (H := fun l => total (fun j _ => cost j) l + G l)
      (fun σ past j h => by
        simp only [total_cons]
        calc total (fun j _ => cost j) past + G past ≤ total (fun j _ => cost j) past +
              (cost j + ∫⁻ ω, G ((j, (read j ω).1) :: past) ∂P σ) := by
                gcongr
                exact step σ past j h
          _ = cost j + total (fun j _ => cost j) past +
              ∫⁻ ω, G ((j, (read j ω).1) :: past) ∂P σ := by ring
          _ = _ := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one])
      [] n σ
    rw [total_nil, zero_add] at low
    refine low.trans ?_
    rw [lintegral_add_left (measurable_seen_of_fixed renew.measurable (total _) n)]
    gcongr with ω
    · simp only [sum_mul_asked]
      exact le_iSup (fun n => total (fun j _ => cost j) (seen read M [] ω n)) n
    · calc _ ≤ ∫⁻ ω, (going n).indicator (fun _ => C) ω ∂P σ := by
            refine lintegral_mono fun ω => ?_
            by_cases h : ω ∈ going n
            · rw [indicator_of_mem h]
              exact le _
            · simp only [going, Set.mem_ofPred_eq, not_forall, not_not] at h
              obtain ⟨x, h⟩ := h
              rw [last _ x h]
              exact zero_le
        _ = _ := by rw [lintegral_indicator (meas n), setLIntegral_const]
  have limit := ENNReal.Tendsto.const_mul gone (.inr hC)
  rw [mul_zero] at limit
  have limit' := limit.const_add (∫⁻ ω, ∑ j, cost j * asked read M j ω ∂P σ)
  rw [add_zero] at limit'
  exact ge_of_tendsto' limit' bound

/-- **The chance of a wrong answer.** Let `Ψ` be a number that depends on what the method has seen,
and suppose that no question raises its mean. Let `Ψ` be at least one whenever the method stops with
a number that is not within `ε` of `b`. If the method stops almost surely, it names a number within
`ε` of `b` with probability at least `1 - Ψ []`. -/
theorem one_sub_le_namesNear [Countable J] (renew : IsRenewing P read next)
    {Ψ : List (J × A) → ℝ≥0∞}
    (step : ∀ σ past j, M past = .inl j → ∫⁻ ω, Ψ ((j, (read j ω).1) :: past) ∂P σ ≤ Ψ past)
    {b ε : ℝ} (wrong : ∀ past x, M past = .inr x → ε < |x - b| → 1 ≤ Ψ past) {σ : S}
    (stop : ∀ᵐ ω ∂P σ, ∃ n x, M (seen read M [] ω n) = .inr x) :
    1 - Ψ [] ≤ P σ {ω | NamesNear read M b ε ω} := by
  let far (n : ℕ) : Set Ω := {ω | ∃ x, M (seen read M [] ω n) = .inr x ∧ ε < |x - b|}
  have mono : Monotone far := monotone_nat_of_le_succ fun n ω ⟨x, h, h'⟩ =>
    ⟨x, by rwa [seen_add_of_stop h], h'⟩
  have small : P σ (⋃ n, far n) ≤ Ψ [] := by
    rw [mono.measure_iUnion]
    refine iSup_le fun n => ?_
    calc P σ (far n) ≤ P σ {ω | 1 ≤ Ψ (seen read M [] ω n)} :=
          measure_mono fun ω ⟨x, h, h'⟩ => wrong _ x h h'
      _ ≤ ∫⁻ ω, Ψ (seen read M [] ω n) ∂P σ := by
          simpa using mul_meas_ge_le_lintegral
            (measurable_seen_of_fixed (M := M) renew.measurable Ψ n) 1
      _ ≤ Ψ [] := lintegral_seen_le renew step [] n σ
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = P σ univ := measure_univ.symm
    _ ≤ P σ ({ω | NamesNear read M b ε ω} ∪ ⋃ n, far n) := by
        refine measure_mono_ae ?_
        filter_upwards [stop] with ω h _
        obtain ⟨n, x, h⟩ := h
        rcases le_or_gt |x - b| ε with near | near
        · exact .inl ⟨n, x, h, near⟩
        · exact .inr (mem_iUnion.mpr ⟨n, x, h, near⟩)
    _ ≤ P σ {ω | NamesNear read M b ε ω} + P σ (⋃ n, far n) := measure_union_le _ _
    _ ≤ _ := by gcongr

end Potential

end WhichStep.Basic.Testing

end

section

/-! ## What it costs to tell two supplies apart by questions that are chosen one by one

* `lintegral_elog_seen_le`: the information adds up along the questions. The relative entropy of all
  that a method has seen is at most the sum of the relative entropies of the questions that it has
  asked. This is stated in the dual form, with one bounded function of what the method has seen.
-/

namespace WhichStep.Basic.Testing

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u v w x y

/-! ### The information adds up along the questions -/

/-- The logarithm of a number in `[1, ∞)`, as a number in `ℝ≥0∞`. -/
noncomputable def elog (x : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (Real.log x.toReal)

@[simp] theorem elog_one : elog 1 = 0 := by simp [elog]

/-- In every state the answer to `j` tells at most `D j` about whether the law of the supply is `P`
or `Q`. This is the dual form of the condition that the relative entropy of the answer is at most
`D j`: one tests with a bounded function `Z ≥ 1` of the answer. -/
def TellAtMost {J : Type u} {A : Type v} {Ω : Type w} {S : Type x} [MeasurableSpace Ω]
    (P Q : S → Measure Ω) (read : J → Ω → A × Ω) (D : J → ℝ≥0∞) : Prop :=
  ∀ σ j (Z : A → ℝ≥0∞), (∀ a, 1 ≤ Z a) → (∃ C, C ≠ ∞ ∧ ∀ a, Z a ≤ C) →
    ∫⁻ ω, elog (Z (read j ω).1) ∂P σ ≤ D j + elog (∫⁻ ω, Z (read j ω).1 ∂Q σ)

section Information

variable {J : Type u} {A : Type v} {Ω : Type w} {S : Type x} [Countable J] [Countable A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω] {P Q : S → Measure Ω}
  [∀ σ, IsProbabilityMeasure (P σ)] [∀ σ, IsProbabilityMeasure (Q σ)] {read : J → Ω → A × Ω}
  {next : S → J → A → S} {D : J → ℝ≥0∞}

/-- **The information adds up along the questions.** If the answer to `j` tells at most `D j` in
every state, then all that a method has seen after `n` questions tells at most the mean of the sum
of the `D j` over the questions that it has asked. The method may choose its questions by what it
has seen. -/
theorem lintegral_elog_seen_le (hP : IsRenewing P read next) (hQ : IsRenewing Q read next)
    (tell : TellAtMost P Q read D) {C : ℝ≥0∞} (hC : C ≠ ∞) (n : ℕ) {Φ : List (J × A) → ℝ≥0∞}
    (one : ∀ l, 1 ≤ Φ l) (bound : ∀ l, Φ l ≤ C) (M : AskingMethod J A) (σ : S) :
    ∫⁻ ω, elog (Φ (seen read M [] ω n)) ∂P σ ≤
      ∫⁻ ω, total (fun j _ => D j) (seen read M [] ω n) ∂P σ +
        elog (∫⁻ ω, Φ (seen read M [] ω n) ∂Q σ) := by
  induction n generalizing Φ M σ with
  | zero => simp [seen]
  | succ n ih =>
    cases h : M [] with
    | inr x => simp [seen_of_stop h]
    | inl j =>
      set Z : A → ℝ≥0∞ := fun a =>
        ∫⁻ ω', Φ (seen read (after M j a) [] ω' n ++ [(j, a)]) ∂Q (next σ j a) with hZ
      have left : ∫⁻ ω, elog (Φ (seen read M [] ω (n + 1))) ∂P σ =
          ∫⁻ ω, ∫⁻ ω', elog (Φ (seen read (after M j (read j ω).1) [] ω' n ++
            [(j, (read j ω).1)])) ∂P (next σ j (read j ω).1) ∂P σ := by
        simp only [seen_first h]
        exact hP.law σ j (fun a ω' => elog (Φ (seen read (after M j a) [] ω' n ++ [(j, a)])))
          fun a => measurable_seen_of_fixed hP.measurable (fun l => elog (Φ (l ++ [(j, a)]))) n
      have right : ∫⁻ ω, Φ (seen read M [] ω (n + 1)) ∂Q σ = ∫⁻ ω, Z (read j ω).1 ∂Q σ := by
        simp only [seen_first h]
        exact hQ.law σ j (fun a ω' => Φ (seen read (after M j a) [] ω' n ++ [(j, a)]))
          fun a => measurable_seen_of_fixed hQ.measurable (fun l => Φ (l ++ [(j, a)])) n
      have oneZ (a : A) : 1 ≤ Z a := by
        calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q (next σ j a) := by simp
          _ ≤ Z a := lintegral_mono fun ω' => one _
      have boundZ (a : A) : Z a ≤ C := by
        calc Z a ≤ ∫⁻ _, C ∂Q (next σ j a) := lintegral_mono fun ω' => bound _
          _ = C := by simp
      rw [left, right, lintegral_total_seen_succ hP _ n h]
      calc _ ≤ ∫⁻ ω, (∫⁻ ω', total (fun j _ => D j) (seen read (after M j (read j ω).1) [] ω' n)
              ∂P (next σ j (read j ω).1) + elog (Z (read j ω).1)) ∂P σ :=
            lintegral_mono fun ω => ih (Φ := fun l => Φ (l ++ [(j, (read j ω).1)]))
              (fun l => one _) (fun l => bound _) _ _
        _ = (∫⁻ ω, ∫⁻ ω', total (fun j _ => D j) (seen read (after M j (read j ω).1) [] ω' n)
              ∂P (next σ j (read j ω).1) ∂P σ) + ∫⁻ ω, elog (Z (read j ω).1) ∂P σ := by
            have meas : Measurable fun ω => elog (Z (read j ω).1) :=
              (Measurable.of_discrete (f := fun a => elog (Z a))).comp (hP.measurable j).fst
            exact lintegral_add_right _ meas
        _ ≤ (∫⁻ ω, ∫⁻ ω', total (fun j _ => D j) (seen read (after M j (read j ω).1) [] ω' n)
              ∂P (next σ j (read j ω).1) ∂P σ) + (D j + elog (∫⁻ ω, Z (read j ω).1 ∂Q σ)) := by
            gcongr
            exact tell σ j Z oneZ ⟨C, hC, boundZ⟩
        _ = _ := by simp [add_assoc]

end Information

/-! ### What it costs to tell two supplies apart -/

/-- A function that is linear in the probabilities `p` and `q` of being right under two laws. If
both are `1 - δ`, its value is `testingCost δ`. -/
noncomputable def linearTest (δ p q : ℝ) : ℝ :=
  2 * Real.log ((1 - δ) / δ) * p + ((1 - δ) / δ - δ / (1 - δ)) * q -
    (Real.log ((1 - δ) / δ) + ((1 - δ) / δ - δ / (1 - δ)) * (1 - δ))

/-- The linear test can be averaged over the coins of the method and over what is known about the
supply. -/
theorem ofReal_linearTest_integral_le {δ : ℝ} {C : Type y} [MeasurableSpace C] {κ : Measure C}
    [IsProbabilityMeasure κ] {p q : C → ℝ} (hp : Integrable p κ) (hq : Integrable q κ)
    {W : C → ℝ≥0∞} (h : ∀ x, ENNReal.ofReal (linearTest δ (p x) (q x)) ≤ W x) :
    ENNReal.ofReal (linearTest δ (∫ x, p x ∂κ) (∫ x, q x ∂κ)) ≤ ∫⁻ x, W x ∂κ := by
  have both : Integrable (fun x => 2 * Real.log ((1 - δ) / δ) * p x +
      ((1 - δ) / δ - δ / (1 - δ)) * q x) κ := (hp.const_mul _).add (hq.const_mul _)
  have int : Integrable (fun x => linearTest δ (p x) (q x)) κ := both.sub (integrable_const _)
  have mean : linearTest δ (∫ x, p x ∂κ) (∫ x, q x ∂κ) = ∫ x, linearTest δ (p x) (q x) ∂κ := by
    simp only [linearTest]
    rw [integral_sub both (integrable_const _), integral_add (hp.const_mul _) (hq.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [mean, integral_eq_lintegral_pos_part_sub_lintegral_neg_part int]
  calc _ ≤ ENNReal.ofReal (∫⁻ x, ENNReal.ofReal (linearTest δ (p x) (q x)) ∂κ).toReal :=
        ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)
    _ ≤ ∫⁻ x, ENNReal.ofReal (linearTest δ (p x) (q x)) ∂κ := ENNReal.ofReal_toReal_le
    _ ≤ _ := lintegral_mono h

section LinearTest

variable {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))

include hδ

private theorem log_ratio_nonneg : 0 ≤ Real.log ((1 - δ) / δ) :=
  Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])

private theorem ratio_gap_nonneg : 0 ≤ (1 - δ) / δ - δ / (1 - δ) := by
  obtain ⟨h0, h1⟩ := hδ
  have h2 : 1 ≤ (1 - δ) / δ := by rw [le_div_iff₀ h0]; linarith
  have h3 : δ / (1 - δ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- The testing cost is positive when `0 < δ < 1 / 2`. -/
theorem testingCost_pos : 0 < testingCost δ := by
  obtain ⟨h0, h1⟩ := hδ
  exact mul_pos (by linarith) (Real.log_pos (by rw [lt_div_iff₀ h0]; linarith))

/-- If a method is right with probability at least `1 - δ` under both laws, then the linear test has
at least the value `testingCost δ`. -/
theorem testingCost_le_linearTest {p q : ℝ} (hp : 1 - δ ≤ p) (hq : 1 - δ ≤ q) :
    testingCost δ ≤ linearTest δ p q := by
  have h1 := mul_le_mul_of_nonneg_left hp (log_ratio_nonneg hδ)
  have h2 := mul_le_mul_of_nonneg_left hq (ratio_gap_nonneg hδ)
  rw [testingCost, linearTest]
  nlinarith

/-- The tangent of `x ↦ log (1 + (r ^ 2 - 1) * x)` at `x = δ`, with `r = (1 - δ) / δ`. -/
private theorem log_tangent {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + (((1 - δ) / δ) ^ 2 - 1) * x) ≤
      Real.log ((1 - δ) / δ) + ((1 - δ) / δ - δ / (1 - δ)) * (x - δ) := by
  obtain ⟨h0, h1⟩ := hδ
  have h2 : 0 < 1 - δ := by linarith
  have ratio : 0 < (1 - δ) / δ := div_pos h2 h0
  have h3 : 1 ≤ (1 - δ) / δ := by rw [le_div_iff₀ h0]; linarith
  have grow : 0 ≤ ((1 - δ) / δ) ^ 2 - 1 := by nlinarith
  have pos : 0 < 1 + (((1 - δ) / δ) ^ 2 - 1) * x := by linarith [mul_nonneg grow hx]
  have split : 1 + (((1 - δ) / δ) ^ 2 - 1) * x =
      (1 - δ) / δ * (1 + ((1 - δ) / δ - δ / (1 - δ)) * (x - δ)) := by
    field_simp
    ring
  have pos' : 0 < 1 + ((1 - δ) / δ - δ / (1 - δ)) * (x - δ) := by
    rw [split] at pos
    exact (mul_pos_iff_of_pos_left ratio).mp pos
  rw [split, Real.log_mul ratio.ne' pos'.ne']
  have := Real.log_le_sub_one_of_pos pos'
  linarith

variable {J : Type u} {A : Type v} {Ω : Type w} {S : Type x} [Fintype J] [Countable A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω] {P Q : S → Measure Ω}
  [∀ σ, IsProbabilityMeasure (P σ)] [∀ σ, IsProbabilityMeasure (Q σ)] {read : J → Ω → A × Ω}
  {next : S → J → A → S} {D : J → ℝ≥0∞}

/-- **What a fixed method pays that tells two supplies apart.** Let the numbers `b` and `b'` differ
by more than `2 ε`, and let the method be right with probability `p` under the first law and with
probability `q` under the second one. Then the mean of the sum of the `D j` over all questions that
it asks is at least `linearTest δ p q`. -/
theorem ofReal_linearTest_le (hP : IsRenewing P read next) (hQ : IsRenewing Q read next)
    (tell : TellAtMost P Q read D) {b b' ε : ℝ} (far : 2 * ε < |b - b'|) (M : AskingMethod J A)
    (σ : S) :
    ENNReal.ofReal (linearTest δ ((P σ).real {ω | NamesNear read M b ε ω})
        ((Q σ).real {ω | NamesNear read M b' ε ω})) ≤
      ∫⁻ ω, ∑ j, D j * asked read M j ω ∂P σ := by
  classical
  set q := (Q σ).real {ω | NamesNear read M b' ε ω} with hq
  set r := (1 - δ) / δ with hr
  have h1 : 1 ≤ r := by rw [hr, le_div_iff₀ hδ.1]; linarith [hδ.2]
  have hr2 : 0 ≤ r ^ 2 - 1 := by nlinarith
  set A : ℕ → Set Ω := fun n => {ω | Named M b ε (seen read M [] ω n)} with hA
  have measA (n : ℕ) : MeasurableSet (A n) := measurableSet_named hP.measurable b ε n
  have lim : Tendsto (fun n => (P σ).real (A n)) atTop
      (𝓝 ((P σ).real {ω | NamesNear read M b ε ω})) := by
    rw [← iUnion_named]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (monotone_named b ε))
  refine le_of_tendsto' (ENNReal.tendsto_ofReal
    (((lim.const_mul _).add_const _).sub_const _)) fun n => ?_
  have small : (Q σ).real (A n) ≤ 1 - q := by
    rw [hq, ← probReal_compl_eq_one_sub (measurableSet_namesNear_of_fixed hP.measurable b' ε)]
    exact measureReal_mono fun ω hω => not_namesNear_of_far far ⟨n, hω⟩
  -- the function that tests whether the method has named a number near `b`
  set Φ : List (J × _) → ℝ≥0∞ := fun l =>
    1 + if Named M b ε l then ENNReal.ofReal (r ^ 2 - 1) else 0 with hΦ
  have info := lintegral_elog_seen_le hP hQ tell (C := 1 + ENNReal.ofReal (r ^ 2 - 1)) (by simp) n
    (Φ := Φ) (fun l => le_self_add) (fun l => by simp only [hΦ]; gcongr; split_ifs <;> simp) M σ
  have left (ω : Ω) : elog (Φ (seen read M [] ω n)) =
      (A n).indicator (fun _ => ENNReal.ofReal (2 * Real.log r)) ω := by
    by_cases h : Named M b ε (seen read M [] ω n)
    · rw [indicator_of_mem (show ω ∈ A n from h)]
      simp only [hΦ, h, ite_true, elog]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr2,
        ENNReal.toReal_ofReal (by linarith), show 1 + (r ^ 2 - 1) = r ^ 2 by ring, Real.log_pow]
      norm_num
    · rw [indicator_of_notMem (show ω ∉ A n from h)]
      simp [hΦ, h]
  have right : ∫⁻ ω, Φ (seen read M [] ω n) ∂Q σ =
      ENNReal.ofReal (1 + (r ^ 2 - 1) * (Q σ).real (A n)) := by
    have eq (ω : Ω) : Φ (seen read M [] ω n) =
        1 + (A n).indicator (fun _ => ENNReal.ofReal (r ^ 2 - 1)) ω := by
      simp only [hΦ, Set.indicator_apply]
      rfl
    simp only [eq]
    rw [lintegral_add_left measurable_const, lintegral_indicator_const (measA n), lintegral_const,
      measure_univ, one_mul, ENNReal.ofReal_add zero_le_one (mul_nonneg hr2 measureReal_nonneg),
      ENNReal.ofReal_one, ENNReal.ofReal_mul hr2, ofReal_measureReal]
  simp only [left] at info
  rw [lintegral_indicator_const (measA n), right, elog, ENNReal.toReal_ofReal (by
    have := mul_nonneg hr2 (measureReal_nonneg (μ := Q σ) (s := A n)); linarith)] at info
  have log0 := log_ratio_nonneg hδ
  have tangent := (log_tangent hδ (measureReal_nonneg (μ := Q σ) (s := A n))).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right small δ)
      (ratio_gap_nonneg hδ)) _)
  have log1 : 0 ≤ Real.log (1 + (r ^ 2 - 1) * (Q σ).real (A n)) :=
    Real.log_nonneg (by
      have := mul_nonneg hr2 (measureReal_nonneg (μ := Q σ) (s := A n)); linarith)
  calc _ ≤ ENNReal.ofReal (2 * Real.log r * (P σ).real (A n) -
          Real.log (1 + (r ^ 2 - 1) * (Q σ).real (A n))) :=
        ENNReal.ofReal_le_ofReal (by
          rw [← hr] at tangent ⊢
          nlinarith)
    _ = ENNReal.ofReal (2 * Real.log r) * P σ (A n) -
          ENNReal.ofReal (Real.log (1 + (r ^ 2 - 1) * (Q σ).real (A n))) := by
        rw [ENNReal.ofReal_sub _ log1, ENNReal.ofReal_mul (by linarith), ofReal_measureReal]
    _ ≤ ∫⁻ ω, total (fun j _ => D j) (seen read M [] ω n) ∂P σ := tsub_le_iff_right.mpr info
    _ ≤ _ := by
        simp only [sum_mul_asked]
        exact lintegral_mono fun ω => le_iSup (fun n => total _ (seen read M [] ω n)) n

end LinearTest

/-- **What it costs to tell two supplies apart.** Two supplies answer the same questions. In every
state the answer to `j` tells at most `D j` about which of the two laws the supply has
(`TellAtMost`). The numbers `b` and `b'` differ by more than `2 ε`. Let a method, which may toss
coins `x`, name a number within `ε` of `b` under the first law and a number within `ε` of `b'` under
the second one, both with probability at least `1 - δ`. Under the first law the numbers `D j` of the
questions that it asks then add up on average to at least `testingCost δ`. -/
theorem ofReal_testingCost_le_of_tellAtMost {J : Type u} {A : Type v} {Ω : Type w} {S : Type x}
    [Fintype J] [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace Ω]
    {P Q : S → Measure Ω} [∀ σ, IsProbabilityMeasure (P σ)] [∀ σ, IsProbabilityMeasure (Q σ)]
    {read : J → Ω → A × Ω} {next : S → J → A → S} {D : J → ℝ≥0∞} (hP : IsRenewing P read next)
    (hQ : IsRenewing Q read next) (tell : TellAtMost P Q read D) (σ : S) {b b' ε δ : ℝ}
    (far : 2 * ε < |b - b'|) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {C : Type y} [MeasurableSpace C]
    {κ : Measure C} [IsProbabilityMeasure κ] {M : C → AskingMethod J A}
    (good : 1 - δ ≤ ∫ x, (P σ).real {ω | NamesNear read (M x) b ε ω} ∂κ)
    (good' : 1 - δ ≤ ∫ x, (Q σ).real {ω | NamesNear read (M x) b' ε ω} ∂κ) :
    ENNReal.ofReal (testingCost δ) ≤ ∫⁻ x, ∫⁻ ω, ∑ j, D j * asked read (M x) j ω ∂P σ ∂κ := by
  have pos : 0 < 1 - δ := by linarith [hδ.2]
  have int : Integrable (fun x => (P σ).real {ω | NamesNear read (M x) b ε ω}) κ := by
    by_contra h
    rw [integral_undef h] at good
    linarith
  have int' : Integrable (fun x => (Q σ).real {ω | NamesNear read (M x) b' ε ω}) κ := by
    by_contra h
    rw [integral_undef h] at good'
    linarith
  exact (ENNReal.ofReal_le_ofReal (testingCost_le_linearTest hδ good good')).trans
    (ofReal_linearTest_integral_le int int' fun x => ofReal_linearTest_le hδ hP hQ tell far (M x) σ)

end WhichStep.Basic.Testing

end

section

/-! ## The sample size for Hoeffding's inequality

`N ≥ log (2/δ) / (2 ε²)` makes the bound `2 exp (-2 N ε²)` at most `δ` for positive `ε` and `δ`
(`two_mul_exp_neg_le_of_log_div_le`).
-/

namespace WhichStep.Basic.Testing

open MeasureTheory ProbabilityTheory Real

noncomputable section

/-- **Sample size for a two-sided unit-range Hoeffding bound.** If
`N ≥ log (2/δ) / (2 ε²)` with `ε, δ > 0`, then `2 exp (-2 N ε²) ≤ δ`. -/
theorem two_mul_exp_neg_le_of_log_div_le {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (size : log (2 / δ) / (2 * ε ^ 2) ≤ N) :
    2 * exp (-2 * N * ε ^ 2) ≤ δ := by
  have hden : 0 < 2 * ε ^ 2 := by positivity
  have hsize := (div_le_iff₀ hden).mp size
  have exponent : -2 * (N : ℝ) * ε ^ 2 ≤ -log (2 / δ) := by nlinarith
  calc 2 * exp (-2 * N * ε ^ 2) ≤ 2 * exp (-log (2 / δ)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr exponent) (by norm_num)
    _ = δ := by rw [exp_neg, exp_log (by positivity), inv_div]; field_simp

end

end WhichStep.Basic.Testing

end

section

/-! ## Finite Hall supplies and integer transport capacities -/

open Finset

noncomputable section

open WhichStep.Basic.Probability (IsSupportedOnRel)
namespace WhichStep.Basic.Testing

open Probability (IsCoupling)

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Outcomes reachable along the allowed relation from a finite event. -/
def relationImage (R : A → B → Prop) [DecidableRel R] (S : Finset A) : Finset B :=
  Finset.univ.filter fun b => ∃ a ∈ S, R a b

omit [DecidableEq A] [DecidableEq B] in
/-- Every supported coupling satisfies the weighted Hall inequalities. -/
theorem relation_coupling_hall (R : A → B → Prop) [DecidableRel R]
    {p : A → ℝ} {q : B → ℝ} {J : A → B → ℝ} (law : IsCoupling p q J)
    (support : IsSupportedOnRel R J) (S : Finset A) :
    (∑ a ∈ S, p a) ≤ ∑ b ∈ relationImage R S, q b := by
  calc
    _ = ∑ a ∈ S, ∑ b ∈ relationImage R S, J a b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← law.row]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ excluded
      exact support a b (fun rel => excluded (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, rel⟩))
    _ = ∑ b ∈ relationImage R S, ∑ a ∈ S, J a b := Finset.sum_comm
    _ ≤ ∑ b ∈ relationImage R S, q b := by
      apply Finset.sum_le_sum
      intro b _
      rw [← law.col]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => law.nonneg a b)

private def copies {X : Type*} (count : X → ℕ) (S : Finset X) :
    Finset (Σ x : X, Fin (count x)) :=
  S.sigma fun _ => Finset.univ

private theorem card_copies {X : Type*} (count : X → ℕ) (S : Finset X) :
    (copies count S).card = ∑ x ∈ S, count x := by
  simp [copies, Finset.card_sigma]

/-- Give each input token its integer supply of copies and each output
token its integer capacity of copies. Ordinary Hall on these copies
assigns all the supply without exceeding any capacity. -/
theorem integer_relation_transport (R : A → B → Prop) [DecidableRel R]
    (p : A → ℕ) (q : B → ℕ)
    (hall : ∀ S : Finset A, (∑ a ∈ S, p a) ≤ ∑ b ∈ relationImage R S, q b) :
    ∃ J : A → B → ℕ,
      (∀ a, ∑ b, J a b = p a) ∧ (∀ b, ∑ a, J a b ≤ q b) ∧
      ∀ a b, ¬ R a b → J a b = 0 := by
  classical
  let X := Σ a : A, Fin (p a)
  let Y := Σ b : B, Fin (q b)
  let allowed (x : X) (y : Y) : Prop := R x.1 y.1
  have key : ∀ M : Finset X, M.card ≤ (Finset.univ.filter fun y : Y => ∃ x ∈ M, allowed x y).card := by
    intro M
    let S := M.image Sigma.fst
    have subset : M ⊆ copies p S := by
      intro x hx
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    have image : copies q (relationImage R S) ⊆ (Finset.univ.filter fun y : Y => ∃ x ∈ M, allowed x y) := by
      intro y hy
      obtain ⟨a, ha, rel⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1).2
      obtain ⟨x,hx,hxa⟩ := Finset.mem_image.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hx, ?_⟩
      change R x.fst y.fst
      rwa [hxa]
    calc
      M.card ≤ (copies p S).card := Finset.card_le_card subset
      _ ≤ (copies q (relationImage R S)).card := by simpa only [card_copies] using hall S
      _ ≤ _ := Finset.card_le_card image
  obtain ⟨f, inj, respects⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective allowed).mp key
  let J (a : A) (b : B) :=
    ((Finset.univ : Finset (Fin (p a))).filter fun j => (f ⟨a,j⟩).1 = b).card
  refine ⟨J, ?_, ?_, ?_⟩
  · intro a
    unfold J
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
    simp
  · intro b
    let S := Finset.univ.filter fun i : X => (f i).1 = b
    have eq : S = Finset.univ.sigma (fun a => Finset.univ.filter fun j => (f ⟨a,j⟩).1 = b) := by
      apply Finset.ext
      intro x
      constructor
      · intro h
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ x.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x.2, (Finset.mem_filter.mp h).2⟩⟩
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩
    have count : S.card = ∑ a, J a b := by rw [eq, Finset.card_sigma]
    have into : S.image f ⊆ copies q {b} := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩
    rw [← count, ← Finset.card_image_of_injective S inj]
    have card : (copies q ({b} : Finset B)).card = q b :=
      (card_copies q _).trans (Finset.sum_singleton q b)
    exact (Finset.card_le_card into).trans_eq card
  · intro a b no
    have empty : (Finset.univ.filter fun j : Fin (p a) => (f ⟨a,j⟩).1 = b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hx
      have h := (Finset.mem_filter.mp hx).2
      have rel : R a (f ⟨a,j⟩).1 := respects ⟨a,j⟩
      exact no (h ▸ rel)
    simp [J, empty]

end WhichStep.Basic.Testing

end

end

section

/-! ## The average of finitely many numbers -/

namespace WhichStep.Basic.Testing

open MeasureTheory ProbabilityTheory Set Real

noncomputable def avg {n : ℕ} (v : Fin n → ℝ) : ℝ := (∑ i, v i) / n

end WhichStep.Basic.Testing

end

section

/-! ## Hall's condition for coupling nonnegative real masses along a relation -/

open Finset Filter Set
open scoped Topology

noncomputable section

open WhichStep.Basic.Probability (IsSupportedOnRel)
namespace WhichStep.Basic.Testing

open Probability (IsCoupling)

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem approx_supported_table (R : A → B → Prop) [DecidableRel R]
    (p : A → ℝ) (q : B → ℝ) (pn : ∀ a, 0 ≤ p a) (qn : ∀ b, 0 ≤ q b)
    (hall : ∀ S, (∑ a ∈ S, p a) ≤ ∑ b ∈ relationImage R S, q b)
    (m : ℕ) :
    ∃ J : A → B → ℝ,
      (∀ a b, 0 ≤ J a b) ∧
      (∀ a, p a - 1/((m:ℝ)+1) ≤ ∑ b, J a b) ∧
      (∀ a, (∑ b, J a b) ≤ p a) ∧
      (∀ b, (∑ a, J a b) ≤ q b + 1/((m:ℝ)+1)) ∧
      ∀ a b, ¬ R a b → J a b = 0 := by
  let D := (m:ℝ)+1
  have Dpos : 0 < D := by dsimp [D]; positivity
  let l a := ⌊D*p a⌋₊
  let r b := ⌈D*q b⌉₊
  have capacity (S : Finset A) : (∑ a ∈ S, l a) ≤ ∑ b ∈ relationImage R S, r b := by
    have real : (∑ a ∈ S, (l a : ℝ)) ≤ ∑ b ∈ relationImage R S, (r b : ℝ) := by
      calc
        _ ≤ ∑ a ∈ S, D*p a :=
          Finset.sum_le_sum fun a _ => Nat.floor_le (mul_nonneg Dpos.le (pn a))
        _ ≤ ∑ b ∈ relationImage R S, D*q b := by
          simp only [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hall S) Dpos.le
        _ ≤ _ := Finset.sum_le_sum fun b _ => Nat.le_ceil (D*q b)
    exact_mod_cast real
  obtain ⟨K, row, col, support⟩ := integer_relation_transport R l r capacity
  let J (a : A) (b : B) := (K a b : ℝ) / D
  have rs (a : A) : ∑ b, J a b = (l a : ℝ) / D := by
    simp [J, ← Finset.sum_div, ← Nat.cast_sum, row]
  refine ⟨J, fun a b => div_nonneg (by positivity) Dpos.le, ?_, ?_, ?_,
    fun a b disallowed => by simp [J, support a b disallowed]⟩
  · intro a
    rw [rs]
    change p a - 1/D ≤ (l a : ℝ) / D
    apply (le_div_iff₀ Dpos).mpr
    have approx : D*p a < (l a : ℝ)+1 := Nat.lt_floor_add_one (D*p a)
    rw [sub_mul, div_mul_cancel₀ _ Dpos.ne']
    linarith
  · intro a
    rw [rs]
    exact (div_le_iff₀ Dpos).mpr (by simpa [l, mul_comm] using Nat.floor_le (mul_nonneg Dpos.le (pn a)))
  · intro b
    simp only [J, ← Finset.sum_div, ← Nat.cast_sum]
    change ((∑ a, K a b : ℕ) : ℝ) / D ≤ q b + 1/D
    apply (div_le_iff₀ Dpos).mpr
    have approx : (r b : ℝ) < D*q b+1 := Nat.ceil_lt_add_one (mul_nonneg Dpos.le (qn b))
    have cs : ((∑ a, K a b : ℕ) : ℝ) ≤ r b := by exact_mod_cast col b
    rw [add_mul, div_mul_cancel₀ _ Dpos.ne']
    linarith

/-- Two nonnegative finite mass vectors of equal total admit a coupling supported on the
given relation exactly when every subset of the first side has mass at most that of its image. -/
theorem finite_relation_coupling_iff_hall (R : A → B → Prop) [DecidableRel R]
    (p : A → ℝ) (q : B → ℝ) (pn : ∀ a, 0 ≤ p a) (qn : ∀ b, 0 ≤ q b)
    (mass : ∑ a, p a = ∑ b, q b) :
    (∃ J, IsCoupling p q J ∧ IsSupportedOnRel R J) ↔
      ∀ S : Finset A, (∑ a ∈ S, p a) ≤ ∑ b ∈ relationImage R S, q b := by
  constructor
  · rintro ⟨J, law, support⟩ S
    exact relation_coupling_hall R law support S
  · intro hall
    choose J nonneg rowLo rowHi colHi support using approx_supported_table R p q pn qn hall
    let box := Set.Icc (fun (_ : A) (_ : B) => (0:ℝ)) (fun a _ => p a)
    have each (m : ℕ) : J m ∈ box := by
      refine ⟨nonneg m, fun a b => ?_⟩
      exact (Finset.single_le_sum (fun k _ => nonneg m a k) (Finset.mem_univ b)).trans (rowHi m a)
    obtain ⟨K, Kbox, subseq, growing, conv⟩ :=
      (isCompact_Icc (a := fun (_ : A) (_ : B) => (0:ℝ)) (b := fun a _ => p a)).tendsto_subseq each
    have coord (a : A) (b : B) : Tendsto (fun n => J (subseq n) a b) atTop (𝓝 (K a b)) := by
      have cont : Continuous (fun T : A → B → ℝ => T a b) := by fun_prop
      exact cont.continuousAt.tendsto.comp conv
    have rowConv (a : A) :
        Tendsto (fun n => ∑ b, J (subseq n) a b) atTop (𝓝 (∑ b, K a b)) :=
      tendsto_finsetSum _ fun b _ => coord a b
    have colConv (b : B) :
        Tendsto (fun n => ∑ a, J (subseq n) a b) atTop (𝓝 (∑ a, K a b)) :=
      tendsto_finsetSum _ fun a _ => coord a b
    have err : Tendsto (fun n => 1/((subseq n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp growing.tendsto_atTop
    have row (a : A) : ∑ b, K a b = p a := by
      apply le_antisymm (le_of_tendsto' (rowConv a) (fun n => rowHi (subseq n) a))
      have lower : Tendsto (fun n => p a - 1/((subseq n:ℝ)+1)) atTop (𝓝 (p a)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub err
      exact le_of_tendsto_of_tendsto' lower (rowConv a) fun n => rowLo (subseq n) a
    have colLe (b : B) : (∑ a, K a b) ≤ q b := by
      have upper : Tendsto (fun n => q b + 1/((subseq n:ℝ)+1)) atTop (𝓝 (q b)) := by
        simpa only [add_zero] using tendsto_const_nhds.add err
      exact le_of_tendsto_of_tendsto' (colConv b) upper fun n => colHi (subseq n) b
    have sumCol : (∑ b, ∑ a, K a b) = ∑ b, q b := by
      rw [Finset.sum_comm]; simp [row, mass]
    refine ⟨K, ⟨Kbox.1, ?_, ?_⟩, ?_⟩
    · exact row
    · intro b
      exact (Finset.sum_eq_sum_iff_of_le (fun b _ => colLe b)).mp sumCol b (Finset.mem_univ b)
    · intro a b forbidden
      exact tendsto_nhds_unique (coord a b) (by simp only [support _ _ _ forbidden, tendsto_const_nhds])

end WhichStep.Basic.Testing

end

end
