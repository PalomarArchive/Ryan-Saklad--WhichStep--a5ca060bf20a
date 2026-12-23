module

public import WhichStep.Joint.BackwardPassVectors
public import WhichStep.Joint.RowMean

/-! # Editing the first step when the fourth token decides

The recorded run writes the token `c` at every step, and these tokens are certain. A run succeeds
if its fourth token is `w`. Only the first step may be edited.

* `Reaches`: some first token leads to a success.
* `rowMean_four`: for independent laws of the rows, the probability that step 1 passes is a mean
  over the rows of the steps 2, 3 and 4. All later steps can repeat the recorded token.
* `pushMass_answer`, `answers_of_rows`: every single answer in a row has the law that the kernel
  gives.
* `exists_rows_of_table`: a table of answers with a finite noise gives such laws, and the mean is
  then a mean over three independent draws of the noise.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} {j : ℕ}

/-- The history before a step of a constant run. -/
theorem before_const {T : ℕ} (c : V) (i : Fin T) :
    before [] (fun _ : Fin T => c) i = List.replicate i c := by
  rw [before, List.nil_append, List.ofFn_const, List.take_replicate, min_eq_left i.isLt.le]

/-- The run after some first token `a` has the fourth token `w`. The functions give the natural
tokens of the steps 2, 3 and 4 after the earlier tokens. Steps 2 and 3 may also repeat the recorded
token `c`. -/
def Reaches (c w : V) (f₁ : V → V) (f₂ : V → V → V) (f₃ : V → V → V → V) : Prop :=
  ∃ a b d, (b = c ∨ b = f₁ a) ∧ (d = c ∨ d = f₂ a b) ∧ f₃ a b d = w

variable [Fintype V] {c w : V} {g : List V → Bool} {K : TokenKernel V}

open Classical in
/-- If the recorded token is certain, then every single answer keeps its law. -/
theorem pushMass_answer {T : ℕ} {s : Fin T → V} {r : Fin T} {q : StepRow V r → ℝ}
    (hK : IsRowStochastic K) (certain : K (before [] s r) (s r) = 1) (hq : PosteriorRow K s r q)
    (x : Fin r → V) : pushMass (fun z => z x) q = K (List.ofFn x) := by
  funext a
  have mean := rowExpect_answer hK hq certain x fun b => if b = a then 1 else 0
  simpa [rowExpect, pushMass] using mean

open Classical in
/-- If all recorded tokens are certain, then every single answer of the steps 2, 3 and 4 has the law
that the kernel gives. -/
theorem answers_of_rows (hK : IsRowStochastic K)
    (certain : ∀ i : Fin (j + 4), K (before [] (fun _ : Fin (j + 4) => c) i) c = 1)
    {q : (r : Fin (j + 4)) → StepRow V r → ℝ} (hq : ∀ r, PosteriorRow K (fun _ => c) r (q r)) :
    (∀ a, pushMass (fun z : StepRow V 1 => z ![a]) (q ⟨1, by omega⟩) = K [a]) ∧
    (∀ a b, pushMass (fun z : StepRow V 2 => z ![a, b]) (q ⟨2, by omega⟩) = K [a, b]) ∧
    ∀ a b d, pushMass (fun z : StepRow V 3 => z ![a, b, d]) (q ⟨3, by omega⟩) = K [a, b, d] := by
  have one (a : V) : List.ofFn ![a] = [a] := by simp
  have two (a b : V) : List.ofFn ![a, b] = [a, b] := by simp
  have three (a b d : V) : List.ofFn ![a, b, d] = [a, b, d] := by simp
  have r₁ : 1 < j + 4 := by omega
  have r₂ : 2 < j + 4 := by omega
  have r₃ : 3 < j + 4 := by omega
  refine ⟨fun a => ?_, fun a b => ?_, fun a b d => ?_⟩
  · rw [← one]
    exact pushMass_answer (r := ⟨1, r₁⟩) hK (certain _) (hq _) ![a]
  · rw [← two]
    exact pushMass_answer (r := ⟨2, r₂⟩) hK (certain _) (hq _) ![a, b]
  · rw [← three]
    exact pushMass_answer (r := ⟨3, r₃⟩) hK (certain _) (hq _) ![a, b, d]

/-- The way to decide equality of answers does not matter. -/
theorem pushMass_decEq {X A : Type} {_ : Fintype X} (d d' : DecidableEq A) (f : X → A)
    (p : X → ℝ) : @pushMass X A _ d f p = @pushMass X A _ d' f p := by
  rw [Subsingleton.elim d d']

/-! ### Paths of four tokens -/

omit [Fintype V] in
/-- After four tokens nothing is open: the later steps can repeat the recorded token. -/
theorem succeeds_four (grade : ∀ x : Fin (j + 4) → V, g (List.ofFn x) = true ↔ x ⟨3, by omega⟩ = w)
    (z : (r : Fin (j + 4)) → StepRow V r) (B : Finset (Fin 4 → V)) :
    Succeeds (fun _ => c) g {0} z 4 B ↔ ∃ y ∈ B, y 3 = w := by
  constructor
  · rintro ⟨x, win, ⟨y, hy, agree⟩, -⟩
    refine ⟨y, hy, ?_⟩
    rw [grade, agree ⟨3, by omega⟩ (by norm_num)] at win
    exact win
  · rintro ⟨y, hy, win⟩
    refine ⟨fun i => if lt : i.val < 4 then y ⟨i, lt⟩ else c, ?_, ⟨y, hy, fun i lt => ?_⟩,
      fun i le => .inr (.inl (dite_eq_right (not_lt.mpr le)))⟩
    · rw [grade]
      exact win
    · exact dite_eq_left lt

/-- The first step may take any token. -/
theorem nextStarts_first {s : Fin (j + 4) → V} (z : StepRow V 0) :
    nextStarts s {0} ⟨0, by omega⟩ z {Fin.elim0} = Finset.univ := by
  refine Finset.eq_univ_of_forall fun y => mem_nextStarts.mpr ?_
  refine ⟨Fin.elim0, Finset.mem_singleton_self _, y 0, .inl (by simp), ?_⟩
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rfl

/-- The steps 2, 3 and 4 can reach a history with the fourth token `w` exactly if the run after some
first token does so. -/
theorem exists_nextStarts_iff (ne : c ≠ w) (z₁ : StepRow V 1) (z₂ : StepRow V 2)
    (z₃ : StepRow V 3) :
    (∃ y : Fin 4 → V, y ∈ nextStarts (fun _ : Fin (j + 4) => c) {0} ⟨3, by omega⟩ z₃
      (nextStarts (fun _ : Fin (j + 4) => c) {0} ⟨2, by omega⟩ z₂
        (nextStarts (fun _ : Fin (j + 4) => c) {0} ⟨1, by omega⟩ z₁ Finset.univ)) ∧ y 3 = w) ↔
      Reaches c w (fun a => z₁ ![a]) (fun a b => z₂ ![a, b]) fun a b d => z₃ ![a, b, d] := by
  have out (m : ℕ) (hm : m < j + 4) (pos : 0 < m) :
      (⟨m, hm⟩ : Fin (j + 4)) ∉ ({0} : Finset (Fin (j + 4))) := by
    simp [Fin.ext_iff, pos.ne']
  have one (x : Fin 1 → V) : x = ![x 0] := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl
  have two (a b : V) : Fin.snoc (α := fun _ => V) ![a] b = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  have three (a b d : V) : Fin.snoc (α := fun _ => V) ![a, b] d = ![a, b, d] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨_, hy, win⟩
    obtain ⟨_, hx₃, e, he, rfl⟩ := mem_nextStarts.mp hy
    obtain ⟨_, hx₂, d, hd, rfl⟩ := mem_nextStarts.mp hx₃
    obtain ⟨x, -, b, hb, rfl⟩ := mem_nextStarts.mp hx₂
    replace hb := hb.resolve_left (out 1 _ (by norm_num))
    replace hd := hd.resolve_left (out 2 _ (by norm_num))
    replace he := he.resolve_left (out 3 _ (by norm_num))
    obtain rfl : e = w := win
    rw [one x] at hb hd he
    replace he := he.resolve_left ne.symm
    erw [two] at hd he
    erw [three] at he
    exact ⟨x 0, b, d, hb, hd, he.symm⟩
  · rintro ⟨a, b, d, hb, hd, win⟩
    exact ⟨Fin.snoc (α := fun _ => V) ![a, b, d] w, mem_nextStarts.mpr
      ⟨![a, b, d], mem_nextStarts.mpr ⟨![a, b], mem_nextStarts.mpr
        ⟨![a], Finset.mem_univ _, b, .inr hb, two a b⟩, d, .inr hd, three a b d⟩, w,
        .inr (.inr win.symm), rfl⟩, rfl⟩

/-! ### The probability that step 1 passes -/

section Vectors

variable {s : Fin (j + 4) → V} {q : (r : Fin (j + 4)) → StepRow V r → ℝ}

open Classical in
/-- After four tokens the success probability is one or zero. -/
theorem successVector_four
    (grade : ∀ x : Fin (j + 4) → V, g (List.ofFn x) = true ↔ x ⟨3, by omega⟩ = w)
    (law : ∀ r, IsProbVec (q r)) (B : Finset (Fin 4 → V)) :
    successVector (fun _ : Fin (j + 4) => c) g {0} q 4 B = if ∃ y ∈ B, y 3 = w then 1 else 0 := by
  simp only [successVector, succeeds_four grade]
  by_cases h : ∃ y ∈ B, y 3 = w
  · simp only [h, ite_true]
    rw [show {z : (r : Fin (j + 4)) → StepRow V r | True} = Set.univ from Set.ofPred_true,
      eventMass_univ, (isProbVec_tensor law).sum_eq_one]
  · simp only [h, ite_false]
    rw [show {z : (r : Fin (j + 4)) → StepRow V r | False} = ∅ from Set.ofPred_false,
      eventMass_empty]

open Classical in
/-- The first four steps, one after the other. -/
theorem successVector_zero (law : ∀ r, IsProbVec (q r)) :
    successVector s g {0} q 0 {Fin.elim0} =
      ∑ z₁ : StepRow V 1, q ⟨1, by omega⟩ z₁ * ∑ z₂ : StepRow V 2, q ⟨2, by omega⟩ z₂ *
        ∑ z₃ : StepRow V 3, q ⟨3, by omega⟩ z₃ * successVector s g {0} q 4
          (nextStarts s {0} ⟨3, by omega⟩ z₃ (nextStarts s {0} ⟨2, by omega⟩ z₂
            (nextStarts s {0} ⟨1, by omega⟩ z₁ Finset.univ))) := by
  have step (r : Fin (j + 4)) (B : Finset (Fin r → V)) :
      successVector s g {0} q r B =
        ∑ z, q r z * successVector s g {0} q (r + 1) (nextStarts s {0} r z B) :=
    congrFun (successVector_step r (law r)) B
  have total : ∑ z : StepRow V 0, q ⟨0, by omega⟩ z = 1 := (law ⟨0, by omega⟩).sum_eq_one
  have first : successVector s g {0} q 0 {Fin.elim0} =
      ∑ z : StepRow V 0, q ⟨0, by omega⟩ z * successVector s g {0} q 1 Finset.univ :=
    (step ⟨0, by omega⟩ {Fin.elim0}).trans (Finset.sum_congr rfl fun z _ =>
      congrArg (fun B => q ⟨0, by omega⟩ z * successVector s g {0} q 1 B) (nextStarts_first z))
  rw [first, ← Finset.sum_mul, total, one_mul]
  refine (step ⟨1, by omega⟩ Finset.univ).trans (Finset.sum_congr rfl fun z₁ _ => congrArg _ ?_)
  refine (step ⟨2, by omega⟩ _).trans (Finset.sum_congr rfl fun z₂ _ => congrArg _ ?_)
  exact step ⟨3, by omega⟩ _

end Vectors

variable [Inhabited V]

open Classical in
/-- **The probability that step 1 passes**, for given independent laws of the rows. Only the rows of
the steps 2, 3 and 4 matter. -/
theorem rowMean_four (ne : c ≠ w)
    (grade : ∀ x : Fin (j + 4) → V, g (List.ofFn x) = true ↔ x ⟨3, by omega⟩ = w)
    (hs : Observed K fun _ : Fin (j + 4) => c) {q : (r : Fin (j + 4)) → StepRow V r → ℝ}
    (hq : ∀ r, PosteriorRow K (fun _ => c) r (q r)) :
    rowMean q (Pass (T := j + 4) g {0}) =
      ∑ z₁ : StepRow V 1, q ⟨1, by omega⟩ z₁ * ∑ z₂ : StepRow V 2, q ⟨2, by omega⟩ z₂ *
        ∑ z₃ : StepRow V 3, q ⟨3, by omega⟩ z₃ * if Reaches c w (fun a => z₁ ![a])
          (fun a b => z₂ ![a, b]) (fun a b d => z₃ ![a, b, d]) then 1 else 0 := by
  have fail : g (List.ofFn fun _ : Fin (j + 4) => c) = false := by
    rw [← Bool.not_eq_true, grade]
    exact ne
  rw [rowMean_pass hs hq fail, successVector_zero fun r => (hq r).law]
  refine Finset.sum_congr rfl fun z₁ _ => congrArg _ (Finset.sum_congr rfl fun z₂ _ => congrArg _
    (Finset.sum_congr rfl fun z₃ _ => congrArg _ ?_))
  rw [successVector_four grade fun r => (hq r).law]
  simp only [exists_nextStarts_iff ne]

open Classical in
/-- **A table with a finite noise.** Every step draws its own noise from the law `p`. Let every
single answer have the law that the kernel gives. Then the rows have possible laws, and step 1
passes with the mean over three independent draws. -/
theorem exists_rows_of_table (ne : c ≠ w)
    (grade : ∀ x : Fin (j + 4) → V, g (List.ofFn x) = true ↔ x ⟨3, by omega⟩ = w)
    (certain : ∀ i : Fin (j + 4), K (before [] (fun _ : Fin (j + 4) => c) i) c = 1)
    {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (law : IsProbVec p) {f : List V → Ω → V}
    (fair : ∀ h, pushMass (f h) p = K h) (recorded : ∀ m ω, f (List.replicate m c) ω = c) :
    ∃ q : (r : Fin (j + 4)) → StepRow V r → ℝ, (∀ r, PosteriorRow K (fun _ => c) r (q r)) ∧
      rowMean q (Pass (T := j + 4) g {0}) = ∑ ω₁, p ω₁ * ∑ ω₂, p ω₂ * ∑ ω₃, p ω₃ *
        if Reaches c w (fun a => f [a] ω₁) (fun a b => f [a, b] ω₂) (fun a b d => f [a, b, d] ω₃)
          then 1 else 0 := by
  let q (r : ℕ) : StepRow V r → ℝ := seededRow (rowOf f r) p
  have mean (r : ℕ) (v : StepRow V r → ℝ) : ∑ z, q r z * v z = ∑ ω, p ω * v (rowOf f r ω) :=
    rowExpect_seeded (rowOf f r) p v
  have possible (r : Fin (j + 4)) : PosteriorRow K (fun _ => c) r (q r) := by
    refine posteriorRow_seeded law (fun ω => ?_) fun x a => ?_
    · rw [rowOf, ofFn_past, before_const, recorded]
    · rw [certain, one_mul, ← fair, Finset.sum_filter]
      exact le_rfl
  refine ⟨fun r => q r, possible, ?_⟩
  rw [rowMean_four ne grade (fun i => by rw [certain]; exact one_pos) possible]
  refine (mean 1 _).trans (Finset.sum_congr rfl fun ω₁ _ => congrArg _ ?_)
  refine (mean 2 _).trans (Finset.sum_congr rfl fun ω₂ _ => congrArg _ ?_)
  exact mean 3 _

end WhichStep.Joint
