module

public import WhichStep.Basic.Execution
public import WhichStep.Basic.Sampling

/-! # Token kernels, tapes of noise, runs and query trees -/

@[expose] public section

section

/-! ## Hard interventions

On a program `Program U V` with variables `V : Fin n → Type`, an `Intervention V` assigns to every
variable an optional override. `clamp f d` replaces the structural equation of every overridden
variable by the constant override and keeps every other equation.
-/

namespace WhichStep.Basic.Sequence

universe u v

/-- One optional override per variable: `none` keeps the structural equation,
`some a` sets the variable to `a`. -/
abbrev Intervention {n : Nat} (V : Fin n → Type v) := (i : Fin n) → Option (V i)

/-- The null intervention. -/
def Intervention.observe {n : Nat} (V : Fin n → Type v) : Intervention V := fun _ => none

/-- Apply a hard intervention to a program. -/
def clamp {U : Type u} {n : Nat} {V : Fin n → Type v} (f : Execution.Program U V) (d : Intervention V) :
    Execution.Program U V where
  step i pre u := (d i).getD (f.step i pre u)

section Program

variable {U : Type u} {n : Nat} {V : Fin n → Type v}

theorem clamp_step (f : Execution.Program U V) (d : Intervention V) (i : Fin n) (pre : Execution.Prefix V i) (u : U) :
    (clamp f d).step i pre u = (d i).getD (f.step i pre u) := rfl

/-- An overridden variable takes its override. -/
theorem eval_clamp_of_some (f : Execution.Program U V) (d : Intervention V) (u : U) {j : Fin n} {a : V j}
    (h : d j = some a) : (clamp f d).eval u j = a := by
  rw [Execution.Program.eval_eq, clamp_step, h]
  rfl

/-- A variable that is not overridden follows its own equation at the
intervened prefix. -/
theorem eval_clamp_of_none (f : Execution.Program U V) (d : Intervention V) (u : U) {i : Fin n}
    (h : d i = none) : (clamp f d).eval u i = f.step i (Execution.restrict ((clamp f d).eval u) i) u := by
  rw [Execution.Program.eval_eq, clamp_step, h]
  rfl

end Program

/-! ### Overrides along a rollout -/

section Rollout

variable {V : Type*}

/-- A deterministic step that obeys an override read from the tape. -/
def clampStep (step : List V → V) (g : List V) (o : Option V) : V := o.getD (step g)

end Rollout

end WhichStep.Basic.Sequence

end

section

/-! ## Noise tapes

A noise tape of length `n` over a noise space `U` is a tuple `Fin n → U`, one
coordinate per generation step. Its law `tapeLaw μ n` is Mathlib's product
measure `Measure.pi (fun _ => μ)`: independent coordinates, each with law `μ`.
-/

namespace WhichStep.Basic.Sequence

open MeasureTheory ProbabilityTheory

universe u

variable {U : Type*} [MeasurableSpace U]

/-- The law of an iid noise tape of length `n`, each coordinate with law `μ`. -/
noncomputable abbrev tapeLaw (μ : Measure U) (n : ℕ) : Measure (Fin n → U) :=
  Measure.pi fun _ => μ

instance tapeLaw.instIsProbabilityMeasure (μ : Measure U) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (tapeLaw μ n) := by
  unfold tapeLaw; infer_instance

/-- Every coordinate of the tape has law `μ`. -/
theorem tapeLaw_map_eval (μ : Measure U) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) :
    (tapeLaw μ n).map (fun u => u i) = μ :=
  (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq

theorem measurePreserving_tape_eval (μ : Measure U) [IsProbabilityMeasure μ] {n : ℕ}
    (i : Fin n) : MeasurePreserving (fun u : Fin n → U => u i) (tapeLaw μ n) μ :=
  measurePreserving_eval (fun _ : Fin n => μ) i

/-- The coordinates of the tape are independent. -/
theorem tapeLaw_iIndepFun (μ : Measure U) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (u : Fin n → U) => u i) (tapeLaw μ n) :=
  iIndepFun_pi (X := fun _ (x : U) => x) fun _ => aemeasurable_id

/-- Box sets have product mass. -/
theorem tapeLaw_pi (μ : Measure U) [SigmaFinite μ] {n : ℕ} (s : Fin n → Set U) :
    tapeLaw μ n (Set.univ.pi s) = ∏ i, μ (s i) :=
  Measure.pi_pi _ s

/-- Splitting off the first coordinate: a tape of length `n+1` is a first
coordinate and an independent tape of length `n`. -/
theorem tapeLaw_succ (μ : Measure U) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => U) 0)
      (tapeLaw μ (n+1)) (μ.prod (tapeLaw μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0

end WhichStep.Basic.Sequence

end

section

/-! ## Infinite iid tapes

An infinite iid tape over a noise space `U`, indexed by a type `ι`, has law
`Measure.infinitePi (fun _ : ι => μ)`: independent coordinates, each with law `μ`.
Every statement here is about that law and holds for any index type unless it
names `ℕ`.

A single coordinate has law `μ`: that is Mathlib's `measurePreserving_eval_infinitePi`.
-/

namespace WhichStep.Basic.Sequence

open MeasureTheory ProbabilityTheory

variable {ι α β U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]

theorem measurable_comp_index (f : α → ι) :
    Measurable (fun (x : ι → U) (i : α) => x (f i)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (f i)

/-- Reading an iid tape along an injective map of indices gives an iid tape. -/
theorem measurePreserving_infinitePi_comp {f : α → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → U) (i : α) => x (f i))
      (Measure.infinitePi fun _ : ι => μ) (Measure.infinitePi fun _ : α => μ) :=
  ⟨measurable_comp_index f, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) hf⟩

/-- Reading an iid tape along an injective finite family of indices gives the finite
iid product. -/
theorem measurePreserving_infinitePi_comp_fintype [Fintype α] {f : α → ι}
    (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → U) (i : α) => x (f i))
      (Measure.infinitePi fun _ : ι => μ) (Measure.pi fun _ : α => μ) := by
  have h := measurePreserving_infinitePi_comp μ hf
  have e : Measure.infinitePi (fun _ : α => μ) = Measure.pi fun _ : α => μ := by
    rw [Measure.infinitePi_eq_pi]
  rwa [e] at h

/-- The first `n` coordinates of an iid tape form an iid tape of length `n`. -/
theorem measurePreserving_infinitePi_prefix (n : ℕ) :
    MeasurePreserving (fun (x : ℕ → U) (i : Fin n) => x i)
      (Measure.infinitePi fun _ : ℕ => μ) (tapeLaw μ n) :=
  measurePreserving_infinitePi_comp_fintype μ Fin.val_injective

/-- The coordinates of an iid tape on disjoint index sets are independent. -/
theorem indepFun_infinitePi_restrict {S T : Set ι} (h : Disjoint S T) :
    IndepFun (fun (x : ι → U) (i : S) => x i) (fun (x : ι → U) (i : T) => x i)
      (Measure.infinitePi fun _ : ι => μ) :=
  (iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ (u : U) => u)
    fun _ => measurable_id).indepFun_set S T h fun i => measurable_pi_apply i

/-- Families of coordinates read along index maps with disjoint ranges are
independent. -/
theorem indepFun_infinitePi_comp_of_disjoint {a : α → ι} {b : β → ι}
    (h : Disjoint (Set.range a) (Set.range b)) :
    IndepFun (fun (x : ι → U) (i : α) => x (a i)) (fun (x : ι → U) (j : β) => x (b j))
      (Measure.infinitePi fun _ : ι => μ) :=
  (indepFun_infinitePi_restrict μ h).comp
    (φ := fun (y : Set.range a → U) (i : α) => y ⟨a i, Set.mem_range_self i⟩)
    (ψ := fun (y : Set.range b → U) (j : β) => y ⟨b j, Set.mem_range_self j⟩)
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

/-- Two injective readings of an iid tape on disjoint index ranges are a pair of
independent iid tapes. -/
theorem measurePreserving_infinitePi_pair {a : α → ι} {b : β → ι}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : Disjoint (Set.range a) (Set.range b)) :
    MeasurePreserving (fun x : ι → U => ((fun i => x (a i)), fun j => x (b j)))
      (Measure.infinitePi fun _ : ι => μ)
      ((Measure.infinitePi fun _ : α => μ).prod (Measure.infinitePi fun _ : β => μ)) := by
  refine ⟨(measurable_comp_index a).prodMk (measurable_comp_index b), ?_⟩
  rw [(indepFun_infinitePi_comp_of_disjoint μ h).map_prod_eq_prod_map_map
      (measurable_comp_index a).aemeasurable (measurable_comp_index b).aemeasurable,
    (measurePreserving_infinitePi_comp μ ha).map_eq, (measurePreserving_infinitePi_comp μ hb).map_eq]

/-- The first coordinate and the remaining tape are independent, with laws `μ` and
the iid tape. -/
theorem measurePreserving_infinitePi_head_tail :
    MeasurePreserving (fun x : ℕ → U => (x 0, fun i => x (i + 1)))
      (Measure.infinitePi fun _ : ℕ => μ) (μ.prod (Measure.infinitePi fun _ : ℕ => μ)) := by
  have h := measurePreserving_infinitePi_pair μ (a := fun _ : Unit => 0)
    (b := fun i : ℕ => i + 1) (fun _ _ _ => rfl) (add_left_injective 1) (by
      rw [Set.disjoint_left]
      rintro _ ⟨_, rfl⟩ ⟨j, hj⟩
      simp only at hj
      omega)
  have head : MeasurePreserving (fun y : Unit → U => y ())
      (Measure.infinitePi fun _ : Unit => μ) μ :=
    measurePreserving_eval_infinitePi (fun _ : Unit => μ) ()
  exact (head.prod (MeasurePreserving.id _)).comp h

end WhichStep.Basic.Sequence

end

section

/-! ## Adaptive query trees

A leaf returns a result. At a query node, the oracle's answer determines the next tree.
`run` returns the output, `queries` lists the queries in order with repetitions and `depth`
counts them. Two oracles agreeing on these queries give the same run.
-/

namespace WhichStep.Basic.Sequence

universe u v w

/-- A chronological log of queries (or actions) with their answers. -/
abbrev Transcript (Q : Type u) (A : Type v) := List (Q × A)

/-- A deterministic adaptive query strategy with output in `O`. -/
inductive QueryTree (Q : Type u) (A : Type v) (O : Type w) : Type (max u v w) where
  | done (out : O)
  | ask (q : Q) (next : A → QueryTree Q A O)

namespace QueryTree

variable {Q : Type u} {A : Type v} {O : Type w} {P : Type*}

/-- The output of the strategy against an oracle. -/
def run (oracle : Q → A) : QueryTree Q A O → O
  | .done o => o
  | .ask q next => run oracle (next (oracle q))

/-- The queries actually asked, in order. -/
def queries (oracle : Q → A) : QueryTree Q A O → List Q
  | .done _ => []
  | .ask q next => q :: queries oracle (next (oracle q))

/-- The number of queries on the realized path. -/
def depth (oracle : Q → A) (t : QueryTree Q A O) : ℕ := (queries oracle t).length

/-- Sequential composition: run `t`, then the strategy chosen from its output. -/
def bind (t : QueryTree Q A O) (f : O → QueryTree Q A P) : QueryTree Q A P :=
  match t with
  | .done o => f o
  | .ask q next => .ask q fun a => (next a).bind f

/-- The longest path over all answers. -/
def maxDepth [Fintype A] : QueryTree Q A O → ℕ
  | .done _ => 0
  | .ask _ next => (Finset.univ.sup fun a => maxDepth (next a)) + 1

@[simp] theorem run_done (oracle : Q → A) (o : O) : run oracle (.done o : QueryTree Q A O) = o :=
  rfl

@[simp] theorem run_ask (oracle : Q → A) (q : Q) (next : A → QueryTree Q A O) :
    run oracle (.ask q next) = run oracle (next (oracle q)) := rfl

@[simp] theorem queries_done (oracle : Q → A) (o : O) :
    queries oracle (.done o : QueryTree Q A O) = [] := rfl

@[simp] theorem queries_ask (oracle : Q → A) (q : Q) (next : A → QueryTree Q A O) :
    queries oracle (.ask q next) = q :: queries oracle (next (oracle q)) := rfl

/-- Oracles that agree on the queries actually asked give the same output. -/
theorem run_congr (t : QueryTree Q A O) (f g : Q → A)
    (agree : ∀ q ∈ queries f t, f q = g q) : run f t = run g t := by
  induction t with
  | done => rfl
  | ask q next ih =>
    have hq := agree q (by simp)
    simp only [run_ask, ← hq]
    exact ih _ fun r hr => agree r (by simp [hr])

@[simp] theorem run_bind (oracle : Q → A) (t : QueryTree Q A O) (f : O → QueryTree Q A P) :
    run oracle (t.bind f) = run oracle (f (run oracle t)) := by
  induction t with
  | done => rfl
  | ask q next ih => exact ih _

@[simp] theorem queries_bind (oracle : Q → A) (t : QueryTree Q A O) (f : O → QueryTree Q A P) :
    queries oracle (t.bind f) = queries oracle t ++ queries oracle (f (run oracle t)) := by
  induction t with
  | done => rfl
  | ask q next ih => exact congrArg (List.cons q) (ih _)

theorem depth_bind (oracle : Q → A) (t : QueryTree Q A O) (f : O → QueryTree Q A P) :
    depth oracle (t.bind f) = depth oracle t + depth oracle (f (run oracle t)) := by
  simp [depth]

end QueryTree

end WhichStep.Basic.Sequence

end

section

namespace WhichStep.Basic.Sequence

/-- An adaptive strategy of depth at most `q` on a family of oracles has at
most `card A ^ q` distinct outputs when each answer belongs to a finite
nonempty alphabet `A`. The upper bound only uses realized path lengths. -/
theorem QueryTree.card_run_image_le_card_pow {S Q A O : Type*}
    [Fintype A] [Nonempty A] [DecidableEq O]
    (oracle : S → Q → A) (targets : Finset S) (t : QueryTree Q A O) {q : ℕ}
    (budget : ∀ s ∈ targets, t.depth (oracle s) ≤ q) :
    (targets.image fun s => t.run (oracle s)).card ≤ Fintype.card A ^ q := by
  classical
  induction t generalizing targets q with
  | done o =>
    have subset : (targets.image fun s => (QueryTree.done o : QueryTree Q A O).run (oracle s)) ⊆ {o} := by
      intro o' ho
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ho
      simp
    exact (Finset.card_le_card subset).trans
      (by simpa using Nat.one_le_pow q (Fintype.card A) Fintype.card_pos)
  | ask x next ih =>
    cases q with
    | zero =>
      have empty : targets = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs => by
        have h := budget s hs
        simp [QueryTree.depth] at h
      simp [empty]
    | succ q =>
      let branch (a : A) := targets.filter fun s => oracle s x = a
      let outputs (a : A) := (branch a).image fun s => (next a).run (oracle s)
      have incl : (targets.image fun s => (QueryTree.ask x next).run (oracle s)) ⊆
          Finset.univ.biUnion outputs := by
        intro o ho
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho
        refine Finset.mem_biUnion.mpr ⟨oracle s x, Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩, rfl⟩
      have branchBound (a : A) : (outputs a).card ≤ Fintype.card A ^ q := by
        apply ih a (branch a)
        intro s hs
        obtain ⟨hs, ans⟩ := Finset.mem_filter.mp hs
        exact Nat.le_of_succ_le_succ (by simpa [QueryTree.depth, ans] using budget s hs)
      calc
        _ ≤ (Finset.univ.biUnion outputs).card := Finset.card_le_card incl
        _ ≤ ∑ a, (outputs a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : A, Fintype.card A ^ q := Finset.sum_le_sum fun a _ => branchBound a
        _ = Fintype.card A ^ (q+1) := by simp [pow_succ, Nat.mul_comm]

/-- At most two to the depth many outputs arise with Boolean answers. -/
theorem QueryTree.card_run_image_le_two_pow {S Q O : Type*} [DecidableEq O]
    (oracle : S → Q → Bool) (targets : Finset S) (t : QueryTree Q Bool O) {q : ℕ}
    (budget : ∀ s ∈ targets, t.depth (oracle s) ≤ q) :
    (targets.image fun s => t.run (oracle s)).card ≤ 2 ^ q := by
  simpa only [Fintype.card_bool] using t.card_run_image_le_card_pow oracle targets budget

end WhichStep.Basic.Sequence

end

section

/-! ## Combining query trees and counting their queries -/

namespace WhichStep.Basic.Sequence

namespace QueryTree

open Finset

universe u v w

variable {Q : Type u} {A : Type v} {O : Type w} {P : Type*}

/-! ### Combinators -/

/-- Post-process the output of a tree. -/
def map (f : O → P) (t : QueryTree Q A O) : QueryTree Q A P := t.bind fun o => .done (f o)

@[simp] theorem run_map (oracle : Q → A) (f : O → P) (t : QueryTree Q A O) :
    (t.map f).run oracle = f (t.run oracle) := by
  simp [map]

@[simp] theorem queries_map (oracle : Q → A) (f : O → P) (t : QueryTree Q A O) :
    (t.map f).queries oracle = t.queries oracle := by
  simp [map]

@[simp] theorem depth_map (oracle : Q → A) (f : O → P) (t : QueryTree Q A O) :
    (t.map f).depth oracle = t.depth oracle := by
  simp [depth]

section AskAll

variable [DecidableEq Q]

/-- Ask the listed queries and return the oracle's answers written over `default`. -/
def askAll : List Q → (Q → A) → QueryTree Q A (Q → A)
  | [], default => .done default
  | q :: qs, default => .ask q fun a => askAll qs (Function.update default q a)

@[simp] theorem queries_askAll (oracle : Q → A) (qs : List Q) (default : Q → A) :
    (askAll qs default).queries oracle = qs := by
  induction qs generalizing default with
  | nil => rfl
  | cons q qs ih => simp [askAll, ih]

@[simp] theorem depth_askAll (oracle : Q → A) (qs : List Q) (default : Q → A) :
    (askAll qs default).depth oracle = qs.length := by
  simp [depth]

theorem run_askAll (oracle : Q → A) (qs : List Q) (default : Q → A) :
    (askAll qs default).run oracle = fun q => if q ∈ qs then oracle q else default q := by
  induction qs generalizing default with
  | nil => rfl
  | cons p qs ih =>
    funext q
    simp only [askAll, run_ask, ih, List.mem_cons]
    by_cases hq : q ∈ qs
    · simp [hq]
    · by_cases hp : q = p
      · subst hp; simp [hq]
      · simp [hq, hp]

/-- Read the listed queries into `default`, then apply `f`. -/
def readThen (qs : List Q) (default : Q → A) (f : (Q → A) → O) : QueryTree Q A O :=
  (askAll qs default).map f

/-- If `f` depends only on the listed queries, reading them computes `f` at the
oracle. -/
theorem run_readThen (oracle : Q → A) (qs : List Q) (default : Q → A) (f : (Q → A) → O)
    (local_ : ∀ g g' : Q → A, (∀ q ∈ qs, g q = g' q) → f g = f g') :
    (readThen qs default f).run oracle = f oracle := by
  rw [readThen, run_map, run_askAll]
  exact local_ _ _ fun q hq => by simp [hq]

@[simp] theorem depth_readThen (oracle : Q → A) (qs : List Q) (default : Q → A)
    (f : (Q → A) → O) : (readThen qs default f).depth oracle = qs.length := by
  simp [readThen]

end AskAll

end QueryTree

end WhichStep.Basic.Sequence

end

section

/-! ## Token kernels and path masses

An autoregressive sequence model over a token type `V` is a *token kernel*
`p : List V → V → ℝ`: at every finite history `h` it gives the mass `p h v` of
the next token `v`. Nothing here assumes the masses are nonnegative or sum to
one; theorems take those conditions as hypotheses (`∀ h v, 0 ≤ p h v`,
`∀ h, ∑ v, p h v = 1`), so substochastic kernels (survival masses, minima of
two kernels) are covered too.

A *joint policy* `J : List V → List V → V → V → ℝ` gives, at a pair of
histories, a table of joint masses for the next pair of tokens.

* `traceMass p h n x = ∏ t, p (before h x t) (x t)` is the mass of the
  continuation `x : Fin n → V` from history `h`.
* `coupledTrace J h k n x y` is the joint mass of the pair of continuations
  `x, y` from the pair of histories `h, k`.
-/

namespace WhichStep.Basic.Sequence

open Probability (IsProbVec IsRowStochastic)

/-- An autoregressive sequence model: next-token masses at every history. -/
abbrev TokenKernel (V : Type*) := List V → V → ℝ

/-- A joint next-token table at every pair of histories. -/
abbrev JointPolicy (V : Type*) := List V → List V → V → V → ℝ

variable {V : Type*}

/-- The mass of a prescribed sequence of `n` future tokens after history `h`. -/
def traceMass (p : TokenKernel V) (h : List V) : (n : ℕ) → (Fin n → V) → ℝ
  | 0, _ => 1
  | n+1, x => p h (x 0) * traceMass p (h ++ [x 0]) n (Fin.tail x)

/-- The joint mass of a pair of continuations when both replicas condition on
their joint past through the policy `J`. -/
def coupledTrace (J : JointPolicy V) (h k : List V) :
    (n : ℕ) → (Fin n → V) → (Fin n → V) → ℝ
  | 0, _, _ => 1
  | n+1, x, y => J h k (x 0) (y 0) *
    coupledTrace J (h ++ [x 0]) (k ++ [y 0]) n (Fin.tail x) (Fin.tail y)

/-- The history seen at position `i` of a continuation `x` of `h`. -/
def before (h : List V) {T : ℕ} (x : Fin T → V) (i : Fin T) : List V :=
  h ++ (List.ofFn x).take i.val

/-! ### Sums over paths -/

/-- A sum over paths of length `n+1` splits into the first token and the rest. -/
theorem sum_cons [Fintype V] {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n+1) → V) → M) :
    ∑ x, f x = ∑ v, ∑ w : Fin n → V, f (Fin.cons v w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

/-! ### Basic lemmas for `traceMass` -/

@[simp] theorem traceMass_zero (p : TokenKernel V) (h : List V) (x : Fin 0 → V) :
    traceMass p h 0 x = 1 := rfl

theorem traceMass_succ (p : TokenKernel V) (h : List V) (n : ℕ) (x : Fin (n+1) → V) :
    traceMass p h (n+1) x = p h (x 0) * traceMass p (h ++ [x 0]) n (Fin.tail x) := rfl

@[simp] theorem traceMass_cons (p : TokenKernel V) (h : List V) (n : ℕ) (v : V)
    (x : Fin n → V) : traceMass p h (n+1) (Fin.cons v x) = p h v * traceMass p (h ++ [v]) n x := rfl

theorem traceMass_nonneg (p : TokenKernel V) (hp : ∀ h v, 0 ≤ p h v) (h : List V) (n : ℕ)
    (x : Fin n → V) : 0 ≤ traceMass p h n x := by
  induction n generalizing h with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (hp _ _) (ih _ _)

/-- A normalized kernel gives a normalized path law at every horizon. -/
theorem traceMass_sum [Fintype V] {p : TokenKernel V} (pm : ∀ h, ∑ v, p h v = 1)
    (h : List V) (n : ℕ) : ∑ x, traceMass p h n x = 1 := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [sum_cons]
    simp only [traceMass_cons, ← Finset.mul_sum, ih, mul_one, pm]

/-- The real path masses of a stochastic token kernel form a probability vector. -/
theorem isProbVec_traceMass [Fintype V] {K : TokenKernel V} (hK : IsRowStochastic K) (h : List V)
    (n : ℕ) : IsProbVec (traceMass K h n) :=
  ⟨traceMass_nonneg _ hK.nonneg h n, traceMass_sum hK.sum_eq_one h n⟩

private theorem traceMass_cast (p : TokenKernel V) (h : List V) {m n : ℕ}
    (he : m = n) (x : Fin n → V) : traceMass p h m (x ∘ Fin.cast he) = traceMass p h n x := by
  subst he
  rfl

/-- A path mass factors into a prefix mass and a continuation mass at the
full resulting history. -/
theorem traceMass_append (p : TokenKernel V) (h : List V) {t r : ℕ}
    (x : Fin t → V) (y : Fin r → V) :
    traceMass p h (t + r) (Fin.append x y) =
      traceMass p h t x * traceMass p (h ++ List.ofFn x) r y := by
  induction t generalizing h with
  | zero =>
    rw [Fin.append_left_nil x y rfl, traceMass_cast]
    simp [traceMass]
  | succ t ih =>
    have he := Fin.append_cons (x 0) (Fin.tail x) y
    rw [Fin.cons_self_tail] at he
    rw [he, traceMass_cast]
    simp only [traceMass, Fin.cons_zero, Fin.tail_cons, ih, List.ofFn_succ,
      List.append_assoc, List.singleton_append, mul_assoc]
    rfl

theorem before_zero (h : List V) {n : ℕ} (x : Fin (n+1) → V) : before h x 0 = h := by
  simp [before]

theorem before_succ (h : List V) {n : ℕ} (x : Fin (n+1) → V) (i : Fin n) :
    before h x i.succ = before (h ++ [x 0]) (Fin.tail x) i := by
  simp [before, List.ofFn_succ, List.append_assoc]
  rfl

/-- The path mass is the product of the conditional masses along the path. -/
theorem traceMass_prod (p : TokenKernel V) (h : List V) (T : ℕ) (x : Fin T → V) :
    traceMass p h T x = ∏ t, p (before h x t) (x t) := by
  induction T generalizing h with
  | zero => simp
  | succ T ih =>
    rw [traceMass, ih, Fin.prod_univ_succ, before_zero]
    simp only [before_succ]
    rfl

/-! ### Basic lemmas for `coupledTrace` -/

@[simp] theorem coupledTrace_zero (J : JointPolicy V) (h k : List V) (x y : Fin 0 → V) :
    coupledTrace J h k 0 x y = 1 := rfl

@[simp] theorem coupledTrace_cons (J : JointPolicy V) (h k : List V) (n : ℕ) (a b : V)
    (x y : Fin n → V) : coupledTrace J h k (n+1) (Fin.cons a x) (Fin.cons b y) =
      J h k a b * coupledTrace J (h ++ [a]) (k ++ [b]) n x y := rfl

theorem coupledTrace_nonneg {J : JointPolicy V} (hJ : ∀ h k a b, 0 ≤ J h k a b)
    (h k : List V) (n : ℕ) (x y : Fin n → V) : 0 ≤ coupledTrace J h k n x y := by
  induction n generalizing h k with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (hJ _ _ _ _) (ih _ _ _ _)

/-- The joint path mass is the product of the joint conditional masses along the pair of
paths. -/
theorem coupledTrace_prod (J : JointPolicy V) (h k : List V) (n : ℕ) (x y : Fin n → V) :
    coupledTrace J h k n x y = ∏ i, J (before h x i) (before k y i) (x i) (y i) := by
  induction n generalizing h k with
  | zero => simp
  | succ n ih =>
    rw [coupledTrace, ih, Fin.prod_univ_succ, before_zero, before_zero]
    simp only [before_succ, Fin.tail]

end WhichStep.Basic.Sequence

end

section

/-! ## Rollouts

A rollout executes a sequence model on a noise tape: at each position the step
function `s : List V → U → V` reads the whole history so far and one fresh noise
coordinate, and the produced token is appended to the history.

* `rollout s h n u : Fin n → V` runs `n` steps from history `h` on the tape
  `u : Fin n → U`.
* `rolloutList s h zs : List V` is the same run on a list of noise values.
* `generate step n h : List V` is the noiseless (deterministic) case.

The step function is a parameter, so any sampler (Gumbel-max, inverse CDF, a
greedy decoder, a hard intervention reading an override from the tape) plugs in.
`rollout_law` says that if the step samples the kernel `p` from noise of law `μ`,
the rollout on an iid tape has path law `traceMass p`.
-/

open WhichStep.Basic.Sampling (IsCalibratedFamily MeasurableFibres)
namespace WhichStep.Basic.Sequence

open MeasureTheory

variable {V U : Type*}

/-- Run a history-dependent step function on a noise tape, one noise coordinate
per position. -/
def rollout (s : List V → U → V) (h : List V) : (n : ℕ) → (Fin n → U) → Fin n → V
  | 0, _ => Fin.elim0
  | n+1, u => let a := s h (u 0)
              Fin.cons a (rollout s (h ++ [a]) n (Fin.tail u))

theorem rollout_succ (s : List V → U → V) (h : List V) (n : ℕ) (u : Fin (n+1) → U) :
    rollout s h (n+1) u = Fin.cons (s h (u 0)) (rollout s (h ++ [s h (u 0)]) n (Fin.tail u)) :=
  rfl

@[simp] theorem rollout_cons (s : List V → U → V) (h : List V) (n : ℕ) (z : U) (u : Fin n → U) :
    rollout s h (n+1) (Fin.cons z u) = Fin.cons (s h z) (rollout s (h ++ [s h z]) n u) := rfl

/-- The run reproduces a path exactly when every step, fed the path's own
history, outputs the path's token. -/
theorem rollout_eq_iff (s : List V → U → V) (h : List V) (n : ℕ)
    (u : Fin n → U) (x : Fin n → V) :
    rollout s h n u = x ↔ ∀ i, s (before h x i) (u i) = x i := by
  induction n generalizing h with
  | zero => simp [Subsingleton.elim (rollout s h 0 u) x]
  | succ n ih =>
    rw [Fin.forall_fin_succ]
    have e : rollout s h (n+1) u = x ↔ s h (u 0) = x 0 ∧
        rollout s (h ++ [s h (u 0)]) n (Fin.tail u) = Fin.tail x := by
      conv_lhs => rhs; rw [← Fin.cons_self_tail x]
      exact Fin.cons_inj
    rw [e]
    simp only [before_succ, ih, before_zero, Fin.tail]
    grind

/-- Every coordinate of the run is the step at the run's own history. -/
theorem rollout_apply (s : List V → U → V) (h : List V) (n : ℕ) (u : Fin n → U) (i : Fin n) :
    rollout s h n u i = s (before h (rollout s h n u) i) (u i) :=
  ((rollout_eq_iff s h n u _).mp rfl i).symm

/-- Two step functions that agree along the run produce the same run. -/
theorem rollout_congr {s r : List V → U → V} (h : List V) (n : ℕ) (u : Fin n → U)
    (agree : ∀ i, r (before h (rollout s h n u) i) (u i) = s (before h (rollout s h n u) i) (u i)) :
    rollout r h n u = rollout s h n u := by
  rw [rollout_eq_iff]
  intro i
  rw [agree]
  exact (rollout_apply s h n u i).symm

private theorem rollout_cast (s : List V → U → V) (h : List V) {m n : ℕ} (e : m = n)
    (u : Fin n → U) : rollout s h m (u ∘ Fin.cast e) = rollout s h n u ∘ Fin.cast e := by
  subst e; rfl

/-- Running on a concatenated tape runs the first block, then continues from the
extended history on the second block. -/
theorem rollout_append (s : List V → U → V) (h : List V) {m k : ℕ}
    (u : Fin m → U) (v : Fin k → U) :
    rollout s h (m + k) (Fin.append u v) =
      Fin.append (rollout s h m u) (rollout s (h ++ List.ofFn (rollout s h m u)) k v) := by
  induction m generalizing h with
  | zero =>
    rw [Fin.append_left_nil u v rfl, rollout_cast, Fin.append_left_nil _ _ rfl]
    simp
  | succ m ih =>
    have he := Fin.append_cons (u 0) (Fin.tail u) v
    rw [Fin.cons_self_tail] at he
    rw [he, rollout_cast, rollout_cons, ih, rollout_succ, Fin.append_cons]
    simp only [List.ofFn_succ, Fin.cons_zero, List.append_assoc, List.singleton_append]
    rfl

/-- The first `m` tokens of a longer run are the run on the first `m` noise values. -/
theorem rollout_prefix (s : List V → U → V) (h : List V) {m k : ℕ}
    (u : Fin m → U) (v : Fin k → U) (i : Fin m) :
    rollout s h (m + k) (Fin.append u v) (Fin.castAdd k i) = rollout s h m u i := by
  rw [rollout_append, Fin.append_left]

/-! ### List versions -/

/-- The rollout on a list of noise values. -/
def rolloutList (s : List V → U → V) (h : List V) : List U → List V
  | [] => []
  | z :: zs => let a := s h z; a :: rolloutList s (h ++ [a]) zs

@[simp] theorem rolloutList_nil (s : List V → U → V) (h : List V) : rolloutList s h [] = [] := rfl

@[simp] theorem rolloutList_cons (s : List V → U → V) (h : List V) (z : U) (zs : List U) :
    rolloutList s h (z :: zs) = s h z :: rolloutList s (h ++ [s h z]) zs := rfl

@[simp] theorem length_rolloutList (s : List V → U → V) (h : List V) (zs : List U) :
    (rolloutList s h zs).length = zs.length := by
  induction zs generalizing h with
  | nil => rfl
  | cons z zs ih => simp [ih]

theorem rolloutList_append (s : List V → U → V) (h : List V) (zs ws : List U) :
    rolloutList s h (zs ++ ws) =
      rolloutList s h zs ++ rolloutList s (h ++ rolloutList s h zs) ws := by
  induction zs generalizing h with
  | nil => simp
  | cons z zs ih => simp [ih, List.append_assoc]

/-- The list rollout is the `Fin`-indexed rollout read as a list. -/
theorem rolloutList_ofFn (s : List V → U → V) (h : List V) (n : ℕ) (u : Fin n → U) :
    rolloutList s h (List.ofFn u) = List.ofFn (rollout s h n u) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, rolloutList_cons, rollout_succ, List.ofFn_succ]
    simp only [Fin.cons_zero]
    exact congrArg _ (ih _ _)

/-! ### Deterministic rollouts -/

/-- Greedy or otherwise deterministic generation of `n` tokens from history `h`. -/
def generate (step : List V → V) : ℕ → List V → List V
  | 0, _ => []
  | k+1, h => let a := step h; a :: generate step k (h ++ [a])

/-! ### The law of a rollout -/

/-- If the step samples the kernel `p` from noise of law `μ` (the noise cell of
token `a` at history `g` has mass `p g a`), then on an iid tape the run hits a
path with exactly the path's `traceMass`. -/
theorem rollout_law [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (s : List V → U → V) (p : TokenKernel V) (ps : IsCalibratedFamily μ s p)
    (h : List V) (n : ℕ) (x : Fin n → V) :
    (tapeLaw μ n).real {u | rollout s h n u = x} = traceMass p h n x := by
  have box : {u | rollout s h n u = x} =
      Set.univ.pi (fun i => {z | s (before h x i) z = x i}) := by
    ext u
    simp [rollout_eq_iff]
  rw [box, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod, traceMass_prod]
  exact Finset.prod_congr rfl fun i _ => ps _ _

/-- A rollout has measurable fibres when every step does. -/
theorem measurableFibres_rollout [MeasurableSpace U] (s : List V → U → V)
    (fibres : ∀ g, MeasurableFibres (s g)) (h : List V) (n : ℕ) :
    MeasurableFibres (rollout s h n) := by
  intro y
  have eq : {w | rollout s h n w = y} =
      Set.univ.pi (fun i => {v | s (before h y i) v = y i}) := by
    ext w
    simp [rollout_eq_iff]
  rw [eq]
  exact MeasurableSet.univ_pi (fun i => fibres _ _)

end WhichStep.Basic.Sequence

end

section

/-! ## The history before a position of a rollout

A step that reads its noise through a map gives the same rollout as the plain step on the mapped
tape (`rollout_map_noise`).
-/

namespace WhichStep.Basic.Sequence

open MeasureTheory

variable {V U : Type*}

/-! ### Length of the history before a position -/

/-- The history before position `i` of a continuation of `h` has length
`h.length + i`. -/
theorem length_before (h : List V) {n : ℕ} (x : Fin n → V) (i : Fin n) :
    (before h x i).length = h.length + i.val := by
  simp [before, List.length_take]

/-! ### Reading part of the noise -/

/-- A step that reads its noise through a map `φ` is the step run on the mapped
tape. -/
theorem rollout_map_noise {U' : Type*} (s : List V → U → V) (φ : U' → U) (h : List V) (n : ℕ)
    (tape : Fin n → U') :
    rollout (fun g z => s g (φ z)) h n tape = rollout s h n (fun i => φ (tape i)) := by
  induction n generalizing h with
  | zero => funext i; exact i.elim0
  | succ n ih => rw [rollout_succ, rollout_succ, ih]; rfl

end WhichStep.Basic.Sequence

end

section

/-! ## Earlier tokens determine the history before a position -/

namespace WhichStep.Basic.Sequence

open MeasureTheory

variable {V U : Type*}

/-- The history before position `j` reads only the earlier tokens. -/
theorem before_congr (h : List V) {n : ℕ} (x y : Fin n → V) (j : Fin n)
    (same : ∀ k : Fin n, k < j → x k = y k) : before h x j = before h y j := by
  unfold before
  congr 1
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    have hm : m < j.val := by simp at h1; omega
    exact same ⟨m, by omega⟩ (Fin.mk_lt_of_lt_val hm)

end WhichStep.Basic.Sequence

end
