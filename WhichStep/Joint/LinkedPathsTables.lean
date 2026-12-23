module

public import WhichStep.Joint.LinkedPathsCouplings

/-! # Laws of the answers in a subtree

A table lists the answer at the root and the answers in the subtree below each
token. The chain condition requires independent answers with the prescribed laws
along each path.

* `Chained.child` restricts the chain condition to a child subtree after fixing
  the answer at the root.
* `Chained.join` combines the subtrees under a joint law that can depend on the
  root answer, provided each subtree obeys the chain condition.
-/

@[expose] public section

namespace WhichStep.Joint.Linked

open Basic.Sequence Basic.Probability

variable {V : Type} {n : ℕ}

/-- The answers at all histories of a subtree with `n` steps left: the answer at its root, and for
every token the answers in the subtree below this token. -/
def Table (V : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => V × (V → Table V n)

instance instDecidableEqTable [Fintype V] [DecidableEq V] : (n : ℕ) → DecidableEq (Table V n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    let _ := instDecidableEqTable n
    inferInstanceAs (DecidableEq (V × (V → Table V n)))

instance instFintypeTable [Fintype V] [DecidableEq V] : (n : ℕ) → Fintype (Table V n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    let _ := instFintypeTable n
    inferInstanceAs (Fintype (V × (V → Table V n)))

instance instUniqueTable : Unique (Table V 0) := inferInstanceAs (Unique Unit)

/-- The table with the answer `b` at its root and the subtree `c a` below every token `a`. -/
def node (b : V) (c : V → Table V n) : Table V (n + 1) := (b, c)

/-- The answers that a table gives along a path. -/
def along : {n : ℕ} → Table V n → (Fin n → V) → Fin n → V
  | 0, _, _ => Fin.elim0
  | _ + 1, t, x => Fin.cons t.1 (along (t.2 (x 0)) (Fin.tail x))

/-- Along a path the first answer is the one at the root. -/
theorem along_node (b : V) (c : V → Table V n) (x : Fin (n + 1) → V) :
    along (node b c) x = Fin.cons b (along (c (x 0)) (Fin.tail x)) := rfl

variable [Fintype V] [DecidableEq V] {K : TokenKernel V} {h : List V} {κ : ℝ}

/-- A sum over tables splits into the answer at the root and the subtrees. -/
theorem sum_node (F : Table V (n + 1) → ℝ) :
    ∑ t, F t = ∑ b, ∑ c : V → Table V n, F (node b c) :=
  Fintype.sum_prod_type (f := F)

/-- The mass of an event splits by the answer at the root. -/
theorem eventMass_node (M : Table V (n + 1) → ℝ) (S : Set (Table V (n + 1))) :
    eventMass M S = ∑ b, eventMass (fun c => M (node b c)) {c | node b c ∈ S} := by
  classical
  simp only [eventMass_def, sum_node, Set.mem_ofPred_eq]

/-- A law of total mass `κ` on the tables of a subtree obeys the chain condition: along every path
`x` the answers are independent and have the laws of the kernel. -/
structure Chained (K : TokenKernel V) (h : List V) (κ : ℝ) (M : Table V n → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ M t
  law : ∀ x y : Fin n → V, eventMass M {t | along t x = y} = κ * ∏ r, K (before h x r) (y r)

/-- The total mass follows from the chain condition along any path. -/
theorem Chained.total [Inhabited V] (hK : IsRowStochastic K) {M : Table V n → ℝ}
    (hM : Chained K h κ M) : ∑ t, M t = κ := by
  let x : Fin n → V := fun _ => default
  have fibre (y : Fin n → V) :
      pushMass (fun t => along t x) M y = κ * ∏ r, K (before h x r) (y r) := by
    rw [← eventMass_fiber]
    exact hM.law x y
  rw [← pushMass_sum (fun t => along t x) M]
  simp only [fibre, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun r => K (before h x r)]
  simp [hK.sum_eq_one]

/-- Fix the answer `b` at the root. The answers in the subtree below the token `a` obey the chain
condition with the mass that remains. -/
theorem Chained.child {M : Table V (n + 1) → ℝ} (hM : Chained K h κ M) (a b : V) :
    Chained K (h ++ [a]) (κ * K h b)
      (pushMass (fun c : V → Table V n => c a) fun c => M (node b c)) where
  nonneg := pushMass_nonneg _ fun c => hM.nonneg _
  law x y := by
    have key := hM.law (Fin.cons a x) (Fin.cons b y)
    rw [Fin.prod_univ_succ, eventMass_node, Finset.sum_eq_single b] at key
    · simp only [before_zero, before_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at key
      rw [eventMass_pushMass, mul_assoc, ← key]
      congr 1
      ext c
      simp [along_node]
    · intro b' _ ne
      rw [← eventMass_empty (fun c : V → Table V n => M (node b' c))]
      congr 1
      ext c
      simp [along_node, ne]
    · simp

/-- For every answer `b` at the root take a joint law `J b` of the subtrees, in which the subtree
below every token obeys the chain condition. Draw `b` from the kernel and the subtrees from `J b`.
Then the whole tree obeys the chain condition. -/
theorem Chained.join (hK : IsRowStochastic K) {J : V → (V → Table V n) → ℝ}
    (nonneg : ∀ b c, 0 ≤ J b c)
    (hJ : ∀ b a, Chained K (h ++ [a]) 1 (pushMass (fun c : V → Table V n => c a) (J b))) :
    Chained K h 1 (fun t : Table V (n + 1) => K h t.1 * J t.1 t.2) where
  nonneg t := mul_nonneg (hK.nonneg _ _) (nonneg _ _)
  law x y := by
    have part := (hJ (y 0) (x 0)).law (Fin.tail x) (Fin.tail y)
    rw [eventMass_pushMass, one_mul] at part
    have split (b : V) (t : V → Table V n) :
        along (node b t) x = y ↔ b = y 0 ∧ along (t (x 0)) (Fin.tail x) = Fin.tail y := by
      rw [along_node, ← Fin.cons_self_tail y, Fin.cons_inj]
      simp
    rw [Fin.prod_univ_succ, eventMass_node, Finset.sum_eq_single (y 0), one_mul, before_zero]
    · simp only [before_succ]
      change _ = K h (y 0) * ∏ r, K (before (h ++ [x 0]) (Fin.tail x) r) (Fin.tail y r)
      rw [← part, ← eventMass_mul]
      congr 1
      ext c
      simp [split]
    · intro b' _ ne
      rw [← eventMass_empty (fun c : V → Table V n => K h b' * J b' c)]
      congr 1
      ext c
      simp [split, ne]
    · simp

/-- Two laws with the chain condition can be mixed. -/
theorem Chained.mix {M N : Table V n → ℝ} (hM : Chained K h 1 M) (hN : Chained K h 1 N) {l : ℝ}
    (l0 : 0 ≤ l) (l1 : l ≤ 1) : Chained K h 1 (fun t => l * M t + (1 - l) * N t) where
  nonneg t := add_nonneg (mul_nonneg l0 (hM.nonneg t)) (mul_nonneg (by linarith) (hN.nonneg t))
  law x y := by
    rw [eventMass_mix, hM.law, hN.law]
    ring

end WhichStep.Joint.Linked
