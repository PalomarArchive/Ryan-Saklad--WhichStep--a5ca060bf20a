module

public import WhichStep.Joint.GuardPath
public import WhichStep.Joint.Parts
public import WhichStep.Joint.PassCostStatement
public import WhichStep.Joint.ViewGame

/-! # The counts of the backward pass

For a fixed transition and a fixed budget `j` of the next state only three looks are possible.
These are the hold with budget `j`, the paid edit with budget `j + 1` and the natural answer with
budget `j`.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Structural

namespace Cost

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V}

theorem mem_paid {C : Finset (Fin T)} {i : Fin T} {k : ℕ} {p : V × ℕ} :
    p ∈ paid C i k ↔ i ∈ C ∧ 0 < k ∧ p.2 = k - 1 := by
  unfold paid
  split
  · rename_i ok
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, Prod.ext_iff]
    exact ⟨fun ⟨b, _, e⟩ => ⟨ok.1, ok.2, e.symm⟩, fun h => ⟨p.1, rfl, h.2.2.symm⟩⟩
  · rename_i no
    simp only [List.not_mem_nil, false_iff]
    exact fun h => no ⟨h.1, h.2.1⟩

theorem mem_natural {allowed : V → Prop} {k : ℕ} {p : V × ℕ} :
    p ∈ natural allowed k ↔ allowed p.1 ∧ p.2 = k := by
  unfold natural
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.ext_iff]
  exact ⟨fun ⟨b, ok, e, l⟩ => ⟨e ▸ ok, l.symm⟩, fun h => ⟨p.1, h.1, rfl, h.2.symm⟩⟩

theorem nodup_paid (C : Finset (Fin T)) (i : Fin T) (k : ℕ) : (paid (V := V) C i k).Nodup := by
  unfold paid
  split
  · exact (Finset.nodup_toList _).map fun _ _ e => congrArg Prod.fst e
  · exact List.nodup_nil

theorem nodup_natural (allowed : V → Prop) (k : ℕ) : (natural allowed k).Nodup :=
  (Finset.nodup_toList _).map fun _ _ e => congrArg Prod.fst e

/-- One mark holds exactly if the hold wins, or a paid edit wins, or the natural answers do. -/
theorem mark_iff (every : Bool) (allowed : V → Prop) (s : Fin T → V) (C : Finset (Fin T))
    (i : Fin T) (k : ℕ) (A : V × ℕ → Bool) : mark every allowed s C i k A = true ↔
      A (s i, k) = true ∨ (i ∈ C ∧ 0 < k ∧ ∃ b, A (b, k - 1) = true) ∨
        if every then ∀ b, allowed b → A (b, k) = true else ∃ b, allowed b ∧ A (b, k) = true := by
  have edit : (paid C i k).any A = true ↔ i ∈ C ∧ 0 < k ∧ ∃ b, A (b, k - 1) = true := by
    simp only [List.any_eq_true, mem_paid]
    constructor
    · rintro ⟨⟨b, j⟩, ⟨mem, pos, rfl⟩, win⟩
      exact ⟨mem, pos, b, win⟩
    · rintro ⟨mem, pos, b, win⟩
      exact ⟨(b, k - 1), ⟨mem, pos, rfl⟩, win⟩
  unfold mark
  rw [Bool.or_eq_true, Bool.or_eq_true, edit, or_assoc]
  refine or_congr_right (or_congr_right ?_)
  cases every with
  | true =>
    simp only [↓reduceIte, List.all_eq_true, mem_natural]
    constructor
    · exact fun all b ok => all (b, k) ⟨ok, rfl⟩
    · rintro all ⟨b, j⟩ ⟨ok, rfl⟩
      exact all b ok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, mem_natural]
    constructor
    · rintro ⟨⟨b, j⟩, ⟨ok, rfl⟩, win⟩
      exact ⟨b, ok, win⟩
    · rintro ⟨b, ok, win⟩
      exact ⟨(b, k), ⟨ok, rfl⟩, win⟩

/-! ## Counting looks -/

open Classical in
/-- The looks along one transition with one budget of the next state. -/
theorem count_looks (allowed : V → Prop) (s : Fin T → V) (C : Finset (Fin T)) (i : Fin T) (k : ℕ)
    (b : V) (j : ℕ) : (looks allowed s C i k).count (b, j) ≤
      (if k = j then 1 else 0) + (if k = j + 1 then 1 else 0) + if k = j then 1 else 0 := by
  have hold : (if (s i, k) == (b, j) then 1 else 0) ≤ if k = j then 1 else 0 := by
    split
    · rename_i eq
      rw [ite_eq_left (congrArg Prod.snd (eq_of_beq eq))]
    · exact Nat.zero_le _
  have edit : (paid C i k).count (b, j) ≤ if k = j + 1 then 1 else 0 := by
    split
    · exact List.nodup_iff_count_le_one.mp (nodup_paid C i k) _
    · rename_i ne
      refine (List.count_eq_zero_of_not_mem fun mem => ne ?_).le
      obtain ⟨_, pos, eq⟩ := mem_paid.mp mem
      have eq' : j = k - 1 := eq
      omega
  have run : (natural allowed k).count (b, j) ≤ if k = j then 1 else 0 := by
    split
    · exact List.nodup_iff_count_le_one.mp (nodup_natural allowed k) _
    · rename_i ne
      exact (List.count_eq_zero_of_not_mem fun mem => ne (mem_natural.mp mem).2.symm).le
  rw [looks, List.count_cons, List.count_append]
  omega

theorem visits_le (q : View K) (s : Fin T → V) (C : Finset (Fin T)) (m : ℕ) (i : Fin T)
    (h : List V) (b : V) (j : ℕ) : visits q s C m i h b j ≤ 3 := by
  classical
  have one (a : ℕ) : ∑ k ∈ Finset.range (m + 1), (if k = a then 1 else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split <;> decide
  calc visits q s C m i h b j
      ≤ ∑ k ∈ Finset.range (m + 1), ((if k = j then 1 else 0) + (if k = j + 1 then 1 else 0) +
          if k = j then 1 else 0) := by
        unfold visits
        exact Finset.sum_le_sum fun k _ => by convert count_looks (q.permitted s h) s C i k b j
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add (add_le_add (one j) (one (j + 1))) (one j)

/-- One mark makes at most `2 |V| + 1` looks. -/
theorem length_looks (allowed : V → Prop) (s : Fin T → V) (C : Finset (Fin T)) (i : Fin T) (k : ℕ) :
    (looks allowed s C i k).length ≤ 2 * Fintype.card V + 1 := by
  have edit : (paid (V := V) C i k).length ≤ Fintype.card V := by
    unfold paid
    split
    · rw [List.length_map, Finset.length_toList, Finset.card_univ]
    · exact Nat.zero_le _
  have run : (natural allowed k).length ≤ Fintype.card V := by
    unfold natural
    rw [List.length_map, Finset.length_toList]
    exact Finset.card_le_univ _
  rw [looks, List.length_cons, List.length_append]
  omega

/-- The next state of a visible state is visible. -/
theorem states_next (q : View K) (n : ℕ) {h : List V} (mem : h ∈ states q n) (b : V) :
    q.rep (h ++ [b]) ∈ states q (n + 1) := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp mem
  have len : (q.rep (List.ofFn x) ++ [b]).length = n + 1 := by
    rw [List.length_append, q.len, List.length_ofFn, List.length_singleton]
  have all (l : List V) (k : ℕ) (e : l.length = k) : ∃ y : Fin k → V, List.ofFn y = l := by
    subst e
    exact ⟨l.get, List.ofFn_get l⟩
  obtain ⟨y, eq⟩ := all _ _ len
  exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, congrArg q.rep eq⟩

/-- There are at most as many visible states as histories. -/
theorem states_card_le (q : View K) (n : ℕ) : (states q n).card ≤ Fintype.card V ^ n := by
  classical
  unfold states
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- With full histories every history is a visible state. -/
theorem states_card_eq (q : View K) (all : ∀ h, q.rep h = h) (n : ℕ) :
    (states q n).card = Fintype.card V ^ n := by
  classical
  unfold states
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  intro x y eq
  simp only [all] at eq
  exact List.ofFn_injective eq

omit [Fintype V] in
/-- A met set contains only steps before the history ends. -/
theorem Met.early {s : Fin T → V} {h : List V} {J : Finset (Fin T)} (met : Met K s h J) :
    ∀ i ∈ J, i.val < h.length := by
  classical
  induction met with
  | start => exact fun i mem => absurd mem (Finset.notMem_empty i)
  | @next h J i len a b ok met ih =>
    intro j mem
    rw [List.length_append, List.length_singleton]
    unfold charge at mem
    split at mem
    · exact Nat.lt_succ_of_lt (ih j mem)
    · rcases Finset.mem_insert.mp mem with rfl | old
      · exact Nat.lt_succ_of_le len.symm.le
      · exact Nat.lt_succ_of_lt (ih j old)

omit [Fintype V] in
theorem edited_sets_card (s : Fin T → V) (h : List V) :
    {J | Met K s h J}.ncard ≤ 2 ^ h.length := by
  classical
  let early : Finset (Fin T) := Finset.univ.filter fun i => i.val < h.length
  have few : early.card ≤ h.length := by
    have inj : Set.InjOn (fun i : Fin T => i.val) early := fun i _ j _ eq => Fin.ext eq
    rw [← Finset.card_image_of_injOn inj, ← Finset.card_range h.length]
    refine Finset.card_le_card fun n mem => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have sub : {J | Met K s h J} ⊆ (early.powerset : Set (Finset (Fin T))) := fun J met =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun i mem =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, met.early i mem⟩)
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_powerset]
  exact Nat.pow_le_pow_right Nat.two_pos few

omit [Fintype V] in
/-- Values that obey the rules at the met sets are the values of the pass there. -/
theorem met_values {Q : List V → (V → Prop) → Prop} {s : Fin T → V} {g : List V → Bool}
    {v : Version} {F : Family T} {R : List V → Finset (Fin T) → Prop}
    (agree : ∀ h (P P' : V → Prop), (∀ b, Allowed K s h b → (P b ↔ P' b)) → (Q h P ↔ Q h P'))
    (leaf : ∀ h J, h.length = T → Met K s h J → (R h J ↔ (g h = true → Covers v F J)))
    (node : ∀ (h : List V) (J : Finset (Fin T)) (lt : h.length < T), Met K s h J →
      (R h J ↔ Q h fun b => ∀ a, R (h ++ [a]) (charge s ⟨h.length, lt⟩ J a b)))
    (n : ℕ) : ∀ (h : List V) (J : Finset (Fin T)), h.length + n = T → Met K s h J →
      (R h J ↔ guardTree Q s g v F n h J) := by
  induction n with
  | zero =>
    intro h J len met
    rw [guardTree]
    exact leaf h J len met
  | succ n ih =>
    intro h J len met
    have lt : h.length < T := by omega
    have same (b : V) (ok : Allowed K s h b) :
        (∀ a, R (h ++ [a]) (charge s ⟨h.length, lt⟩ J a b)) ↔
          ∀ a, guardTree Q s g v F n (h ++ [a]) (charge s ⟨h.length, lt⟩ J a b) :=
      forall_congr' fun a => ih _ _ (by simp; omega) (.next ⟨h.length, lt⟩ rfl a b ok met)
    rw [node h J lt met, agree h _ _ same]
    exact (guard_step (i := ⟨h.length, lt⟩) Q rfl).symm

end Cost

open Cost

theorem looks_suffice : LooksSuffice := by
  intro V _ T allowed s C i k
  refine ⟨fun p mem => ?_, fun every A A' same => ?_⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact le_rfl
    · rcases List.mem_append.mp mem with mem | mem
      · exact (mem_paid.mp mem).2.2.le.trans (Nat.sub_le k 1)
      · exact (mem_natural.mp mem).2.le
  have hold : A (s i, k) = A' (s i, k) := same _ List.mem_cons_self
  have edit (mem : i ∈ C) (pos : 0 < k) (b : V) : A (b, k - 1) = A' (b, k - 1) :=
    same _ (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_paid.mpr ⟨mem, pos, rfl⟩)))
  have run {b : V} (ok : allowed b) : A (b, k) = A' (b, k) :=
    same _ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_natural.mpr ⟨ok, rfl⟩)))
  rw [Bool.eq_iff_iff, mark_iff, mark_iff, hold]
  refine or_congr_right (or_congr (and_congr_right fun mem => and_congr_right fun pos =>
    exists_congr fun b => by rw [edit mem pos b]) ?_)
  cases every with
  | true => exact forall_congr' fun b => imp_congr_right fun ok => by rw [run ok]
  | false => exact exists_congr fun b => and_congr_right fun ok => by rw [run ok]

theorem array_correct : ArrayCorrect := by
  intro V _ T K q s g good C n
  induction n with
  | zero =>
    intro h k len
    have same : g (q.rep h) = g h := good.1 h len
    exact ⟨iff_of_eq (congrArg (· = true) same), iff_of_eq (congrArg (· = true) same)⟩
  | succ n ih =>
    intro h k len
    have lt : h.length < T := by omega
    have lt' : (q.rep h).length < T := by rwa [q.len]
    have here : (⟨(q.rep h).length, lt'⟩ : Fin T) = ⟨h.length, lt⟩ := Fin.ext (q.len h)
    have next (b : V) (j : ℕ) := ih (h ++ [b]) j (by simp; omega)
    have state (b : V) : q.rep (q.rep h ++ [b]) = q.rep (h ++ [b]) := good.2 h b lt
    have ok (b : V) : q.permitted s (q.rep h) b ↔ q.permitted s h b := View.compatible (q.fixed h)
    constructor
    · rw [array, dite_eq_left lt', mark_iff, here]
      simp only [↓reduceIte, state, (next _ _).1, ok]
      constructor
      · exact fun win => ⟨⟨h.length, lt⟩, rfl, win⟩
      · rintro ⟨i, hi, win⟩
        obtain rfl : (⟨h.length, lt⟩ : Fin T) = i := Fin.ext hi
        exact win
    · rw [array, dite_eq_left lt', mark_iff, here]
      simp only [Bool.false_eq_true, ↓reduceIte, state, (next _ _).2, ok]
      constructor
      · exact fun win => ⟨⟨h.length, lt⟩, rfl, win⟩
      · rintro ⟨i, hi, win⟩
        obtain rfl : (⟨h.length, lt⟩ : Fin T) = i := Fin.ext hi
        exact win

theorem pass_cost : PassCost := by
  intro V _ T K q s C m
  refine ⟨fun n _ mem b => states_next q n mem b, fun i h b j => visits_le q s C m i h b j, ?_,
    states_card_le q, states_card_eq q⟩
  have each (i : Fin T) : ∑ h ∈ states q i, ∑ k ∈ Finset.range (m + 1),
      (looks (q.permitted s h) s C i k).length ≤
        3 * (m + 1) * Fintype.card V * (states q i).card := by
    have tokens : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s i⟩
    calc _ ≤ ∑ _h ∈ states q i, ∑ _k ∈ Finset.range (m + 1), 3 * Fintype.card V :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ =>
            (length_looks (q.permitted s h) s C i k).trans (by omega)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  unfold work
  calc _ ≤ ∑ i : Fin T, 3 * (m + 1) * Fintype.card V * (states q i).card :=
        Finset.sum_le_sum fun i _ => each i
    _ = _ := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun n => (states q n).card]

theorem tree_size : TreeSize := by
  classical
  intro V _ n T
  refine ⟨?_, ?_, fun two => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  · rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  · induction T with
    | zero => exact le_rfl
    | succ T ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have grow : 2 ^ T ≤ Fintype.card V ^ T := Nat.pow_le_pow_left two T
      omega

theorem edited_sets : EditedSets := by
  intro V T K s
  refine ⟨edited_sets_card s, fun every g v F R leaf node => ?_⟩
  cases every with
  | true =>
    simp only [↓reduceIte] at node ⊢
    exact met_values (Q := fun h P => ∀ b, Allowed K s h b → P b)
      (fun h P P' same => forall_congr' fun b => imp_congr_right (same b))
      leaf node T [] ∅ (Nat.zero_add T) .start
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at node ⊢
    exact met_values (Q := fun h P => ∃ b, Allowed K s h b ∧ P b)
      (fun h P P' same => exists_congr fun b => and_congr_right (same b))
      leaf node T [] ∅ (Nat.zero_add T) .start

theorem one_pass : OnePass := fun Q s g t =>
  exists_congr fun _ => and_congr_right fun _ => backward_zero Q s g {t} ∅ _ _

end WhichStep.Joint
