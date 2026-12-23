module

public import WhichStep.Joint.ForwardPassStatement
public import WhichStep.Joint.Structure
public import WhichStep.Joint.ViewGame
public import WhichStep.Joint.ViewSupport

/-! # The forward pass keeps enough

Larger budgets reach more. So discarding the smaller budgets of a history loses nothing. The
layers without discarding follow the winning plays one step at a time.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

namespace Forward

variable {V : Type} {T : ℕ} {s : Fin T → V} {C : Finset (Fin T)} {k : ℕ} {u : List V → V}
  {g : List V → Bool}

/-- The layers before anything is discarded. -/
def reached (s : Fin T → V) (C : Finset (Fin T)) (k : ℕ) (u : List V → V) :
    ℕ → Set (List V × ℕ)
  | 0 => {([], k)}
  | n + 1 => if lt : n < T then expand s C ⟨n, lt⟩ u (reached s C k u n) else ∅

theorem reached_succ {n : ℕ} (lt : n < T) :
    reached s C k u (n + 1) = expand s C ⟨n, lt⟩ u (reached s C k u n) :=
  dite_eq_left lt

theorem layer_succ {a : ℕ → List V → V} {n : ℕ} (lt : n < T) :
    layer s C k a (n + 1) = largest (expand s C ⟨n, lt⟩ (a n) (layer s C k a n)) :=
  dite_eq_left lt

/-- Histories in a layer have its length, and no budget exceeds the initial one. -/
theorem reached_bound {n : ℕ} {p : List V × ℕ} (mem : p ∈ reached s C k u n) :
    p.1.length = n ∧ p.2 ≤ k := by
  induction n generalizing p with
  | zero =>
    obtain rfl : p = ([], k) := mem
    exact ⟨rfl, le_rfl⟩
  | succ n ih =>
    by_cases lt : n < T
    · rw [reached_succ lt] at mem
      obtain ⟨h, j, b, inside, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := mem
      · obtain ⟨len, le⟩ := ih inside
        exact ⟨by simpa using len, le⟩
      · obtain ⟨len, le⟩ := ih inside
        exact ⟨by simpa using len, (Nat.sub_le _ _).trans le⟩
    · rw [reached, dite_eq_right lt] at mem
      exact mem.elim

/-- If the budgets are bounded, every reached history keeps a budget at least as large. -/
theorem exists_largest {R : Set (List V × ℕ)} (bound : ∀ p ∈ R, p.2 ≤ k) {h : List V} {j : ℕ}
    (mem : (h, j) ∈ R) : ∃ i, j ≤ i ∧ (h, i) ∈ largest R := by
  classical
  let P := fun i => (h, i) ∈ R
  have top : P (Nat.findGreatest P k) := Nat.findGreatest_spec (bound _ mem) mem
  exact ⟨_, Nat.le_findGreatest (bound _ mem) mem, top,
    fun i hi => Nat.le_findGreatest (bound _ hi) hi⟩

/-- Discarding before a step changes nothing after it. -/
theorem largest_expand {R : Set (List V × ℕ)} (bound : ∀ p ∈ R, p.2 ≤ k) (i : Fin T)
    (a : List V → V) : largest (expand s C i a (largest R)) = largest (expand s C i a R) := by
  have sub {p : List V × ℕ} : p ∈ expand s C i a (largest R) → p ∈ expand s C i a R :=
    fun ⟨h, j, b, mem, how⟩ => ⟨h, j, b, mem.1, how⟩
  have more {d : List V} {j : ℕ} (mem : (d, j) ∈ expand s C i a R) :
      ∃ m, j ≤ m ∧ (d, m) ∈ expand s C i a (largest R) := by
    obtain ⟨h, j', b, inside, ⟨eq, how⟩ | ⟨eq, paid, pos⟩⟩ := mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨m, le, top⟩ := exists_largest bound inside
      exact ⟨m, le, h, m, b, top, .inl ⟨rfl, how⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨m, le, top⟩ := exists_largest bound inside
      exact ⟨m - 1, Nat.sub_le_sub_right le 1, h, m, b, top,
        .inr ⟨rfl, paid, pos.trans_le le⟩⟩
  ext ⟨d, j⟩
  constructor
  · rintro ⟨mem, top⟩
    refine ⟨sub mem, fun m hm => ?_⟩
    obtain ⟨m', le, hm'⟩ := more hm
    exact le.trans (top m' hm')
  · rintro ⟨mem, top⟩
    obtain ⟨m, le, hm⟩ := more mem
    obtain rfl : m = j := le_antisymm (top m (sub hm)) le
    exact ⟨hm, fun i hi => top i (sub hi)⟩

/-- A layer is what remains of the full one after a single discarding at the end. -/
theorem layer_eq {n : ℕ} (le : n ≤ T) :
    layer s C k (fun _ => u) n = largest (reached s C k u n) := by
  induction n with
  | zero =>
    ext p
    constructor
    · intro mem
      obtain rfl : p = ([], k) := mem
      exact ⟨rfl, fun j hj => (Prod.mk.inj (show ([], j) = (([] : List V), k) from hj)).2.le⟩
    · exact And.left
  | succ n ih =>
    rw [layer_succ le, ih (Nat.le_of_succ_le le), reached_succ le]
    exact largest_expand (fun p mem => (reached_bound mem).2) _ _

/-- A winning play passes through every layer. -/
theorem play_reached (g : List V → Bool) {n : ℕ} (le : n ≤ T) :
    Play u s g C T [] k ↔ ∃ p ∈ reached s C k u n, Play u s g C (T - n) p.1 p.2 := by
  induction n with
  | zero =>
    constructor
    · exact fun win => ⟨_, rfl, win⟩
    · rintro ⟨p, mem, win⟩
      obtain rfl : p = ([], k) := mem
      exact win
  | succ n ih =>
    rw [ih (Nat.le_of_succ_le le), reached_succ le]
    have left : T - n = T - (n + 1) + 1 := by omega
    constructor
    · rintro ⟨⟨h, j⟩, mem, win⟩
      have len : h.length = n := (reached_bound mem).1
      rw [left] at win
      obtain ⟨i, hi, win⟩ := win
      obtain rfl : (⟨n, le⟩ : Fin T) = i := Fin.ext (len.symm.trans hi)
      rcases win with keep | ⟨paid, pos, b, edit⟩ | natural
      · exact ⟨(h ++ [s _], j), ⟨h, j, _, mem, .inl ⟨rfl, .inl rfl⟩⟩, keep⟩
      · exact ⟨(h ++ [b], j - 1), ⟨h, j, b, mem, .inr ⟨rfl, paid, pos⟩⟩, edit⟩
      · exact ⟨(h ++ [u h], j), ⟨h, j, _, mem, .inl ⟨rfl, .inr rfl⟩⟩, natural⟩
    · rintro ⟨_, ⟨h, j, b, mem, how⟩, win⟩
      have len : h.length = n := (reached_bound mem).1
      refine ⟨(h, j), mem, ?_⟩
      rw [left]
      refine ⟨⟨n, le⟩, len, ?_⟩
      rcases how with ⟨rfl, rfl | rfl⟩ | ⟨rfl, paid, pos⟩
      · exact .inl win
      · exact .inr (.inr win)
      · exact .inr (.inl ⟨paid, pos, b, win⟩)

/-- At any table the pass accepts exactly if the auditor has a winning play. -/
theorem accepts_iff_play : Accepts s g C k (fun _ => u) ↔ Play u s g C T [] k := by
  rw [play_reached g le_rfl, Nat.sub_self]
  unfold Accepts
  rw [layer_eq le_rfl]
  constructor
  · exact fun ⟨p, mem, win⟩ => ⟨p, mem.1, win⟩
  · rintro ⟨⟨h, j⟩, mem, win⟩
    obtain ⟨i, _, top⟩ := exists_largest (fun p hp => (reached_bound hp).2) mem
    exact ⟨(h, i), top, win⟩

theorem forward_table : ForwardTable := fun valid _ fail C k =>
  accepts_iff_play.trans (play_iff_within valid fail C k)

/-- A layer reads the vector at a depth only at the histories of this length. -/
theorem layer_congr {a : ℕ → List V → V} (same : ∀ n < T, ∀ h : List V, h.length = n → a n h = u h)
    {n : ℕ} (le : n ≤ T) : layer s C k a n = layer s C k (fun _ => u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer_succ le, layer_succ le, ih (Nat.le_of_succ_le le)]
    congr 1
    ext p
    refine exists_congr fun h => exists_congr fun j => exists_congr fun b =>
      and_congr_right fun mem => ?_
    rw [layer_eq (Nat.le_of_succ_le le)] at mem
    rw [same n le h (reached_bound mem.1).1]

variable [Inhabited V] {K : TokenKernel V} {q : View K}

/-- Answer vectors and tied legal tables are the same thing. -/
theorem exists_table {a : ℕ → List V → V} (choice : Vectors q s a) :
    ∃ u, Legal K s u ∧ q.respects u ∧ ∀ n < T, ∀ h : List V, h.length = n → a n h = u h := by
  let u : List V → V := fun h => if h.length < T then a h.length h else default
  have at_short {h : List V} (lt : h.length < T) : u h = a h.length h := ite_eq_left lt
  refine ⟨u, ⟨fun h lt => ?_, fun h le => ite_eq_right (not_lt.mpr le)⟩, fun h => ?_,
    fun n lt h len => ?_⟩
  · rw [at_short lt]
    have ok := (choice _ lt h rfl).1
    exact ⟨ok.1, fun i eq => ok.2 i (congrArg q.rep eq)⟩
  · by_cases lt : h.length < T
    · rw [at_short lt, at_short (by rwa [q.len]), q.len]
      exact (choice _ lt h rfl).2
    · have out : ¬ (q.rep h).length < T := by rwa [q.len]
      exact (ite_eq_right out).trans (ite_eq_right lt).symm
  · subst len
    exact (at_short lt).symm

/-- A legal table that respects the view gives the same permitted vector at each depth. -/
theorem vectors_of_table (valid : Legal K s u) (tied : q.respects u) :
    Vectors q s fun _ => u :=
  fun _ lt h len => ⟨View.valid_row valid tied (len.trans_lt lt), tied h⟩

theorem forward_pass : ForwardPass := by
  intro V _ _ T K hK s _ g fail q C k
  obtain ⟨sure, possible⟩ := view_support hK q s (Within g C k)
  rw [sure, possible]
  have at_table {a : ℕ → List V → V} (choice : Vectors q s a) : ∃ u, Legal K s u ∧
      q.respects u ∧ (Accepts s g C k a ↔ Within g C k u) := by
    obtain ⟨u, valid, tied, same⟩ := exists_table choice
    refine ⟨u, valid, tied, Iff.trans ?_ (forward_table valid fail C k)⟩
    unfold Accepts
    rw [layer_congr same le_rfl]
  constructor
  · constructor
    · intro all a choice
      obtain ⟨u, valid, tied, eq⟩ := at_table choice
      exact eq.mpr (all u valid tied)
    · intro all u valid tied
      exact (forward_table valid fail C k).mp (all _ (vectors_of_table valid tied))
  · constructor
    · rintro ⟨u, valid, tied, pass⟩
      exact ⟨_, vectors_of_table valid tied, (forward_table valid fail C k).mpr pass⟩
    · rintro ⟨a, choice, ends⟩
      obtain ⟨u, valid, tied, eq⟩ := at_table choice
      exact ⟨u, valid, tied, eq.mp ends⟩

end Forward

end WhichStep.Joint
