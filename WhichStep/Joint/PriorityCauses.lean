module

public import WhichStep.Joint.PriorityStatement
public import WhichStep.Joint.RestoredFlag

/-! # Single causes when one place has priority

A bit is behind a place `p` if it counts only through the added bit, and only while `p` is zero. All
other bits count directly. The staged audit and the ordered checker are both of this kind
(`Layered`). For each definition the single causes follow from the recorded bits.

* Older definitions: a one is a cause on its own, unless it is behind `p` and `p` is one
  (`Layered.older_iff`).
* Modified definition: a one is a cause on its own exactly if it is the only one, or if it is `p`
  and all other ones are behind `p` (`Layered.modified_iff`).
* If `p` is one, no group of places behind `p` and the added bit passes (`Layered.behind`).
* In the flat audit a group passes under the modified definition exactly if it contains all ones
  (`flat_pass`).
-/

@[expose] public section

namespace WhichStep.Joint.Priority

open Structural

/-! ### The flat audit -/

section Flat

variable {n : ℕ} {u : Fin n → Bool} {d : Act fun _ : Option (Fin n) => Bool} {v : Version}

/-- A recorded bit is read off the context, unless it is set. -/
theorem flat_free {i : Fin n} (e : d (some i) = none) : (repairs n).solve u d (some i) = u i :=
  (repairs n).solve_free e

/-- The decision is zero exactly if all bits are zero. -/
theorem flat_zero (out : d none = none) : (repairs n).solve u d none = false ↔
    ∀ i, (repairs n).solve u d (some i) = false := by
  rw [(repairs n).solve_free out]
  change decide (∃ i : Fin n, (repairs n).solve u d (some i) = true) = false ↔ _
  simp

/-- A context with a one leads to the decision one. -/
theorem flat_actual {i : Fin n} (one : u i = true) : (repairs n).actual u none = true := by
  by_contra high
  have low : (repairs n).actual u none = false := by simpa using high
  have zero := (flat_zero (u := u) (d := fun _ => none) rfl).mp low i
  exact Bool.false_ne_true (zero.symm.trans ((flat_free rfl).trans one))

/-- **Passing in the flat audit.** A group passes under the modified definition exactly if it
contains every place whose bit is one. -/
theorem flat_pass {j : Fin n} (one : u j = true) {G : Option (Fin n) → Prop} (out : ¬ G none) :
    Passes (repairs n) u (Keeps (repairs n) u none) G ↔ ∀ i, u i = true → G (some i) := by
  classical
  have act := flat_actual one
  constructor
  · rintro ⟨d, budget, changed⟩ i high
    have free : d none = none := by
      rcases budget none with e | e | e
      · exact (out e).elim
      · exact e
      · exact absurd ((repairs n).solve_set e) changed
    have zero : (repairs n).solve u d none = false := by
      have ne : (repairs n).solve u d none ≠ (repairs n).actual u none := changed
      rw [act] at ne
      simpa using ne
    have low := (flat_zero free).mp zero i
    rcases budget (some i) with e | e | e
    · exact e
    · exact absurd (low.symm.trans ((flat_free e).trans high)) Bool.false_ne_true
    · refine absurd (low.symm.trans (((repairs n).solve_set e).trans ?_)) Bool.false_ne_true
      exact (flat_free rfl).trans high
  · intro all
    let d : Act fun _ : Option (Fin n) => Bool := fun k => match k with
      | none => none
      | some i => if G (some i) then some false else none
    refine ⟨d, ?_, ?_⟩
    · rintro (_ | i)
      · exact .inr (.inl rfl)
      · by_cases mem : G (some i)
        · exact .inl mem
        · exact .inr (.inl (ite_eq_right mem))
    · change (repairs n).solve u d none ≠ (repairs n).actual u none
      rw [act, (flat_zero (d := d) rfl).mpr fun i => ?_]
      · exact Bool.false_ne_true
      · by_cases mem : G (some i)
        · exact (repairs n).solve_set (ite_eq_left mem)
        · rw [flat_free (ite_eq_right mem)]
          simpa using mt (all i) mem

/-- **The only cause of the flat audit** under the modified definition is the group of all ones. -/
theorem flat_modified {j : Fin n} (one : u j = true) (G : Option (Fin n) → Prop) :
    Version.modified.Cause (repairs n) u G none ↔ G = fun k => ∃ i, u i = true ∧ k = some i := by
  have least : ¬ ∃ i, u i = true ∧ (none : Option (Fin n)) = some i := fun ⟨_, _, e⟩ => nomatch e
  constructor
  · rintro ⟨out, pass, small⟩
    have all := (flat_pass one out).mp pass
    have sub : ∀ k, (∃ i, u i = true ∧ k = some i) → G k := by
      rintro _ ⟨i, high, rfl⟩
      exact all i high
    have back := small (fun k => ∃ i, u i = true ∧ k = some i) sub
      ((flat_pass one least).mpr fun i high => ⟨i, high, rfl⟩)
    exact funext fun k => propext ⟨back k, sub k⟩
  · rintro rfl
    refine ⟨least, (flat_pass one least).mpr fun i high => ⟨i, high, rfl⟩, fun D sub p => ?_⟩
    rintro _ ⟨i, high, rfl⟩
    exact (flat_pass one fun mem => least (sub none mem)).mp p i high

/-- A one is a cause on its own under the modified definition exactly if it is the only one. -/
theorem flat_modified_iff {j : Fin n} (one : u j = true) (i : Fin n) :
    Version.modified.Cause (repairs n) u (fun k => k = some i) none ↔
      u i = true ∧ ∀ k, k ≠ i → u k = false := by
  have ne : some i ≠ none := Option.some_ne_none i
  rw [Version.single ne]
  refine (flat_pass (G := fun k => k = some i) one (Ne.symm ne)).trans
    ⟨fun all => ?_, fun ⟨_, rest⟩ k high => ?_⟩
  · have only (k : Fin n) (high : u k = true) : k = i := Option.some.inj (all k high)
    refine ⟨only j one ▸ one, fun k ne => ?_⟩
    simpa using mt (only k) ne
  · by_contra other
    exact Bool.false_ne_true ((rest k fun e => other (congrArg some e)).symm.trans high)

/-- Set every bit other than `i` to zero. -/
def others (i : Fin n) : Act fun _ : Option (Fin n) => Bool
  | none => none
  | some k => if k = i then none else some false

/-- Turning off all other bits is a contingency for a one, and the updated definition accepts it. -/
theorem flat_contingency {i : Fin n} (high : u i = true) :
    Version.updated.Accepts (repairs n) u (fun k => k = some i) none (others i) := by
  have act := flat_actual high
  let d : Act fun _ : Option (Fin n) => Bool := fun k => match k with
    | none => none
    | some _ => some false
  refine older_contingency (Option.some_ne_none i) (d := d) (a := false) (ite_eq_left rfl) rfl rfl
    ?_ ?_ ?_
  · rintro (_ | k) ne
    · rfl
    · exact (ite_eq_right fun e => ne (congrArg some e)).symm
  · rw [act, (flat_zero (d := d) rfl).mpr fun k => (repairs n).solve_set rfl]
    exact Bool.false_ne_true
  · intro e own out _
    rw [act]
    by_contra zero
    have low := (flat_zero out).mp (by simpa using zero) i
    exact Bool.false_ne_true (low.symm.trans
      (((repairs n).solve_set own).trans ((flat_free rfl).trans high)))

/-- Every one is a cause on its own under the older definitions, and nothing else is. -/
theorem flat_older_iff {j : Fin n} (one : u j = true) (older : v ≠ .modified) (i : Fin n) :
    v.Cause (repairs n) u (fun k => k = some i) none ↔ u i = true := by
  have act := flat_actual one
  constructor
  · intro cause
    by_contra low
    have low : u i = false := by simpa using low
    refine not_passes_of_restored (C := fun k => k = some i) (F := fun _ => False)
      (Ne.symm (Option.some_ne_none i)) id ?_ cause.2.1
    intro d d' dy dy' set _ same changed
    have zero : (repairs n).solve u d none = false := by
      rw [act] at changed
      simpa using changed
    have all := (flat_zero dy).mp zero
    rw [act, (flat_zero dy').mpr fun k => ?_]
    · exact Bool.false_ne_true
    · by_cases eq : k = i
      · subst eq
        exact ((repairs n).solve_set (set _ rfl)).trans ((flat_free rfl).trans low)
      · have e := same (some k) (fun h => eq (Option.some.inj h)) id
        cases q : d (some k) with
        | none => exact ((flat_free (e.trans q)).trans (flat_free q).symm).trans (all k)
        | some b =>
          exact ((repairs n).solve_set (e.trans q)).trans
            (((repairs n).solve_set q).symm.trans (all k))
  · intro high
    have pass : Version.updated.Passes (repairs n) u (fun k => k = some i) none :=
      ⟨_, flat_contingency high⟩
    refine (Version.single (Option.some_ne_none i)).mpr ?_
    cases v with
    | modified => exact (older rfl).elim
    | updated => exact pass
    | original => exact original_of_updated pass

end Flat

/-! ### Audits with one added bit -/

/-- The values of the recorded bits, the decision and the added bit. -/
abbrev Bits (n : ℕ) : Option (Fin n) ⊕ Unit → Type := Sum.elim (fun _ => Bool) fun _ => Bool

/-- An audit with one added bit. -/
abbrev Extended (n : ℕ) := Model (Fin n → Bool) (Option (Fin n) ⊕ Unit) (Bits n)

variable {n : ℕ}

/-- The value of a recorded bit. -/
def place (N : Extended n) (u : Fin n → Bool) (d : Act (Bits n)) (i : Fin n) : Bool :=
  N.solve u d (.inl (some i))

/-- The value of the added bit. -/
def signal (N : Extended n) (u : Fin n → Bool) (d : Act (Bits n)) : Bool := N.solve u d (.inr ())

/-- The decision. -/
def decision (N : Extended n) (u : Fin n → Bool) (d : Act (Bits n)) : Bool :=
  N.solve u d (.inl none)

/-- **Bits behind a place.** The bits in `Q` count only through the added bit, and only while the
place `p` is zero. All other bits count directly. -/
structure Layered (N : Extended n) (p : Fin n) (Q : Fin n → Prop) : Prop where
  /-- The place with priority is not behind itself. -/
  first : ¬ Q p
  /-- A recorded bit is read off the context, unless it is set. -/
  free : ∀ u d i, d (.inl (some i)) = none → place N u d i = u i
  /-- The added bit is one if `p` is zero and some bit in `Q` is one. -/
  raised : ∀ u d, d (.inr ()) = none →
    (signal N u d = true ↔ place N u d p = false ∧ ∃ i, Q i ∧ place N u d i = true)
  /-- The decision is one if `p`, the added bit or another bit outside `Q` is one. -/
  ends : ∀ u d, d (.inl none) = none → (decision N u d = true ↔
    place N u d p = true ∨ signal N u d = true ∨ ∃ i, ¬ Q i ∧ i ≠ p ∧ place N u d i = true)

variable {N : Extended n} {p : Fin n} {Q : Fin n → Prop} {u : Fin n → Bool} {d : Act (Bits n)}
  {v : Version}

/-- If a Boolean differs from `true`, it is `false`. -/
theorem low_of {a b : Bool} (ne : a ≠ b) (high : b = true) : a = false := by
  subst high
  simpa using ne

/-- If a Boolean is `false`, it differs from every Boolean that is `true`. -/
theorem ne_of_low {a b : Bool} (low : a = false) (high : b = true) : a ≠ b := by
  subst low high
  exact Bool.false_ne_true

namespace Layered

/-- The decision is zero exactly if nothing that counts is one. -/
theorem zero_iff (h : Layered N p Q) (out : d (.inl none) = none) : decision N u d = false ↔
    place N u d p = false ∧ signal N u d = false ∧
      ∀ i, ¬ Q i → i ≠ p → place N u d i = false := by
  rw [← Bool.not_eq_true, h.ends u d out, not_or, not_or, Bool.not_eq_true, Bool.not_eq_true]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun no i q ne => ?_, ?_⟩
  · rw [← Bool.not_eq_true]
    exact fun high => no ⟨i, q, ne, high⟩
  · rintro low ⟨i, q, ne, high⟩
    exact Bool.false_ne_true ((low i q ne).symm.trans high)

/-- The recorded value of a bit. -/
theorem actual_place (h : Layered N p Q) (i : Fin n) : N.actual u (.inl (some i)) = u i :=
  h.free u _ i rfl

/-- The recorded value of the added bit. -/
theorem actual_signal (h : Layered N p Q) :
    signal N u (fun _ => none) = true ↔ u p = false ∧ ∃ i, Q i ∧ u i = true := by
  rw [h.raised u _ rfl, h.free u _ p rfl]
  exact and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => by
    rw [h.free u _ i rfl]

/-- A context with a one leads to the decision one. -/
theorem actual_decision (h : Layered N p Q) {i : Fin n} (one : u i = true) :
    decision N u (fun _ => none) = true := by
  rw [h.ends u _ rfl, h.actual_signal, h.free u _ p rfl]
  by_cases first : u p = true
  · exact .inl first
  by_cases q : Q i
  · exact .inr (.inl ⟨by simpa using first, i, q, one⟩)
  · exact .inr (.inr ⟨i, q, fun e => first (e ▸ one), (h.free u _ i rfl).trans one⟩)

/-- A bit keeps its value if the intervention on it stays the same. -/
theorem keep (h : Layered N p Q) {d' : Act (Bits n)} {i : Fin n}
    (e : d' (.inl (some i)) = d (.inl (some i))) : place N u d' i = place N u d i := by
  cases q : d (.inl (some i)) with
  | none => exact (h.free u d' i (e.trans q)).trans (h.free u d i q).symm
  | some b => exact (N.solve_set (e.trans q)).trans (N.solve_set q).symm

/-- **Behind a place that is one, nothing passes.** Let `p` be one. Then no group of bits behind `p`
and the added bit passes, in any of the three definitions. With `p` at zero, the added bit stays at
its recorded value zero, and the decision stays reversed. -/
theorem behind (h : Layered N p Q) (one : u p = true) {G : Option (Fin n) ⊕ Unit → Prop}
    (out : ¬ G (.inl none)) (low : ∀ i, G (.inl (some i)) → Q i) :
    ¬ v.Passes N u G (.inl none) := by
  have act := h.actual_decision one
  have down : signal N u (fun _ => none) = false := by
    rw [← Bool.not_eq_true, h.actual_signal]
    exact fun e => Bool.false_ne_true (e.1.symm.trans one)
  refine not_passes_of_restored (F := fun k => k = .inr ()) out (by simp) ?_
  intro d d' dy dy' set flags same changed
  obtain ⟨first, sig, rest⟩ := (h.zero_iff dy).mp (low_of changed act)
  have kept (i : Fin n) (q : ¬ Q i) : place N u d' i = place N u d i :=
    h.keep (same (.inl (some i)) (fun g => q (low i g)) (by simp))
  have still : signal N u d' = false := by
    by_cases mem : G (.inr ())
    · exact (N.solve_set (set _ mem)).trans down
    · rcases flags _ mem rfl with e | e
      · exact (N.solve_set e).trans down
      · exact (N.solve_set e).trans sig
  exact ne_of_low ((h.zero_iff dy').mpr ⟨(kept p h.first).trans first, still,
    fun i q ne => (kept i q).trans (rest i q ne)⟩) act

/-- **A zero does not pass.** Restoring a zero cannot raise the decision. -/
theorem zero_stuck (h : Layered N p Q) {j i : Fin n} (one : u j = true) (low : u i = false) :
    ¬ v.Passes N u (fun k => k = .inl (some i)) (.inl none) := by
  have act := h.actual_decision one
  refine not_passes_of_restored (F := fun _ => False) (by simp) id ?_
  intro d d' dy dy' set _ same changed
  obtain ⟨first, sig, rest⟩ := (h.zero_iff dy).mp (low_of changed act)
  have own : place N u d' i = false :=
    (N.solve_set (set _ rfl)).trans ((h.actual_place i).trans low)
  have kept (k : Fin n) (ne : k ≠ i) : place N u d' k = place N u d k :=
    h.keep (same (.inl (some k)) (by simpa using ne) id)
  have less (k : Fin n) (zero : place N u d k = false) : place N u d' k = false := by
    by_cases eq : k = i
    · rw [eq]
      exact own
    · exact (kept k eq).trans zero
  have still : signal N u d' = false := by
    have e := same (.inr ()) (by simp) id
    cases q : d (.inr ()) with
    | some b => exact (N.solve_set (e.trans q)).trans ((N.solve_set q).symm.trans sig)
    | none =>
      rw [← Bool.not_eq_true, h.raised u d' (e.trans q)]
      rintro ⟨_, k, hk, high⟩
      have ne : k ≠ i := fun eq => Bool.false_ne_true (own.symm.trans (eq ▸ high))
      have up := (h.raised u d q).mpr ⟨first, k, hk, (kept k ne).symm.trans high⟩
      exact Bool.false_ne_true (sig.symm.trans up)
  exact ne_of_low ((h.zero_iff dy').mpr ⟨less p first, still,
    fun k q ne => less k (rest k q ne)⟩) act

/-- **A contingency with all other bits off.** A one that is not behind a one is a cause on its own
under the older definitions. -/
theorem older_single (h : Layered N p Q) (older : v ≠ .modified) {i : Fin n} (one : u i = true)
    (free : ¬ (u p = true ∧ Q i)) : v.Cause N u (fun k => k = .inl (some i)) (.inl none) := by
  have act := h.actual_decision one
  let w : Act (Bits n) := fun k => match k with
    | .inl none => none
    | .inl (some j) => if j = i then none else some false
    | .inr _ => none
  let d : Act (Bits n) := fun k => match k with
    | .inl none => none
    | .inl (some _) => some false
    | .inr _ => none
  have low (j : Fin n) : place N u d j = false := N.solve_set rfl
  refine older_cause older (by simp) (w := w) (d := d) (a := false) (ite_eq_left rfl) rfl rfl
    ?_ ?_ ?_
  · rintro ((_ | j) | _) ne
    · rfl
    · exact (ite_eq_right fun e => ne (by rw [e])).symm
    · rfl
  · refine ne_of_low ((h.zero_iff rfl).mpr ⟨low p, ?_, fun j _ _ => low j⟩) act
    rw [← Bool.not_eq_true, h.raised u d rfl]
    rintro ⟨_, j, _, high⟩
    exact Bool.false_ne_true ((low j).symm.trans high)
  · intro e own out rest
    have high : place N u e i = true := (N.solve_set own).trans ((h.actual_place i).trans one)
    refine Eq.trans ?_ act.symm
    refine (h.ends u e out).mpr ?_
    by_cases ip : i = p
    · exact .inl (ip ▸ high)
    by_cases q : Q i
    · have zero : u p = false := by simpa using fun t => free ⟨t, q⟩
      have first : place N u e p = false := by
        rcases rest (.inl (some p)) (by simpa using Ne.symm ip) with r | r | r
        · exact (h.free u e p r).trans zero
        · exact N.solve_set (r.trans (ite_eq_right (Ne.symm ip)))
        · exact (N.solve_set r).trans ((h.actual_place p).trans zero)
      have up : signal N u e = true := by
        rcases rest (.inr ()) (by simp) with r | r | r
        · exact (h.raised u e r).mpr ⟨first, i, q, high⟩
        · exact (h.raised u e r).mpr ⟨first, i, q, high⟩
        · exact (N.solve_set r).trans (h.actual_signal.mpr ⟨zero, i, q, one⟩)
      exact .inr (.inl up)
    · exact .inr (.inr ⟨i, q, ip, high⟩)

/-- **A cause by holds.** Let `i` be the only one, or let `i` be `p` and let all other ones be
behind `p`. Then `i` is a cause on its own in all three definitions. In the second case the added
bit is held at its recorded value zero. -/
theorem held_single (h : Layered N p Q) {i : Fin n} (one : u i = true)
    (rest : ∀ j, j ≠ i → u j = true → i = p ∧ Q j) (v : Version) :
    v.Cause N u (fun k => k = .inl (some i)) (.inl none) := by
  have act := h.actual_decision one
  let d : Act (Bits n) := fun k => match k with
    | .inl none => none
    | .inl (some j) => if j = i then some false else none
    | .inr _ => if i = p then some false else none
  have own : place N u d i = false := N.solve_set (ite_eq_left rfl)
  have other (j : Fin n) (ne : j ≠ i) : place N u d j = u j := h.free u d j (ite_eq_right ne)
  have down (ip : i = p) : signal N u (fun _ => none) = false := by
    rw [← Bool.not_eq_true, h.actual_signal]
    exact fun e => Bool.false_ne_true (e.1.symm.trans (ip ▸ one))
  refine held_cause v (by simp) (d := d) ?_ ?_
  · rintro ((_ | j) | _) ne
    · exact .inl rfl
    · exact .inl (ite_eq_right fun e => ne (by rw [e]))
    · by_cases ip : i = p
      · exact .inr ((ite_eq_left ip).trans (congrArg some (down ip).symm))
      · exact .inl (ite_eq_right ip)
  · refine ne_of_low ((h.zero_iff rfl).mpr ⟨?_, ?_, fun j q _ => ?_⟩) act
    · by_cases ip : i = p
      · exact ip ▸ own
      · rw [other p (Ne.symm ip), ← Bool.not_eq_true]
        exact fun high => ip (rest p (Ne.symm ip) high).1
    · by_cases ip : i = p
      · exact N.solve_set (ite_eq_left ip)
      · rw [← Bool.not_eq_true, h.raised u d (ite_eq_right ip)]
        rintro ⟨_, j, _, high⟩
        by_cases eq : j = i
        · exact Bool.false_ne_true (own.symm.trans (eq ▸ high))
        · exact ip (rest j eq ((other j eq).symm.trans high)).1
    · by_cases eq : j = i
      · rw [eq]
        exact own
      · rw [other j eq, ← Bool.not_eq_true]
        exact fun high => q (rest j eq high).2

/-- If a single one passes under the modified definition, then every other one is behind it. -/
theorem modified_needs (h : Layered N p Q) {i : Fin n} (one : u i = true)
    (pass : Version.modified.Passes N u (fun k => k = .inl (some i)) (.inl none)) :
    ∀ j, j ≠ i → u j = true → i = p ∧ Q j := by
  have act := h.actual_decision one
  obtain ⟨d, budget, changed⟩ := pass
  have out : d (.inl none) = none := by
    rcases budget (.inl none) with e | e | e
    · exact nomatch e
    · exact e
    · exact absurd (N.solve_set e) changed
  obtain ⟨first, sig, rest⟩ := (h.zero_iff out).mp (low_of changed act)
  have held (j : Fin n) (ne : j ≠ i) : place N u d j = u j := by
    rcases budget (.inl (some j)) with e | e | e
    · exact absurd (Option.some.inj (Sum.inl.inj e)) ne
    · exact h.free u d j e
    · exact (N.solve_set e).trans (h.actual_place j)
  intro j ne high
  have up : place N u d j = true := (held j ne).trans high
  have q : Q j := by
    by_contra q
    by_cases jp : j = p
    · exact Bool.false_ne_true (first.symm.trans (jp ▸ up))
    · exact Bool.false_ne_true ((rest j q jp).symm.trans up)
  refine ⟨?_, q⟩
  by_contra ip
  have zero : u p = false := (held p (Ne.symm ip)).symm.trans first
  have on : signal N u d = true := by
    rcases budget (.inr ()) with e | e | e
    · exact nomatch e
    · exact (h.raised u d e).mpr ⟨first, j, q, up⟩
    · exact (N.solve_set e).trans (h.actual_signal.mpr ⟨zero, j, q, high⟩)
  exact Bool.false_ne_true (sig.symm.trans on)

/-- **Single causes, older definitions.** They are the ones that are not behind a one. -/
theorem older_iff (h : Layered N p Q) {j : Fin n} (one : u j = true) (older : v ≠ .modified)
    (i : Fin n) : v.Cause N u (fun k => k = .inl (some i)) (.inl none) ↔
      u i = true ∧ ¬ (u p = true ∧ Q i) := by
  refine ⟨fun cause => ⟨?_, fun ⟨first, q⟩ => ?_⟩,
    fun ⟨high, free⟩ => h.older_single older high free⟩
  · by_contra low
    exact h.zero_stuck one (by simpa using low) cause.2.1
  · refine h.behind first (by simp) (fun k hk => ?_) cause.2.1
    obtain rfl : k = i := Option.some.inj (Sum.inl.inj hk)
    exact q

/-- **Single causes, modified definition.** They are the ones for which every other one is behind
them. -/
theorem modified_iff (h : Layered N p Q) {j : Fin n} (one : u j = true) (i : Fin n) :
    Version.modified.Cause N u (fun k => k = .inl (some i)) (.inl none) ↔
      u i = true ∧ ∀ k, k ≠ i → u k = true → i = p ∧ Q k := by
  refine ⟨fun cause => ?_, fun ⟨high, rest⟩ => h.held_single high rest _⟩
  have high : u i = true := by
    by_contra low
    exact h.zero_stuck one (by simpa using low) cause.2.1
  exact ⟨high, h.modified_needs high cause.2.1⟩

end Layered

/-! ### The two examples of this kind -/

/-- An old bit in a model that extends the flat audit by one bit. -/
theorem added_free {g : (Fin n → Bool) → (Option (Fin n) → Bool) → Bool}
    {f : (Fin n → Bool) → (Option (Fin n) → Bool) → Bool → Bool} {i : Fin n}
    (e : d (.inl (some i)) = none) : place (addOne (repairs n) none g f) u d i = u i :=
  addOne_other (repairs n) none g f u (Option.some_ne_none i) e

/-- The added bit and the decision read the current values of the recorded bits. -/
theorem added_reads (N : Extended n) (u : Fin n → Bool) (d : Act (Bits n)) (i : Fin n) :
    trunc (repairs n) u (olds N u d) ((repairs n).rank none) (some i) = place N u d i :=
  trunc_early (repairs n) u _ i.isLt

/-- In the staged audit all other places are behind the place with priority. -/
theorem staged_layered (p : Fin n) : Layered (staged n p) p fun i => i ≠ p where
  first ne := ne rfl
  free u d i e := added_free e
  raised u d e := by
    have new := addOne_new (repairs n) none
      (fun _ x => !x (some p) && decide (∃ i, i ≠ p ∧ x (some i) = true))
      (fun _ x later => x (some p) || later) u e
    have reads := added_reads (staged n p) u d
    refine (iff_of_eq (congrArg (fun b : Bool => b = true) new)).trans ?_
    simp only [staged] at reads ⊢
    simp only [reads]
    simp
  ends u d e := by
    have last : decision (staged n p) u d =
        (place (staged n p) u d p || signal (staged n p) u d) :=
      (addOne_outcome (repairs n) none
        (fun _ x => !x (some p) && decide (∃ i, i ≠ p ∧ x (some i) = true))
        (fun _ x later => x (some p) || later) u e).trans
      (congrArg (fun b : Bool => b || signal (staged n p) u d) (added_reads (staged n p) u d p))
    refine (iff_of_eq (congrArg (fun b : Bool => b = true) last)).trans ?_
    rw [Bool.or_eq_true]
    simp

/-- In the ordered checker only the second test is behind the first one. -/
theorem checker_layered : Layered checker 0 fun i => i = 1 where
  first := by decide
  free u d i e := added_free e
  raised u d e := by
    have new := addOne_new (repairs 3) none (fun _ x => !x (some 0) && x (some 1))
      (fun _ x second => x (some 0) || second || x (some 2)) u e
    have reads := added_reads checker u d
    refine (iff_of_eq (congrArg (fun b : Bool => b = true) new)).trans ?_
    simp only [checker] at reads ⊢
    simp only [reads]
    simp
  ends u d e := by
    have last : decision checker u d =
        (place checker u d 0 || signal checker u d || place checker u d 2) :=
      (addOne_outcome (repairs 3) none (fun _ x => !x (some 0) && x (some 1))
        (fun _ x second => x (some 0) || second || x (some 2)) u e).trans
      (congrArg₂ (fun a b : Bool => a || signal checker u d || b)
        (added_reads checker u d 0) (added_reads checker u d 2))
    refine (iff_of_eq (congrArg (fun b : Bool => b = true) last)).trans ?_
    have third : (∃ i : Fin 3, ¬ i = 1 ∧ i ≠ 0 ∧ place checker u d i = true) ↔
        place checker u d 2 = true := by
      constructor
      · rintro ⟨i, one, zero, high⟩
        fin_cases i
        · exact (zero rfl).elim
        · exact (one rfl).elim
        · exact high
      · exact fun high => ⟨2, by decide, by decide, high⟩
    rw [third, Bool.or_eq_true, Bool.or_eq_true, or_assoc]

end WhichStep.Joint.Priority
