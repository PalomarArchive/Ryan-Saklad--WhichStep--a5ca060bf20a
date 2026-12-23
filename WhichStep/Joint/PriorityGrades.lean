module

public import WhichStep.Joint.Priority

/-! # Grades in a relay and behind a gate

The degree of responsibility is one over a least number of variables. Upper bounds come from an
explicit intervention, lower bounds from the variables that every witness has to set.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Priority

namespace Priority

/-! ### Least numbers -/

/-- A list that contains a finite set is at least as long as this set is large. -/
theorem length_of_mem {κ : Type} [DecidableEq κ] {l : List κ} (S : Finset κ)
    (sub : ∀ k ∈ S, k ∈ l) : S.card ≤ l.length :=
  (Finset.card_le_card fun k hk => List.mem_toFinset.mpr (sub k hk)).trans l.toFinset_card_le

/-- The degree is one over `n` if a cause shows its effect with `n` variables and never with
fewer. -/
theorem degree_eq {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ} {n : ℕ}
    (shows_ : ShowsWith N u x y n) (least : ∀ m, ShowsWith N u x y m → n ≤ m) :
    degree N u x y = 1 / (n : ℚ) := by
  have number : leastNumber (ShowsWith N u x y) = n :=
    leastNumber_eq shows_ fun m lt h => absurd (least m h) (Nat.not_le.mpr lt)
  exact (ite_eq_left ⟨n, shows_⟩).trans (by rw [number])

/-- The earlier degree is one over `n + 1` if the outcome depends on `x` after `n` changes and not
after fewer. -/
theorem earlierDegree_eq {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ}
    {v : Version} {n : ℕ} (cause : v.Cause N u (fun k => k = x) y)
    (after : DependsAfter v N u x y n) (least : ∀ m, m < n → ¬ DependsAfter v N u x y m) :
    earlierDegree v N u x y = 1 / ((n : ℚ) + 1) :=
  (ite_eq_left ⟨cause, n, after⟩).trans (by rw [leastNumber_eq after least])

/-! ### The relay -/

/-- The context with all three messages. -/
abbrev sent : Fin 3 → Bool := fun _ => true

variable {d : Act (Bits 3)}

/-- The added bit of the relay. -/
theorem relay_signal (e : d (.inr ()) = none) :
    signal relay sent d = (place relay sent d 1 || place relay sent d 2) := by
  have new := addOne_new (repairs 3) none (fun _ x => x (some 1) || x (some 2))
    (fun _ x sent => x (some 0) || sent) sent e
  refine new.trans ?_
  exact congrArg₂ (fun a b : Bool => a || b) (added_reads relay sent d 1)
    (added_reads relay sent d 2)

/-- The decision of the relay. -/
theorem relay_decision (e : d (.inl none) = none) :
    decision relay sent d = (place relay sent d 0 || signal relay sent d) := by
  have last := addOne_outcome (repairs 3) none (fun _ x => x (some 1) || x (some 2))
    (fun _ x sent => x (some 0) || sent) sent e
  refine last.trans ?_
  exact congrArg (fun a : Bool => a || signal relay sent d) (added_reads relay sent d 0)

/-- A message that is not set is present. -/
theorem relay_free {i : Fin 3} (e : d (.inl (some i)) = none) : place relay sent d i = true :=
  added_free e

/-- With all messages present the added bit and the decision are one. -/
theorem relay_actual : signal relay sent (fun _ => none) = true ∧
    decision relay sent (fun _ => none) = true := by
  have up : signal relay sent (fun _ => none) = true := by
    rw [relay_signal rfl, relay_free rfl]
    rfl
  exact ⟨up, by rw [relay_decision rfl, up, Bool.or_true]⟩

/-- Set the members of a list to zero. -/
def offAll (l : List (Option (Fin 3) ⊕ Unit)) : Act (Bits 3)
  | .inl k => if .inl k ∈ l then some false else none
  | .inr k => if .inr k ∈ l then some false else none

/-- Places outside the list are left alone. -/
theorem offAll_none {l : List (Option (Fin 3) ⊕ Unit)} {k : Option (Fin 3) ⊕ Unit} (no : k ∉ l) :
    offAll l k = none := by
  cases k <;> exact ite_eq_right no

/-- Places on the list are set. -/
theorem offAll_ne {l : List (Option (Fin 3) ⊕ Unit)} {k : Option (Fin 3) ⊕ Unit} (yes : k ∈ l) :
    offAll l k ≠ none := by
  cases k <;> exact fun e => nomatch (ite_eq_left yes).symm.trans e

/-- Without the first message the relay is needed. If the added bit is off, or both messages behind
it are absent, then the decision is zero. -/
theorem relay_off {l : List (Option (Fin 3) ⊕ Unit)} (out : .inl none ∉ l)
    (first : .inl (some 0) ∈ l)
    (rest : .inr () ∈ l ∨ .inl (some 1) ∈ l ∧ .inl (some 2) ∈ l) :
    decision relay sent (offAll l) = false := by
  have low (i : Fin 3) (mem : (.inl (some i) : Option (Fin 3) ⊕ Unit) ∈ l) :
      place relay sent (offAll l) i = false :=
    relay.solve_set (i := .inl (some i)) (ite_eq_left mem)
  have down : signal relay sent (offAll l) = false := by
    by_cases mem : (.inr () : Option (Fin 3) ⊕ Unit) ∈ l
    · exact relay.solve_set (i := .inr ()) (ite_eq_left mem)
    · obtain ⟨one, two⟩ := rest.resolve_left mem
      rw [relay_signal (offAll_none mem), low 1 one, low 2 two]
      rfl
  rw [relay_decision (offAll_none out), low 0 first, down]
  rfl

/-- **Passing in the relay.** A group passes exactly if it contains the first message, and the added
bit or both other messages. -/
theorem relay_pass {G : Option (Fin 3) ⊕ Unit → Prop} (out : ¬ G (.inl none)) :
    Version.modified.Passes relay sent G (.inl none) ↔
      G (.inl (some 0)) ∧ (G (.inr ()) ∨ G (.inl (some 1)) ∧ G (.inl (some 2))) := by
  constructor
  · rintro ⟨d, budget, changed⟩
    have free : d (.inl none) = none := by
      rcases budget (.inl none) with e | e | e
      · exact (out e).elim
      · exact e
      · exact absurd (relay.solve_set e) changed
    have zero : decision relay sent d = false := low_of changed relay_actual.2
    rw [relay_decision free, Bool.or_eq_false_iff] at zero
    have member (i : Fin 3) (low : place relay sent d i = false) : G (.inl (some i)) := by
      rcases budget (.inl (some i)) with e | e | e
      · exact e
      · exact absurd (low.symm.trans (relay_free e)) Bool.false_ne_true
      · exact absurd (low.symm.trans ((relay.solve_set e).trans (relay_free rfl)))
          Bool.false_ne_true
    refine ⟨member 0 zero.1, ?_⟩
    rcases budget (.inr ()) with e | e | e
    · exact .inl e
    · have both := zero.2
      rw [relay_signal e, Bool.or_eq_false_iff] at both
      exact .inr ⟨member 1 both.1, member 2 both.2⟩
    · exact absurd (zero.2.symm.trans ((relay.solve_set e).trans relay_actual.1))
        Bool.false_ne_true
  · rintro ⟨first, rest⟩
    have shown {l : List (Option (Fin 3) ⊕ Unit)} (sub : ∀ k ∈ l, G k)
        (low : decision relay sent (offAll l) = false) :
        Version.modified.Passes relay sent G (.inl none) := by
      refine ⟨offAll l, fun k => ?_, ne_of_low low relay_actual.2⟩
      by_cases mem : k ∈ l
      · exact .inl (sub k mem)
      · exact .inr (.inl (offAll_none mem))
    rcases rest with new | ⟨one, two⟩
    · exact shown (l := [.inl (some 0), .inr ()]) (by simp [first, new])
        (relay_off (by simp) (by simp) (.inl (by simp)))
    · exact shown (l := [.inl (some 0), .inl (some 1), .inl (some 2)]) (by simp [first, one, two])
        (relay_off (by simp) (by simp) (.inr (by simp)))

/-- The group of all three messages. -/
abbrev triple : Option (Fin 3) ⊕ Unit → Prop := old fun k => k ≠ none

/-- The group of the first message and the added bit. -/
abbrev pair : Option (Fin 3) ⊕ Unit → Prop := fun k => k = .inl (some 0) ∨ k = .inr ()

/-- The triple contains exactly the messages. -/
theorem triple_iff (k : Option (Fin 3)) : triple (.inl k) ↔ k ≠ none :=
  ⟨fun ⟨_, ne, e⟩ => Sum.inl.inj e ▸ ne, fun ne => ⟨k, ne, rfl⟩⟩

/-- The triple does not contain the added bit. -/
theorem triple_new : ¬ triple (.inr ()) := fun ⟨_, _, e⟩ => nomatch e

/-- **The two causes in the relay.** -/
theorem relay_causes (G : Option (Fin 3) ⊕ Unit → Prop) :
    Version.modified.Cause relay sent G (.inl none) ↔ G = triple ∨ G = pair := by
  have three : ¬ triple (.inl none) := fun h => (triple_iff none).mp h rfl
  have two : ¬ pair (.inl none) := by simp
  constructor
  · rintro ⟨out, pass, least⟩
    obtain ⟨first, new | ⟨one, last⟩⟩ := (relay_pass out).mp pass
    · right
      have sub : ∀ k, pair k → G k := by
        rintro _ (rfl | rfl)
        · exact first
        · exact new
      have back := least pair sub ((relay_pass two).mpr ⟨.inl rfl, .inl (.inr rfl)⟩)
      exact funext fun k => propext ⟨back k, sub k⟩
    · left
      have sub : ∀ k, triple k → G k := by
        rintro _ ⟨_ | i, ne, rfl⟩
        · exact (ne rfl).elim
        · fin_cases i
          · exact first
          · exact one
          · exact last
      have back := least triple sub ((relay_pass three).mpr
        ⟨(triple_iff _).mpr (by simp), .inr ⟨(triple_iff _).mpr (by simp),
          (triple_iff _).mpr (by simp)⟩⟩)
      exact funext fun k => propext ⟨back k, sub k⟩
  · rintro (rfl | rfl)
    · refine ⟨three, (relay_pass three).mpr ⟨(triple_iff _).mpr (by simp),
        .inr ⟨(triple_iff _).mpr (by simp), (triple_iff _).mpr (by simp)⟩⟩, fun D sub p => ?_⟩
      obtain ⟨first, rest⟩ := (relay_pass fun h => three (sub _ h)).mp p
      obtain ⟨one, last⟩ := rest.resolve_left fun h => triple_new (sub _ h)
      rintro _ ⟨_ | i, ne, rfl⟩
      · exact (ne rfl).elim
      · fin_cases i
        · exact first
        · exact one
        · exact last
    · refine ⟨two, (relay_pass two).mpr ⟨.inl rfl, .inl (.inr rfl)⟩, fun D sub p => ?_⟩
      obtain ⟨first, rest⟩ := (relay_pass fun h => two (sub _ h)).mp p
      have new : D (.inr ()) := rest.resolve_right fun h => by
        rcases sub _ h.1 with e | e <;> simp at e
      rintro _ (rfl | rfl)
      · exact first
      · exact new

/-- A cause in the relay shows its effect with as many variables as it has members. -/
theorem relay_shows {C : Option (Fin 3) ⊕ Unit → Prop} {l : List (Option (Fin 3) ⊕ Unit)}
    {x : Option (Fin 3) ⊕ Unit} (cause : Version.modified.Cause relay sent C (.inl none))
    (same : ∀ k, k ∈ l ↔ C k) (mem : C x) : ShowsWith relay sent x (.inl none) l.length := by
  obtain ⟨first, rest⟩ := (relay_pass cause.1).mp cause.2.1
  refine ⟨C, cause, mem, offAll l, l, le_rfl, fun k ne => ?_,
    fun k hk => offAll_ne ((same k).mpr hk), fun k => ?_,
    ne_of_low (relay_off (mt (same _).mp cause.1) ((same _).mpr first)
      (rest.imp (same _).mpr fun h => ⟨(same _).mpr h.1, (same _).mpr h.2⟩)) relay_actual.2⟩
  · by_contra no
    exact ne (offAll_none no)
  · by_cases hk : k ∈ l
    · exact .inl ((same k).mp hk)
    · exact .inr (.inl (offAll_none hk))

/-- The three grades in the relay. -/
theorem relay_degree (i : Fin 3) : degree relay sent (.inl (some i)) (.inl none) =
    if i = 0 then 1 / 2 else 1 / 3 := by
  have need {C : Option (Fin 3) ⊕ Unit → Prop} {d : Act (Bits 3)}
      {l : List (Option (Fin 3) ⊕ Unit)} (all : ∀ k, d k ≠ none → k ∈ l)
      (set : ∀ k, C k → d k ≠ none) (S : Finset (Option (Fin 3) ⊕ Unit)) (sub : ∀ k ∈ S, C k) :
      S.card ≤ l.length := length_of_mem S fun k hk => all k (set k (sub k hk))
  have inside (j : Fin 3) : triple (.inl (some j)) := (triple_iff _).mpr (Option.some_ne_none j)
  by_cases first : i = 0
  · subst first
    rw [ite_eq_left rfl]
    refine (degree_eq (n := 2) (relay_shows ((relay_causes pair).mpr (.inr rfl))
      (l := [.inl (some 0), .inr ()]) (by simp) (.inl rfl)) fun m h => ?_).trans (by norm_num)
    obtain ⟨C, cause, _, d, l, len, all, set, _⟩ := h
    rcases (relay_causes C).mp cause with rfl | rfl
    · have size : ({.inl (some 0), .inl (some 1)} : Finset (Option (Fin 3) ⊕ Unit)).card = 2 := by
        decide
      rw [← size]
      refine (need all set _ fun k hk => ?_).trans len
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact inside 0
      · exact (Finset.mem_singleton.mp hk) ▸ inside 1
    · have size : ({.inl (some 0), .inr ()} : Finset (Option (Fin 3) ⊕ Unit)).card = 2 := by
        decide
      rw [← size]
      refine (need all set _ fun k hk => ?_).trans len
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact .inl rfl
      · exact .inr (Finset.mem_singleton.mp hk)
  · rw [ite_eq_right first]
    have members (k : Option (Fin 3) ⊕ Unit) :
        k ∈ [.inl (some 0), .inl (some 1), .inl (some 2)] ↔ triple k := by
      constructor
      · intro hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact inside 0
        · exact inside 1
        · exact inside 2
      · rintro ⟨_ | j, ne, rfl⟩
        · exact (ne rfl).elim
        · fin_cases j <;> simp
    refine (degree_eq (n := 3) (relay_shows ((relay_causes triple).mpr (.inl rfl)) members
      (inside i)) fun m h => ?_).trans (by norm_num)
    obtain ⟨C, cause, mem, d, l, len, all, set, _⟩ := h
    rcases (relay_causes C).mp cause with rfl | rfl
    · have size : ({.inl (some 0), .inl (some 1), .inl (some 2)} :
          Finset (Option (Fin 3) ⊕ Unit)).card = 3 := by decide
      rw [← size]
      refine (need all set _ fun k hk => (members k).mp ?_).trans len
      simpa using hk
    · exact absurd mem (by simpa using first)

end Priority

/-- The grades in the flat model and in the relay. -/
theorem relay_grade : RelayGrade := by
  unfold RelayGrade
  intro u
  have flat (C : Option (Fin 3) → Prop) :
      Version.modified.Cause (repairs 3) u C none ↔ C = fun k => k ≠ none := by
    have eq : (fun k : Option (Fin 3) => ∃ i, u i = true ∧ k = some i) = fun k => k ≠ none := by
      funext k
      apply propext
      cases k with
      | none => exact ⟨fun ⟨_, _, e⟩ => (nomatch e), fun h => (h rfl).elim⟩
      | some i => exact ⟨fun _ => Option.some_ne_none i, fun _ => ⟨i, rfl, rfl⟩⟩
    rw [flat_modified (j := 0) rfl, eq]
  refine ⟨addOne_refines _ _ _ _ fun w x => ?_, flat, fun i => ?_, relay_causes, relay_degree⟩
  · change (x (some 0) || (x (some 1) || x (some 2))) = decide (∃ i : Fin 3, x (some i) = true)
    have some_iff : (∃ i : Fin 3, x (some i) = true) ↔
        (x (some 0) || (x (some 1) || x (some 2))) = true := by
      rw [Fin.exists_fin_succ, Fin.exists_fin_two, Bool.or_eq_true, Bool.or_eq_true]
      exact Iff.rfl
    exact (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans some_iff)).symm
  · refine (degree_eq (n := 3) ?_ ?_).trans (by norm_num)
    · refine ⟨_, (flat _).mpr rfl, Option.some_ne_none i, fun k => k.bind fun _ => some false,
        [some 0, some 1, some 2], le_rfl, ?_, ?_, ?_, ?_⟩
      · rintro (_ | j) ne
        · exact (ne rfl).elim
        · fin_cases j <;> simp
      · rintro (_ | j) ne
        · exact (ne rfl).elim
        · exact Option.some_ne_none _
      · rintro (_ | j)
        · exact .inr (.inl rfl)
        · exact .inl (Option.some_ne_none j)
      · rw [flat_actual (i := 0) (u := u) rfl,
          (flat_zero rfl).mpr fun j => (repairs 3).solve_set rfl]
        exact Bool.false_ne_true
    · rintro m ⟨C, cause, _, d, l, len, all, set, _⟩
      rw [(flat C).mp cause] at set
      have size : ({some 0, some 1, some 2} : Finset (Option (Fin 3))).card = 3 := by decide
      rw [← size]
      refine (length_of_mem _ fun k mem => all k (set k ?_)).trans len
      rintro rfl
      simp at mem

/-- The gate and the downgrade, in the flat model and in the staged one. -/
theorem preempted : Preempted := by
  unfold Preempted
  intro u
  have layered := staged_layered (0 : Fin 2)
  have one : u 0 = true := rfl
  have spared (v : Version) : ¬ v.Blames (staged 2 0) u (.inl (some 1)) (.inl none) := by
    rintro ⟨G, cause, mem⟩
    rw [(staged_only one v G).mp cause] at mem
    simp at mem
  have down : signal (staged 2 0) u (fun _ => none) = false := by
    have off : ¬ signal (staged 2 0) u (fun _ => none) = true := by
      rw [layered.actual_signal]
      exact fun h => Bool.false_ne_true (h.1.symm.trans one)
    simpa using off
  have first : earlierDegree .updated (staged 2 0) u (.inl (some 0)) (.inl none) = 1 :=
    (earlierDegree_eq (n := 0) ((staged_only one .updated _).mpr rfl)
      (dependsAfter_zero.mpr ((staged_only one .modified _).mpr rfl).2.1)
      fun m lt => (Nat.not_lt_zero m lt).elim).trans (by norm_num)
  refine ⟨fun i => ?_, staged_refines 2 0, spared, ite_eq_right fun ⟨cause, _⟩ =>
    spared _ ⟨_, cause, rfl⟩, first, down, fun d out gate _ held => (layered.zero_iff out).mpr
      ⟨(staged 2 0).solve_set gate, (staged 2 0).solve_set held, fun i no ne => (no ne).elim⟩⟩
  have high : u i = true := rfl
  have other : ∀ i j : Fin 2, j ≠ i → j = i + 1 := by decide
  have apart : ∀ i : Fin 2, i + 1 ≠ i := by decide
  refine (earlierDegree_eq (n := 1) ((flat_older_iff high (by simp) i).mpr high)
    ⟨others i, flat_contingency high, [some (i + 1)], le_rfl, fun k => ?_⟩
    fun m lt after => ?_).trans (by norm_num)
  · cases k with
    | none => exact .inr (.inl rfl)
    | some k =>
      by_cases eq : k = i
      · exact .inr (.inl (ite_eq_left eq))
      · exact .inl (by rw [other i k eq]; exact List.mem_singleton_self _)
  · obtain rfl : m = 0 := by omega
    have all := (flat_pass (G := fun k => k = some i) high (Ne.symm (Option.some_ne_none i))).mp
      (dependsAfter_zero.mp after) (i + 1) rfl
    exact apart i (Option.some.inj all)

end WhichStep.Joint
