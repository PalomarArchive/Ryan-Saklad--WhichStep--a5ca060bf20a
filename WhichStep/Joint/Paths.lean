module

public import WhichStep.Joint.Statement

/-! # From paths in the backward test to fixed interventions

For a fixed response table a winning path specifies a single intervention,
chosen by recording the holds and edits on that path. Conversely the solution
of an intervention traces a legal path in the test.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

variable {V : Type} {T : ℕ}

/-- Append the next entry of a complete history. -/
theorem take_succ (x : Fin T → V) (i : Fin T) :
    (List.ofFn x).take (i.val + 1) = before [] x i ++ [x i] := by
  have lt : i.val < (List.ofFn x).length := by simp
  rw [List.take_succ_eq_append_getElem lt]
  simp [before]

private theorem extends_step (x : Fin T → V) (i : Fin T) (h : List V)
    (len : h.length = i.val) (a : V) :
    (List.ofFn x).take (h ++ [a]).length = h ++ [a] ↔ before [] x i = h ∧ x i = a := by
  rw [List.length_append, len, List.length_singleton, take_succ, List.append_singleton_inj]

/-- A completed path. Every step outside the paid set is either held at the
factual token or allowed to run naturally at its own recomputed history. -/
def Completes (u : List V → V) (s : Fin T → V) (g : List V → Bool)
    (C : Finset (Fin T)) (h : List V) (k : ℕ) : Prop :=
  ∃ x : Fin T → V, (List.ofFn x).take h.length = h ∧ g (List.ofFn x) = true ∧
    ∃ D ⊆ C, D.card ≤ k ∧ ∀ i : Fin T, h.length ≤ i.val →
      i ∈ D ∨ x i = s i ∨ x i = u (before [] x i)

open Classical in
private theorem prepend (u : List V → V) (s : Fin T → V) (g : List V → Bool)
    (C : Finset (Fin T)) (h : List V) (k : ℕ) (i : Fin T) (len : h.length = i.val)
    (a : V) (how : (a = s i ∨ a = u h) ∨ i ∈ C ∧ 0 < k)
    (rest : Completes u s g C (h ++ [a]) (if a = s i ∨ a = u h then k else k-1)) :
    Completes u s g C h k := by
  classical
  obtain ⟨x, ext, goal, D, sub, size, path⟩ := rest
  obtain ⟨pref, xi⟩ := (extends_step x i h len a).mp ext
  refine ⟨x, ?_, goal, ?_⟩
  · rw [len]
    simpa only [before, List.nil_append] using pref
  have future (j : Fin T) (hj : h.length ≤ j.val) (ne : j ≠ i) :
      j ∈ D ∨ x j = s j ∨ x j = u (before [] x j) :=
    path j (by simp; omega)
  by_cases free : a = s i ∨ a = u h
  · rw [ite_eq_left free] at size
    refine ⟨D, sub, size, fun j hj => ?_⟩
    by_cases eq : j = i
    · subst j
      exact Or.inr (by rwa [pref, xi])
    exact future j hj eq
  · rw [ite_eq_right free] at size
    obtain ⟨mem, pos⟩ := how.resolve_left free
    refine ⟨insert i D, Finset.insert_subset mem sub,
      (Finset.card_insert_le _ _).trans (by omega), fun j hj => ?_⟩
    by_cases eq : j = i
    · exact Or.inl (by simp [eq])
    exact (future j hj eq).imp_left (Finset.mem_insert_of_mem)

/-- A successful path with up to `k` paid edits is equivalent to the backward
test in that context. No online control is required by the resulting witness. -/
theorem play_iff_completes (u : List V → V) (s : Fin T → V) (g : List V → Bool)
    (C : Finset (Fin T)) (n : ℕ) (h : List V) (k : ℕ) (len : h.length + n = T) :
    Play u s g C n h k ↔ Completes u s g C h k := by
  classical
  induction n generalizing h k with
  | zero =>
    rw [Nat.add_zero] at len
    rw [Play, backward]
    constructor
    · intro ok
      let x : Fin T → V := fun i => h.get (Fin.cast len.symm i)
      have hx : List.ofFn x = h := by
        apply List.ext_getElem
        · simp [len]
        · intro i hi hj
          simp [x]
      refine ⟨x, by rw [hx, List.take_length], by rwa [hx], ∅, Finset.empty_subset _,
        Nat.zero_le _, fun i hi => ?_⟩
      omega
    · rintro ⟨x, ext, ok, _⟩
      have eq : List.ofFn x = h := by
        rw [List.take_of_length_le (by simp [len])] at ext
        exact ext
      rwa [← eq]
  | succ n ih =>
    have shorter (a : V) : (h ++ [a]).length + n = T := by simp; omega
    rw [Play, backward]
    constructor
    · rintro ⟨i, hi, keep | ⟨mem, pos, b, edit⟩ | free⟩
      · apply prepend u s g C h k i hi (s i) (Or.inl (Or.inl rfl))
        rw [ite_eq_left (Or.inl rfl)]
        exact (ih _ _ (shorter _)).mp keep
      · by_cases same : b = s i ∨ b = u h
        · apply prepend u s g C h k i hi b (Or.inl same)
          rw [ite_eq_left same]
          obtain ⟨x, ext, goal, D, sub, card, path⟩ := (ih _ _ (shorter _)).mp edit
          exact ⟨x, ext, goal, D, sub, card.trans (Nat.sub_le _ _), path⟩
        · apply prepend u s g C h k i hi b (Or.inr ⟨mem, pos⟩)
          rw [ite_eq_right same]
          exact (ih _ _ (shorter _)).mp edit
      · apply prepend u s g C h k i hi (u h) (Or.inl (Or.inr rfl))
        rw [ite_eq_left (Or.inr rfl)]
        exact (ih _ _ (shorter _)).mp free
    · rintro ⟨x, ext, goal, D, sub, card, path⟩
      let i : Fin T := ⟨h.length, by omega⟩
      have pref : before [] x i = h := by simpa [before, i] using ext
      have extend : (List.ofFn x).take (h ++ [x i]).length = h ++ [x i] :=
        (extends_step x i h rfl _).mpr ⟨pref, rfl⟩
      have next : Play u s g C n (h ++ [x i]) k := by
        apply (ih _ _ (shorter _)).mpr
        exact ⟨x, extend, goal, D, sub, card, fun j hj =>
          path j ((by simp : h.length ≤ (h ++ [x i]).length).trans hj)⟩
      refine ⟨i, rfl, ?_⟩
      rcases path i le_rfl with mem | keep | free
      · have pos := Finset.card_pos.mpr ⟨i, mem⟩
        refine Or.inr (Or.inl ⟨sub mem, pos.trans_le card, x i,
          (ih _ _ (shorter _)).mpr ⟨x, extend, goal, D.erase i,
          (Finset.erase_subset _ _).trans sub, ?_, ?_⟩⟩)
        · rw [Finset.card_erase_of_mem mem]
          omega
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          have ne : j ≠ i := fun e => by subst j; exact Nat.not_succ_le_self _ hj
          exact (path j (by omega)).imp_left fun hj' => Finset.mem_erase.mpr ⟨ne, hj'⟩
      · rw [keep] at next
        exact Or.inl next
      · rw [pref] at free
        rw [free] at next
        exact Or.inr (Or.inr next)

end WhichStep.Joint
