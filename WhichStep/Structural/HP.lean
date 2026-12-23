module

public import WhichStep.Structural.Model

/-! # Modified Halpern–Pearl causes and the table of reachable states -/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type}

/-- Only members of `C` are changed. Any other variable may be left alone or
held at its actual value. -/
def Budget (N : Model U κ W) (u : U) (C : κ → Prop) (d : Act W) : Prop :=
  ∀ k, C k ∨ d k = none ∨ d k = some (N.actual u k)

/-- Changing members of `C`, with other variables held at actual values where
that helps, can make the event `E` fail. -/
def Passes (N : Model U κ W) (u : U) (E : ((k : κ) → W k) → Prop) (C : κ → Prop) : Prop :=
  ∃ d, Budget N u C d ∧ ¬ E (N.solve u d)

/-- Condition AC2(aᵐ) as Halpern states it: every member of `C` is set, a set of
other variables is held at actual values, the rest run, and `E` fails. -/
def AC2 (N : Model U κ W) (u : U) (E : ((k : κ) → W k) → Prop) (C : κ → Prop) : Prop :=
  ∃ d : Act W, (∀ k, C k → ∃ v, d k = some v) ∧
    (∀ k, ¬ C k → d k = none ∨ d k = some (N.actual u k)) ∧ ¬ E (N.solve u d)

theorem ac2_iff_passes (N : Model U κ W) (u : U) (E : ((k : κ) → W k) → Prop)
    (C : κ → Prop) : AC2 N u E C ↔ Passes N u E C := by
  constructor
  · rintro ⟨d, _, h, e⟩
    exact ⟨d, fun k => (Classical.em (C k)).imp id (h k), e⟩
  · rintro ⟨d, h, e⟩
    let d' : Act W := fun k => if C k then some (N.solve u d k) else d k
    have same : N.solve u d' = N.solve u d := by
      funext k
      apply N.hold u d d' (fun _ => True) (fun _ _ _ _ => trivial) _ k trivial
      intro i _
      by_cases c : C i
      · right; simp [d', c]
      · left; simp [d', c]
    refine ⟨d', fun k hk => ⟨N.solve u d k, by simp [d', hk]⟩, fun k hk => ?_, same ▸ e⟩
    have := (h k).resolve_left hk
    simpa [d', hk] using this

/-- A modified Halpern–Pearl cause: the event happened, the group passes AC2,
and no smaller group does. -/
def HPCause (N : Model U κ W) (u : U) (E : ((k : κ) → W k) → Prop) (C : κ → Prop) : Prop :=
  E (N.actual u) ∧ AC2 N u E C ∧ ∀ D : κ → Prop, (∀ k, D k → C k) → AC2 N u E D → ∀ k, C k → D k

theorem budget_empty (N : Model U κ W) (u : U) {d : Act W}
    (h : Budget N u (fun _ => False) d) : N.solve u d = N.actual u := by
  funext k
  apply N.hold u (fun _ => none) d (fun _ => True) (fun _ _ _ _ => trivial) _ k trivial
  intro i _
  exact (h i).resolve_left id

theorem passes_empty (N : Model U κ W) (u : U) (E : ((k : κ) → W k) → Prop)
    (h : E (N.actual u)) : ¬ Passes N u E (fun _ => False) := by
  rintro ⟨d, b, e⟩
  exact e (budget_empty N u b ▸ h)

theorem passes_mono (N : Model U κ W) (u : U) (E : ((k : κ) → W k) → Prop)
    {C C' : κ → Prop} (h : ∀ k, C k → C' k) (p : Passes N u E C) : Passes N u E C' := by
  obtain ⟨d, b, e⟩ := p
  exact ⟨d, fun k => (b k).imp (h k) id, e⟩

end

section

variable {U ι κ : Type} {W : κ → Type}

/-- The old variables can be brought to the state `x` by changing only old
variables in `C` and holding any variables, old or new, at actual values. -/
def Reach (N : Model U κ W) (e : ι → κ) (u : U) (x : (i : ι) → W (e i))
    (C : ι → Prop) : Prop :=
  ∃ D, Budget N u (fun k => ∃ i, C i ∧ e i = k) D ∧ ∀ i, N.solve u D (e i) = x i

/-- For events about old variables, the reachable states decide every AC2 test. -/
theorem passes_iff_reach (N : Model U κ W) (e : ι → κ) (u : U)
    (E : ((i : ι) → W (e i)) → Prop) (C : ι → Prop) :
    Passes N u (fun w => E (fun i => w (e i))) (fun k => ∃ i, C i ∧ e i = k) ↔
      ∃ x, ¬ E x ∧ Reach N e u x C := by
  constructor
  · rintro ⟨d, b, h⟩; exact ⟨_, h, d, b, fun _ => rfl⟩
  · rintro ⟨x, h, d, b, q⟩
    refine ⟨d, b, ?_⟩
    have : (fun i => N.solve u d (e i)) = x := funext q
    show ¬ E (fun i => N.solve u d (e i))
    rw [this]; exact h

end

/-- The rules every table of reachable states obeys. `R u x C` is read as "state
`x` can be reached at context `u` by changing only members of `C`". -/
structure Legal {U ι : Type} {V : ι → Type} (M : Model U ι V)
    (R : U → ((i : ι) → V i) → (ι → Prop) → Prop) : Prop where
  /-- What the original model can reach stays reachable. -/
  base : ∀ u x C, Reach M (W := V) id u x C → R u x C
  /-- Permission to change more variables does no harm. -/
  up : ∀ u x C C', (∀ i, C i → C' i) → R u x C → R u x C'
  /-- The first variable that differs from its actual value was changed directly. -/
  first : ∀ u x C i, R u x C → x i ≠ M.actual u i →
    (∀ j, M.rank j < M.rank i → x j = M.actual u j) → C i
  /-- Keep the state before position `n` and pay for every later difference. -/
  cut : ∀ u x y C n, R u x C → (∀ i, M.rank i < n → y i = x i) →
    R u y (fun i => (M.rank i < n ∧ C i ∧ x i ≠ M.actual u i) ∨
      (n ≤ M.rank i ∧ y i ≠ M.actual u i))

section

variable {U ι κ : Type} {W : κ → Type}

/-- **The rules are necessary** in every refinement that keeps the old order. -/
theorem reach_legal {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))) (ref : Refines e N M)
    (total : ∀ i j, M.rank i = M.rank j → i = j)
    (order : ∀ i j, M.rank i < M.rank j → N.rank (e i) < N.rank (e j)) :
    Legal M (Reach N e) where
  base := by
    rintro u x C ⟨d, b, h⟩
    refine ⟨push e d, ?_, fun i => (ref u d _ (push_lifts inj d) i).trans (h i)⟩
    intro k
    by_cases t : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := t
      rw [push_old inj, ref.actual]
      exact (b i).imp (fun ⟨j, hj, q⟩ => ⟨j, hj, congrArg e q⟩) id
    · exact .inr (.inl (push_new d (fun i q => t ⟨i, q⟩)))
  up := by
    rintro u x C C' h ⟨d, b, q⟩
    exact ⟨d, fun k => (b k).imp (fun ⟨i, hi, r⟩ => ⟨i, h i hi, r⟩) id, q⟩
  first := by
    rintro u x C i ⟨D, b, q⟩ ne before
    refine Classical.byContradiction fun hc => ne ?_
    rw [← q i, ← ref.actual u i]
    apply N.hold u (fun _ => none) D (fun k => k = e i ∨ N.rank k < N.rank (e i))
    · rintro a c (rfl | h) l
      · exact .inr l
      · exact .inr (Nat.lt_trans l h)
    · intro k hk
      rcases b k with ⟨j, hj, rfl⟩ | h
      · have ji : j ≠ i := fun r => hc (r ▸ hj)
        have low : N.rank (e j) < N.rank (e i) :=
          hk.resolve_left (fun r => ji (inj _ _ r))
        have lt : M.rank j < M.rank i := by
          rcases Nat.lt_trichotomy (M.rank j) (M.rank i) with l | l | l
          · exact l
          · exact absurd (total _ _ l) ji
          · exact absurd (order _ _ l) (Nat.lt_asymm low)
        cases hd : D (e j) with
        | none => exact .inl rfl
        | some v =>
          right
          have := N.solve_set (u := u) hd
          rw [← this, q j, before j lt]
          exact congrArg some (ref.actual u j).symm
      · exact h
    · exact .inl rfl
  cut := by
    rintro u x y C n ⟨D, b, q⟩ same
    let P : κ → Prop := fun k => ∀ i, n ≤ M.rank i → N.rank k < N.rank (e i)
    let D' : Act W := fun k => if P k then D k
      else push e (fun i => if n ≤ M.rank i then some (y i) else none) k
    have early : ∀ i, M.rank i < n → P (e i) :=
      fun i hi j hj => order _ _ (Nat.lt_of_lt_of_le hi hj)
    have late : ∀ i, n ≤ M.rank i → ¬ P (e i) := fun i hi h => Nat.lt_irrefl _ (h i hi)
    have set : ∀ i, n ≤ M.rank i → D' (e i) = some (y i) := by
      intro i hi
      simp only [D', late i hi, ite_false]
      rw [push_old inj]; simp [hi]
    refine ⟨D', ?_, ?_⟩
    · intro k
      by_cases p : P k
      · have eq : D' k = D k := by simp [D', p]
        rw [eq]
        rcases b k with ⟨i, hi, rfl⟩ | h
        · have lt : M.rank i < n := by
            rcases Nat.lt_or_ge (M.rank i) n with l | l
            · exact l
            · exact absurd p (late i l)
          by_cases c : x i = M.actual u i
          · right
            cases hd : D (e i) with
            | none => exact .inl rfl
            | some v =>
              right
              have := N.solve_set (u := u) hd
              rw [← this, q i, c]
              exact congrArg some (ref.actual u i).symm
          · exact .inl ⟨i, .inl ⟨lt, hi, c⟩, rfl⟩
        · exact .inr h
      · by_cases t : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := t
          have ge : n ≤ M.rank i := Nat.le_of_not_lt fun l => p (early i l)
          rw [set i ge]
          by_cases c : y i = M.actual u i
          · right; right; rw [c, ref.actual u i]
          · exact .inl ⟨i, .inr ⟨ge, c⟩, rfl⟩
        · right; left
          simp only [D', p, ite_false]
          exact push_new _ (fun i r => t ⟨i, r⟩)
    · intro i
      rcases Nat.lt_or_ge (M.rank i) n with l | l
      · rw [same i l, ← q i]
        apply N.hold u D D' P
        · intro a c h r j hj; exact Nat.lt_trans r (h j hj)
        · intro k hk; left; simp [D', hk]
        · exact early i l
      · exact N.solve_set (set i l)

end

end WhichStep.Structural
