module

public import WhichStep.Structural.Construct
public import WhichStep.Structural.Invariance

/-! # How far refinements can move modified Halpern–Pearl verdicts -/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type}

/-- **Realization.** One refinement realizes a chosen legal table at every context,
keeps the old order, and gives no reason to change a new variable. -/
theorem realize (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m)
    {R : U → ((i : ι) → V i) → (ι → Prop) → Prop} (legal : Legal M R) :
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
      (∀ i j, M.rank i < M.rank j → N.rank (.inl i) < N.rank (.inl j)) ∧
      (∀ u x C, Reach N (Sum.inl (α := ι)) u x C ↔ R u x C) ∧
      ∀ u (C : ι ⊕ ν → Prop) D, Budget N u C D →
        ∃ D', Budget N u (fun k => ∃ i, C (.inl i) ∧ Sum.inl i = k) D' ∧
          ∀ i, N.solve u D' (.inl i) = N.solve u D (.inl i) := by
  refine ⟨Bits V, fun _ => Bool, refined M R, refined_refines M R, ?_, ?_, ?_⟩
  · intro i j l
    show 2 * M.rank i + 1 < 2 * M.rank j + 1
    omega
  · intro u x C
    exact ⟨reach_sound u legal total bound, reach_complete u legal total bound⟩
  · exact fun u C D b => new_idle M R u C D b

/-- **Classification.** Fix a model whose variables are totally ordered. The tables
of reachable old states that occur in order-preserving refinements are exactly
the legal ones. One refinement realizes a chosen legal table at every context. -/
theorem classification (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m)
    (R : U → ((i : ι) → V i) → (ι → Prop) → Prop) :
    Legal M R ↔ ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
      (∀ i j, M.rank i < M.rank j → N.rank (.inl i) < N.rank (.inl j)) ∧
      ∀ u x C, Reach N (Sum.inl (α := ι)) u x C ↔ R u x C := by
  constructor
  · intro legal
    obtain ⟨ν, V', N, ref, order, eq, _⟩ := realize M total bound legal
    exact ⟨ν, V', N, ref, order, eq⟩
  · rintro ⟨ν, V', N, ref, order, eq⟩
    have h := reach_legal (W := Sum.elim V V') (e := Sum.inl (α := ι)) inl_inj N M ref total order
    have : Reach N (Sum.inl (α := ι)) = R := by
      funext u x C; exact propext (eq u x C)
    exact this ▸ h

/-- The event that `y` keeps its actual value. -/
def Keeps (M : Model U ι V) (u : U) (y : ι) (x : (i : ι) → V i) : Prop :=
  x y = M.actual u y

/-- Only variables before `y` matter to whether a group without `y` passes. -/
theorem passes_before (M : Model U ι V) (u : U) (y : ι) {C : ι → Prop} (hy : ¬ C y)
    {d : Act V} (b : Budget M u C d) (h : M.solve u d y ≠ M.actual u y) :
    Passes M u (Keeps M u y)
      (fun k => C k ∧ M.solve u d k ≠ M.actual u k ∧ M.rank k < M.rank y) := by
  have free : d y = none := by
    rcases b y with c | c | c
    · exact absurd c hy
    · exact c
    · exact absurd (Model.solve_set _ c) h
  refine ⟨fun k => if M.rank k < M.rank y then d k else none, ?_, ?_⟩
  · intro k
    by_cases l : M.rank k < M.rank y
    · simp only [l, ite_true]
      rcases b k with c | c
      · by_cases a : M.solve u d k = M.actual u k
        · right
          cases hd : d k with
          | none => exact .inl rfl
          | some v => right; rw [← a, Model.solve_set _ hd]
        · exact .inl ⟨c, a, trivial⟩
      · exact .inr c
    · exact .inr (.inl (by simp [l]))
  · have : M.solve u (fun k => if M.rank k < M.rank y then d k else none) y = M.solve u d y := by
      apply M.hold u d _ (fun k => k = y ∨ M.rank k < M.rank y)
      · rintro i j (rfl | h) l
        · exact .inr l
        · exact .inr (Nat.lt_trans l h)
      · rintro k (rfl | l)
        · left; simp [free]
        · left; simp [l]
      · exact .inl rfl
    show ¬ (M.solve u _ y = M.actual u y)
    rw [this]; exact h

/-- Candidate groups of old variables, seen inside a refinement. -/
abbrev old {ν : Type} (C : ι → Prop) : ι ⊕ ν → Prop := fun k => ∃ i, C i ∧ Sum.inl i = k

/-- A choice, for every context and outcome, of which groups are to pass. -/
structure Choice (M : Model U ι V) (F : U → ι → (ι → Prop) → Prop) : Prop where
  /-- Every group that passes in the original model is included. -/
  keep : ∀ u y C, ¬ C y → Passes M u (Keeps M u y) C → F u y C
  /-- Larger groups are included. -/
  up : ∀ u y C C', (∀ i, C i → C' i) → F u y C → F u y C'
  /-- Only members before the outcome count. -/
  before : ∀ u y C, F u y C → F u y (fun i => C i ∧ M.rank i < M.rank y)
  /-- The empty group is excluded. -/
  empty : ∀ u y, ¬ F u y (fun _ => False)

/-- **Total freedom for single outcomes.** Choose, for every context and every
outcome at once, any family of groups that contains the groups passing in the
original model, is closed under enlargement and excludes the empty group. One
refinement makes exactly those groups pass. Candidate groups may contain new
variables, which never matter. -/
theorem freedom (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m) (two : ∀ i (v : V i), ∃ w, w ≠ v)
    (F : U → ι → (ι → Prop) → Prop) (ch : Choice M F) :
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ u y (G : ι ⊕ ν → Prop), ¬ G (.inl y) →
        (Passes N u (Keeps N u (.inl y)) G ↔ F u y (fun i => G (.inl i))) := by
  let R : U → ((i : ι) → V i) → (ι → Prop) → Prop := fun u x C =>
    ∀ i, x i ≠ M.actual u i → C i ∨
      F u i (fun k => C k ∧ x k ≠ M.actual u k ∧ M.rank k < M.rank i)
  have legal : Legal M R := by
    constructor
    · rintro u x C ⟨d, b, q⟩ i ne
      refine (Classical.em (C i)).imp id fun hc => ?_
      have b' : Budget M u C d := fun k => (b k).imp (fun ⟨j, hj, r⟩ => r ▸ hj) id
      have p := passes_before M u i hc b' (by rw [show M.solve u d i = x i from q i]; exact ne)
      have eq : (fun k => C k ∧ M.solve u d k ≠ M.actual u k ∧ M.rank k < M.rank i) =
          fun k => C k ∧ x k ≠ M.actual u k ∧ M.rank k < M.rank i := by
        funext k; rw [show M.solve u d k = x k from q k]
      exact ch.keep u i _ (fun h => Nat.lt_irrefl _ h.2.2) (eq ▸ p)
    · intro u x C C' h r i ne
      exact (r i ne).imp (h i) (ch.up u i _ _ (fun k hk => ⟨h k hk.1, hk.2⟩))
    · intro u x C i r ne before
      refine (r i ne).resolve_right fun f => ch.empty u i ?_
      exact ch.up u i _ _ (fun k hk => hk.2.1 (before k hk.2.2)) f
    · intro u x y C n r same i ne
      by_cases l : M.rank i < n
      · have ne' : x i ≠ M.actual u i := same i l ▸ ne
        rcases r i ne' with c | f
        · exact .inl (.inl ⟨l, c, ne'⟩)
        · right
          refine ch.up u i _ _ ?_ f
          intro k hk
          have lk : M.rank k < n := Nat.lt_trans hk.2.2 l
          exact ⟨.inl ⟨lk, hk.1, hk.2.1⟩, by rw [same k lk]; exact hk.2.1, hk.2.2⟩
      · exact .inl (.inr ⟨Nat.le_of_not_lt l, ne⟩)
  obtain ⟨ν, V', N, ref, _, eq, idle⟩ := realize M total bound legal
  refine ⟨ν, V', N, ref, fun u y G hyG => ?_⟩
  let C : ι → Prop := fun i => G (.inl i)
  have hy : ¬ C y := hyG
  have drop : Passes N u (Keeps N u (.inl y)) G ↔
      Passes N u (Keeps N u (.inl y)) (old C) := by
    constructor
    · rintro ⟨D, b, h⟩
      obtain ⟨D', b', q⟩ := idle u G D b
      refine ⟨D', b', ?_⟩
      show ¬ (N.solve u D' (.inl y) = _)
      rw [q y]; exact h
    · exact passes_mono N u _ (fun k ⟨i, hi, r⟩ => r ▸ hi)
  rw [drop]
  have link := passes_iff_reach (W := Sum.elim V V') N (Sum.inl (α := ι)) u
    (Keeps M u y) C
  have act : N.actual u (.inl y) = M.actual u y := ref.actual u y
  have same : (Passes N u (Keeps N u (.inl y)) (old C)) ↔
      Passes N u (fun w => Keeps M u y (fun i => w (.inl i))) (old C) := by
    have : (Keeps N u (.inl y)) = (fun w => Keeps M u y (fun i => w (.inl i))) := by
      funext w
      show (w (.inl y) = N.actual u (.inl y)) = (w (.inl y) = M.actual u y)
      rw [act]
    rw [this]
  rw [same]
  refine link.trans ⟨?_, ?_⟩
  · rintro ⟨x, ne, r⟩
    exact ch.up u y _ _ (fun k hk => hk.1) (((eq u x C).mp r y ne).resolve_left hy)
  · intro f
    let x : (i : ι) → V i := fun i =>
      if C i ∨ i = y then (two i (M.actual u i)).choose else M.actual u i
    have off : ∀ i, (C i ∨ i = y) → x i ≠ M.actual u i := by
      intro i hi
      have : x i = (two i (M.actual u i)).choose := by simp only [x]; rw [ite_eq_left hi]
      rw [this]; exact (two i (M.actual u i)).choose_spec
    refine ⟨x, off y (.inr rfl), (eq u x C).mpr ?_⟩
    intro i ne
    by_cases c : C i
    · exact .inl c
    · have : i = y := by
        refine Classical.byContradiction fun n => ne ?_
        simp only [x]
        exact ite_eq_right (fun h => h.elim c n)
      subst this
      right
      exact ch.up u i _ _ (fun k hk => ⟨hk.1, off k (.inl hk.1), hk.2⟩) (ch.before u i C f)

/-- Refining never destroys a passing group. -/
theorem passes_persists {κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W) (M : Model U ι (fun i => W (e i)))
    (ref : Refines e N M) (u : U) (y : ι) (C : ι → Prop)
    (p : Passes M u (Keeps M u y) C) :
    Passes N u (Keeps N u (e y)) (fun k => ∃ i, C i ∧ e i = k) := by
  obtain ⟨d, b, h⟩ := p
  refine ⟨push e d, ?_, ?_⟩
  · intro k
    by_cases t : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := t
      rw [push_old inj, ref.actual]
      exact (b i).imp (fun hi => ⟨i, hi, rfl⟩) id
    · exact .inr (.inl (push_new d (fun i q => t ⟨i, q⟩)))
  · show ¬ (N.solve u (push e d) (e y) = N.actual u (e y))
    rw [ref u d _ (push_lifts inj d) y, ref.actual]
    exact h

/-- A passing group of old variables contains a minimal one. -/
theorem minimal_inside {κ : Type} {W : κ → Type} {e : ι → κ}
    (N : Model U κ W) (r : ι → Nat)
    (total : ∀ i j, r i = r j → i = j) {m : Nat} (bound : ∀ i, r i < m) (u : U)
    (E : ((k : κ) → W k) → Prop) (hE : E (N.actual u)) (A : ι → Prop)
    (p : Passes N u E (fun k => ∃ i, A i ∧ e i = k)) :
    ∃ C : ι → Prop, (∀ i, C i → A i) ∧ HPCause N u E (fun k => ∃ i, C i ∧ e i = k) := by
  let im : (ι → Prop) → κ → Prop := fun C k => ∃ i, C i ∧ e i = k
  have greedy : ∀ n, ∃ C : ι → Prop, (∀ i, C i → A i) ∧ Passes N u E (im C) ∧
      ∀ i, C i → r i < n → ¬ Passes N u E (im (fun j => C j ∧ j ≠ i)) := by
    intro n
    induction n with
    | zero => exact ⟨A, fun _ h => h, p, fun i _ l => absurd l (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨C, sub, pass, crit⟩ := ih
      by_cases ex : ∃ j, r j = n ∧ C j ∧ Passes N u E (im (fun k => C k ∧ k ≠ j))
      · obtain ⟨j, _, _, q⟩ := ex
        refine ⟨fun k => C k ∧ k ≠ j, fun i h => sub i h.1, q, ?_⟩
        intro i hi l pi
        have li : r i < n := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
          · exact l
          · exact absurd (total i j (l.trans (by assumption : r j = n).symm)) hi.2
        exact crit i hi.1 li
          (passes_mono N u E (fun k ⟨t, ht, q⟩ => ⟨t, ⟨ht.1.1, ht.2⟩, q⟩) pi)
      · refine ⟨C, sub, pass, ?_⟩
        intro i hi l pi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
        · exact crit i hi l pi
        · exact ex ⟨i, l, hi, pi⟩
  obtain ⟨C, sub, pass, crit⟩ := greedy m
  refine ⟨C, sub, hE, (ac2_iff_passes N u E _).mpr pass, ?_⟩
  rintro D hD q k ⟨i, hi, rfl⟩
  refine Classical.byContradiction fun n => crit i hi (bound i) ?_
  refine passes_mono N u E ?_ ((ac2_iff_passes N u E _).mp q)
  intro k hk
  obtain ⟨j, hj, r⟩ := hD k hk
  exact ⟨j, ⟨hj, fun t => n (by rw [← t, r]; exact hk)⟩, r⟩

/-- `A` is **cleared** of `y` in `N` when no minimal cause of `y`, with new variables
allowed as members, contains a member of `A`. -/
def Cleared {ν : Type} {V' : ν → Type} (N : Model U (ι ⊕ ν) (Sum.elim V V')) (u : U)
    (y : ι) (A : ι → Prop) : Prop :=
  ∀ G : ι ⊕ ν → Prop, ¬ G (.inl y) → HPCause N u (Keeps N u (.inl y)) G →
    ∀ i, A i → ¬ G (.inl i)

/-- **Who can be cleared.** Some refinement clears the whole group `A` exactly when
no change confined to `A`, with other variables held at actual values where that
helps, would have changed the outcome in the original model. -/
theorem clearance (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m) (two : ∀ i (v : V i), ∃ w, w ≠ v)
    (u : U) (y : ι) (A : ι → Prop) (hA : ¬ A y) :
    (∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧ Cleared N u y A) ↔
      ¬ Passes M u (Keeps M u y) A := by
  constructor
  · rintro ⟨ν, V', N, ref, clear⟩ p
    have q := passes_persists (W := Sum.elim V V') (e := Sum.inl (α := ι)) inl_inj N M ref u y A p
    obtain ⟨C, sub, cause⟩ := minimal_inside (W := Sum.elim V V') (e := Sum.inl (α := ι))
      N M.rank total bound u (Keeps N u (.inl y)) rfl A q
    have hy : ¬ old C (Sum.inl y : ι ⊕ ν) := fun ⟨i, hi, r⟩ => hA (Sum.inl.inj r ▸ sub i hi)
    have none_ : ∀ i, ¬ C i := fun i hi => clear _ hy cause i (sub i hi) ⟨i, hi, rfl⟩
    refine passes_empty N u (Keeps N u (.inl y)) rfl
      (passes_mono N u _ ?_ ((ac2_iff_passes N u _ _).mp cause.2.1))
    rintro k ⟨i, hi, _⟩
    exact none_ i hi
  · intro no
    let F : U → ι → (ι → Prop) → Prop := fun v z C =>
      (∃ C₀ : ι → Prop, (∀ i, C₀ i → C i ∧ M.rank i < M.rank z) ∧
        Passes M v (Keeps M v z) C₀) ∨
        ∃ i, C i ∧ M.rank i < M.rank z ∧ ¬ A i
    have ch : Choice M F := by
      constructor
      · rintro v z C hz ⟨d, b, h⟩
        left
        exact ⟨_, fun i hi => ⟨hi.1, hi.2.2⟩, passes_before M v z hz b h⟩
      · rintro v z C C' h (⟨C₀, s, p⟩ | ⟨i, hi, r⟩)
        · exact .inl ⟨C₀, fun i hi => ⟨h i (s i hi).1, (s i hi).2⟩, p⟩
        · exact .inr ⟨i, h i hi, r⟩
      · rintro v z C (⟨C₀, s, p⟩ | ⟨i, hi, l, r⟩)
        · exact .inl ⟨C₀, fun i hi => ⟨s i hi, (s i hi).2⟩, p⟩
        · exact .inr ⟨i, ⟨hi, l⟩, l, r⟩
      · rintro v z (⟨C₀, s, p⟩ | ⟨i, hi, _⟩)
        · exact passes_empty M v (Keeps M v z) rfl
            (passes_mono M v _ (fun i hi => (s i hi).1) p)
        · exact hi
    obtain ⟨ν, V', N, ref, eq⟩ := freedom M total bound two F ch
    refine ⟨ν, V', N, ref, ?_⟩
    rintro G hy ⟨_, p, least⟩ a hAa ha
    -- an outsider before `y` that belongs to `G` would be a smaller cause
    have key : ∀ i, G (.inl i) → M.rank i < M.rank y → A i := by
      intro i hi l
      refine Classical.byContradiction fun hn => ?_
      have iy : ¬ (fun k : ι ⊕ ν => k = .inl i) (.inl y) := fun h => hy (h ▸ hi)
      have one := (eq u y (fun k => k = .inl i) iy).mpr (.inr ⟨i, rfl, l, hn⟩)
      have := least (fun k => k = .inl i) (fun k hk => hk ▸ hi)
        ((ac2_iff_passes N u _ _).mpr one) (.inl a) ha
      exact hn (Sum.inl.inj this ▸ hAa)
    rcases (eq u y G hy).mp ((ac2_iff_passes N u _ _).mp p) with ⟨C₀, s, q⟩ | ⟨i, hi, l, r⟩
    · exact no (passes_mono M u _ (fun i hi => key i (s i hi).1 (s i hi).2) q)
    · exact r (key i hi l)

end

/-! ## Each pair of the three requirements can be met -/

/-- Being a member of some modified Halpern–Pearl cause, as a rule for single
variables. -/
def PartOfCause (U : Type) : Rule U Prop := fun _ _ N u S y =>
  ∃ C, ¬ C y ∧ HPCause N u (Keeps N u y) C ∧ ∀ k, S k → C k

theorem partOfCause_spares {U : Type} : SparesBystanders False (PartOfCause U) := by
  intro κ W N u x y ne by_
  apply eq_false
  rintro ⟨C, hy, ⟨_, p, least⟩, sub⟩
  obtain ⟨d, b, h⟩ := (ac2_iff_passes N u _ _).mp p
  have p' : Passes N u (Keeps N u y) (fun k => C k ∧ k ≠ x) := by
    refine ⟨fun k => if k = x then none else d k, ?_, ?_⟩
    · intro k
      by_cases q : k = x
      · right; left; simp [q]
      · simp only [q, ite_false]
        exact (b k).imp (fun c => ⟨c, q⟩) id
    · show ¬ (N.solve u _ y = _)
      rw [by_ _ d (fun k q => by simp [q])]
      exact h
  exact (least _ (fun _ h => h.1) ((ac2_iff_passes N u _ _).mpr p') x (sub x rfl)).2 rfl

theorem lamp_actual {U : Type} (u : U) (s : Lamp) : (lamp (U := U)).actual u s = true := by
  have base : ∀ t, t ≠ Lamp.lit → (lamp (U := U)).actual u t = true := by
    intro t ht
    unfold Model.actual
    rw [Model.solve_free _ rfl]
    cases t with
    | a => rfl
    | b => rfl
    | lit => exact absurd rfl ht
  cases s with
  | a => exact base _ (by decide)
  | b => exact base _ (by decide)
  | lit =>
    unfold Model.actual
    rw [Model.solve_free _ rfl]
    show ((lamp (U := U)).actual u .a || (lamp (U := U)).actual u .b) = true
    rw [base .a (by decide)]; rfl

theorem lamp_lit {U : Type} (u : U) {d : Act (fun _ : Lamp => Bool)} (h : d .lit = none) :
    (lamp (U := U)).solve u d .lit =
      ((lamp (U := U)).solve u d .a || (lamp (U := U)).solve u d .b) := by
  rw [Model.solve_free _ h]; rfl

theorem partOfCause_blames {U : Type} (u : U) :
    PartOfCause U _ _ lamp u (fun k => k = Lamp.a) .lit := by
  refine ⟨fun k => k ≠ .lit, fun h => h rfl, ⟨rfl, ?_, ?_⟩, fun k hk => by rw [hk]; decide⟩
  · refine ⟨fun k => if k = .lit then none else some false, ?_, ?_, ?_⟩
    · intro k hk; exact ⟨false, by simp [hk]⟩
    · intro k hk; left; simp [Classical.not_not.mp hk]
    · show ¬ ((lamp (U := U)).solve u _ .lit = (lamp (U := U)).actual u .lit)
      rw [lamp_lit u (by simp), Model.solve_set _ (show _ = some false by simp),
        Model.solve_set _ (show _ = some false by simp), lamp_actual]
      simp
  · intro D sub p k hk
    refine Classical.byContradiction fun hD => ?_
    obtain ⟨d, b, h⟩ := (ac2_iff_passes _ u _ _).mp p
    apply h
    show (lamp (U := U)).solve u d .lit = (lamp (U := U)).actual u .lit
    rw [lamp_actual]
    have free : ∀ j, ¬ D j → (lamp (U := U)).solve u d j = true ∨ d j = none := by
      intro j hj
      rcases (b j).resolve_left hj with q | q
      · exact .inr q
      · left; rw [Model.solve_set _ q, lamp_actual]
    rcases free .lit (fun q => sub _ q rfl) with q | q
    · exact q
    · rw [lamp_lit u q]
      have on : (lamp (U := U)).solve u d k = true := by
        rcases free k hD with r | r
        · exact r
        · rw [Model.solve_free _ r]
          cases k with
          | a => rfl
          | b => rfl
          | lit => exact absurd rfl hk
      cases k with
      | a => rw [on]; rfl
      | b => rw [on]; simp
      | lit => exact absurd rfl hk

/-- **The trilemma is tight.** But-for is stable and spares bystanders. Membership
in a Halpern–Pearl cause spares bystanders and blames a switch. Blaming
everything is stable and blames a switch. -/
theorem tight {U : Type} (u : U) :
    (Stable (U := U) (fun _ _ N u C y => CanChange N u C y) ∧
      SparesBystanders False (fun (κ : Type) (W : κ → Type) (N : Model U κ W) u C y =>
        CanChange N u C y)) ∧
    (SparesBystanders False (PartOfCause U) ∧
      PartOfCause U _ _ lamp u (fun k => k = Lamp.a) .lit) ∧
    (Stable (U := U) (fun _ _ _ _ _ _ => True) ∧
      (fun (κ : Type) (W : κ → Type) (_ : Model U κ W) (_ : U) (_ : κ → Prop) (_ : κ) => True)
        _ _ lamp u (fun k => k = Lamp.a) .lit) := by
  refine ⟨⟨canChange_stable, ?_⟩, ⟨partOfCause_spares, partOfCause_blames u⟩, ⟨?_, trivial⟩⟩
  · intro κ W N u x y _ by_
    apply eq_false
    rintro ⟨d, off, h⟩
    exact h (by_ d (fun _ => none) (fun k hk => off k hk))
  · intro _ _ _ _ _ _ _ _ _ _ _; rfl

end WhichStep.Structural
