module

public import WhichStep.Structural.Rock

/-! # Local dependence, and how much detail a definition can ignore

Some theories follow a change arrow by arrow: each arrow carries either the
changed value or the actual value of its source. Gallow's causal networks are of
this kind. The first part shows that such theories never blame a bystander on
its own. The second part shows that ignoring two harmless-looking kinds of
variables is already too much for a rule that blames Suzy.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U : Type}

section

variable {κ : Type} {W : κ → Type}

/-- The values `k` can take when changes to `x` travel along any choice of
arrows. The variable `x` may take any value. Every variable may take the value
its equation gives when each input takes some possible value, chosen separately
for each reader. -/
inductive Possible (N : Model U κ W) (u : U) (x : κ) : (k : κ) → W k → Prop
  | self (v : W x) : Possible N u x x v
  | step (k : κ) (a : (j : κ) → N.rank j < N.rank k → W j)
      (h : ∀ j hj, Possible N u x j (a j hj)) : Possible N u x k (N.eqn u k a)

theorem actual_eqn (N : Model U κ W) (u : U) (k : κ) :
    N.actual u k = N.eqn u k (fun j _ => N.actual u j) :=
  N.solve_free rfl

/-- The actual value is always possible. -/
theorem possible_actual (N : Model U κ W) (u : U) (x : κ) :
    ∀ k, Possible N u x k (N.actual u k) := by
  have key : ∀ r k, N.rank k = r → Possible N u x k (N.actual u k) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hk
      rw [actual_eqn]
      exact .step k _ (fun j hj => ih _ (hk ▸ hj) j rfl)
  exact fun k => key _ k rfl

theorem Possible.inputs {N : Model U κ W} {u : U} {x k : κ} {w : W k}
    (h : Possible N u x k w) (ne : k ≠ x) :
    ∃ a : (j : κ) → N.rank j < N.rank k → W j,
      (∀ j hj, Possible N u x j (a j hj)) ∧ w = N.eqn u k a := by
  cases h with
  | self v => exact absurd rfl ne
  | step _ a h => exact ⟨a, h, rfl⟩

/-- Replace the settings below `v` by `b` and leave `v` free. If `v` was set to
the value its equation gives at `b`, nothing changes. -/
theorem release (N : Model U κ W) (u : U) (d : Act W) (v : κ)
    (b : (j : κ) → N.rank j < N.rank v → W j) (hv : d v = some (N.eqn u v b)) :
    ∀ i, N.solve u (fun k => if h : N.rank k < N.rank v then some (b k h) else d k) i =
      N.solve u (fun k => if h : N.rank k < N.rank v then some (b k h)
        else if k = v then none else d k) i := by
  intro i
  apply N.hold u _ _ (fun _ => True) (fun _ _ _ _ => trivial) _ i trivial
  intro k _
  by_cases l : N.rank k < N.rank v
  · left; simp only [l, dite_true]
  · by_cases q : k = v
    · subst q
      right
      simp only [Nat.lt_irrefl, dite_false]
      rw [hv, N.solve_free (by simp)]
      congr 2
      funext j hj
      exact (N.solve_set (by simp only [hj, dite_true])).symm
    · left; simp only [l, q, dite_false, ite_false]

/-- Two interventions that set the variables below rank `r` to possible values,
and agree on all others except perhaps `x`, have the same effect on `y`. -/
theorem bystander_level {N : Model U κ W} {u : U} {x y : κ}
    (inj : ∀ i j, N.rank i = N.rank j → i = j) (hb : Bystander N u x y) :
    ∀ r, r ≤ N.rank y → ∀ d d' : Act W,
      (∀ k, k ≠ x → r ≤ N.rank k → d k = d' k) →
      (∀ k, k ≠ x → N.rank k < r → (∃ v, d k = some v ∧ Possible N u x k v) ∧
        ∃ v, d' k = some v ∧ Possible N u x k v) →
      N.solve u d y = N.solve u d' y := by
  intro r
  induction r with
  | zero => exact fun _ d d' same _ => hb d d' (fun k hk => same k hk (Nat.zero_le _))
  | succ r ih =>
    intro hr d d' same low
    have hr' : r ≤ N.rank y := Nat.le_of_succ_le hr
    by_cases t : ∃ v, v ≠ x ∧ N.rank v = r
    · obtain ⟨v, vx, rv⟩ := t
      obtain ⟨⟨p, hp, sp⟩, ⟨p', hp', sp'⟩⟩ := low v vx (rv ▸ Nat.lt_succ_self _)
      obtain ⟨b, hb1, e1⟩ := sp.inputs vx
      obtain ⟨b', hb1', e1'⟩ := sp'.inputs vx
      have above : ∀ k, k ≠ v → ¬ N.rank k < N.rank v → r + 1 ≤ N.rank k := by
        intro k q l
        have : N.rank k ≠ N.rank v := fun h => q (inj _ _ h)
        omega
      have one : N.solve u d y = N.solve u
          (fun k => if h : N.rank k < N.rank v then some (b k h) else d k) y := by
        apply ih hr'
        · intro k _ l
          have : ¬ N.rank k < N.rank v := by omega
          simp only [this, dite_false]
        · intro k kx l
          refine ⟨(low k kx (Nat.lt_succ_of_lt l)).1, b k (rv ▸ l), ?_, hb1 _ _⟩
          have : N.rank k < N.rank v := rv ▸ l
          simp only [this, dite_true]
      have one' : N.solve u d' y = N.solve u
          (fun k => if h : N.rank k < N.rank v then some (b' k h) else d' k) y := by
        apply ih hr'
        · intro k _ l
          have : ¬ N.rank k < N.rank v := by omega
          simp only [this, dite_false]
        · intro k kx l
          refine ⟨(low k kx (Nat.lt_succ_of_lt l)).2, b' k (rv ▸ l), ?_, hb1' _ _⟩
          have : N.rank k < N.rank v := rv ▸ l
          simp only [this, dite_true]
      rw [one, one', release N u d v b (e1 ▸ hp), release N u d' v b' (e1' ▸ hp')]
      apply ih hr'
      · intro k kx l
        have nl : ¬ N.rank k < N.rank v := by omega
        by_cases q : k = v
        · simp only [q, dite_false, ite_true, Nat.lt_irrefl]
        · simp only [nl, q, dite_false, ite_false]
          exact same k kx (above k q nl)
      · intro k kx l
        have l' : N.rank k < N.rank v := rv ▸ l
        exact ⟨⟨b k l', by simp only [l', dite_true], hb1 _ _⟩,
          ⟨b' k l', by simp only [l', dite_true], hb1' _ _⟩⟩
    · apply ih hr' d d'
      · intro k kx l
        have : N.rank k ≠ r := fun h => t ⟨k, kx, h⟩
        exact same k kx (by omega)
      · exact fun k kx l => low k kx (Nat.lt_succ_of_lt l)

/-- **A bystander stays invisible arrow by arrow.** Let changes to `x` reach each
input of each variable, or not, independently. If `x` is a bystander for `y`,
the value of `y` is still the actual one. -/
theorem bystander_possible {N : Model U κ W} {u : U} {x y : κ}
    (inj : ∀ i j, N.rank i = N.rank j → i = j) (ne : x ≠ y) (hb : Bystander N u x y)
    {w : W y} (h : Possible N u x y w) : w = N.actual u y := by
  obtain ⟨b, hb1, e⟩ := h.inputs (Ne.symm ne)
  have key := bystander_level inj hb (N.rank y) (Nat.le_refl _)
    (fun k => if h : N.rank k < N.rank y then some (b k h) else none)
    (fun k => if N.rank k < N.rank y then some (N.actual u k) else none)
    (fun k _ l => by
      have : ¬ N.rank k < N.rank y := by omega
      simp only [this, dite_false, ite_false])
    (fun k _ l => ⟨⟨b k l, by simp only [l, dite_true], hb1 _ _⟩,
      ⟨N.actual u k, by simp only [l, ite_true], possible_actual N u x k⟩⟩)
  rw [N.solve_free (by simp), N.solve_free (by simp)] at key
  rw [e, actual_eqn]
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1; funext j hj; exact (N.solve_set (by simp only [hj, dite_true])).symm
  · congr 1; funext j hj; exact N.solve_set (by simp only [hj, ite_true])

/-- Conditions (a) and (b) of Gallow's causal networks from a single variable
`x` to `y`. `n j k` says that `j` is a network parent of `k`, and `c` assigns the
contrasts. A variable's contrast is what its equation gives when its network
parents take their contrasts and its other inputs take their actual values. -/
structure Network (N : Model U κ W) (u : U) (x y : κ)
    (n : κ → κ → Prop) (c : (k : κ) → W k) : Prop where
  down : ∀ j k, n j k → N.rank j < N.rank k
  start : ∀ j k, n j k → j = x ∨ ∃ i, n i j
  arrives : ∃ j, n j y
  contrast : ∀ k, (∃ j, n j k) →
    c k = N.eqn u k (fun j _ => if n j k then c j else N.actual u j)
  differs : c y ≠ N.actual u y

/-- **Theories built on causal networks spare bystanders**, whatever they ask of a
network beyond these conditions. -/
theorem no_network {N : Model U κ W} {u : U} {x y : κ}
    (inj : ∀ i j, N.rank i = N.rank j → i = j) (ne : x ≠ y) (hb : Bystander N u x y)
    (n : κ → κ → Prop) (c : (k : κ) → W k) : ¬ Network N u x y n c := by
  intro h
  have key : ∀ r k, N.rank k = r → (k = x ∨ ∃ j, n j k) → Possible N u x k (c k) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hk hn
      by_cases q : k = x
      · subst q; exact .self _
      · rw [h.contrast k (hn.resolve_left q)]
        refine .step k _ (fun j hj => ?_)
        by_cases m : n j k
        · simp only [m, ite_true]; exact ih _ (hk ▸ hj) j rfl (h.start j k m)
        · simp only [m, ite_false]; exact possible_actual N u x j
  exact h.differs (bystander_possible inj ne hb (key _ y rfl (.inr h.arrives)))

/-! ## Ignoring only some variables -/

/-- The equation of `k` depends on `j`. -/
def Reads (N : Model U κ W) (u : U) (k j : κ) : Prop :=
  ∃ a a' : (i : κ) → N.rank i < N.rank k → W i,
    (∀ i h, i ≠ j → a i h = a' i h) ∧ N.eqn u k a ≠ N.eqn u k a'

/-- `v` has no inputs: its value is given by the context. -/
def Input (N : Model U κ W) (u : U) (v : κ) : Prop := ∀ j, ¬ Reads N u v j

/-- `v` has exactly one input and exactly one reader. -/
def InLine (N : Model U κ W) (u : U) (v : κ) : Prop :=
  ∃ p c, (∀ j, Reads N u v j ↔ j = p) ∧ ∀ k, Reads N u k v ↔ k = c

end

/-- The verdicts of `Δ` do not change when a variable of kind `S` is substituted out. -/
def Ignores {β : Type} (Δ : Rule U β)
    (S : ∀ {κ : Type} {W : κ → Type}, Model U κ W → U → κ → Prop) : Prop :=
  ∀ (ι κ : Type) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))), Refines e N M →
    ∀ (u : U) (v : κ), S N u v → (∀ k, (∃ i, e i = k) ↔ k ≠ v) →
    ∀ (C : ι → Prop) (y : ι), Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) = Δ ι _ M u C y

/-- The story without Billy's throw. -/
inductive Rock₁ | suzy | suzyHits | billyHits | shatters
  deriving DecidableEq

/-- The story without either of Billy's variables. -/
inductive Rock₂ | suzy | suzyHits | shatters
  deriving DecidableEq

def Rock₁.old : Rock₁ → Rock
  | .suzy => .suzy | .suzyHits => .suzyHits | .billyHits => .billyHits | .shatters => .shatters

def Rock₂.old : Rock₂ → Rock₁
  | .suzy => .suzy | .suzyHits => .suzyHits | .shatters => .shatters

def rock₁ : Model U Rock₁ (fun _ => Bool) where
  rank | .suzy => 0 | .suzyHits => 1 | .billyHits => 2 | .shatters => 3
  eqn _ i x := match i with
    | .suzy => true
    | .suzyHits => x .suzy (by decide)
    | .billyHits => !x .suzyHits (by decide)
    | .shatters => x .suzyHits (by decide) || x .billyHits (by decide)

def rock₂ : Model U Rock₂ (fun _ => Bool) where
  rank | .suzy => 0 | .suzyHits => 1 | .shatters => 2
  eqn _ i x := match i with
    | .suzy => true
    | .suzyHits => x .suzy (by decide)
    | .shatters => true

theorem rock_refines₁ : Refines Rock₁.old (rock (U := U)) rock₁ := by
  intro u d D ⟨old, new⟩
  have b : (rock (U := U)).solve u D .billy = true := by
    rw [Model.solve_free _ (new .billy (by intro i; cases i <;> decide))]; rfl
  have s : (rock (U := U)).solve u D .suzy = (rock₁ (U := U)).solve u d .suzy := by
    rw [Model.solve, Model.solve, show D .suzy = d .suzy from old .suzy]; rfl
  have sh : (rock (U := U)).solve u D .suzyHits = (rock₁ (U := U)).solve u d .suzyHits := by
    rw [Model.solve, Model.solve, show D .suzyHits = d .suzyHits from old .suzyHits]
    show (d .suzyHits).getD ((rock (U := U)).solve u D .suzy) =
      (d .suzyHits).getD ((rock₁ (U := U)).solve u d .suzy)
    rw [s]
  have bh : (rock (U := U)).solve u D .billyHits = (rock₁ (U := U)).solve u d .billyHits := by
    rw [Model.solve, Model.solve, show D .billyHits = d .billyHits from old .billyHits]
    show (d .billyHits).getD ((rock (U := U)).solve u D .billy &&
        !(rock (U := U)).solve u D .suzyHits) =
      (d .billyHits).getD (!(rock₁ (U := U)).solve u d .suzyHits)
    rw [b, sh, Bool.true_and]
  intro i
  cases i with
  | suzy => exact s
  | suzyHits => exact sh
  | billyHits => exact bh
  | shatters =>
    show (rock (U := U)).solve u D .shatters = (rock₁ (U := U)).solve u d .shatters
    rw [Model.solve, Model.solve, show D .shatters = d .shatters from old .shatters]
    show (d .shatters).getD ((rock (U := U)).solve u D .suzyHits ||
        (rock (U := U)).solve u D .billyHits) =
      (d .shatters).getD ((rock₁ (U := U)).solve u d .suzyHits ||
        (rock₁ (U := U)).solve u d .billyHits)
    rw [sh, bh]

theorem rock₁_refines₂ : Refines Rock₂.old (rock₁ (U := U)) rock₂ := by
  intro u d D ⟨old, new⟩
  have s : (rock₁ (U := U)).solve u D .suzy = (rock₂ (U := U)).solve u d .suzy := by
    rw [Model.solve, Model.solve, show D .suzy = d .suzy from old .suzy]; rfl
  have bh : (rock₁ (U := U)).solve u D .billyHits = !(rock₁ (U := U)).solve u D .suzyHits := by
    rw [Model.solve_free _ (new .billyHits (by intro i; cases i <;> decide))]; rfl
  intro i
  cases i with
  | suzy => exact s
  | suzyHits =>
    show (rock₁ (U := U)).solve u D .suzyHits = (rock₂ (U := U)).solve u d .suzyHits
    rw [Model.solve, Model.solve, show D .suzyHits = d .suzyHits from old .suzyHits]
    show (d .suzyHits).getD ((rock₁ (U := U)).solve u D .suzy) =
      (d .suzyHits).getD ((rock₂ (U := U)).solve u d .suzy)
    rw [s]
  | shatters =>
    show (rock₁ (U := U)).solve u D .shatters = (rock₂ (U := U)).solve u d .shatters
    rw [Model.solve, Model.solve, show D .shatters = d .shatters from old .shatters]
    show (d .shatters).getD ((rock₁ (U := U)).solve u D .suzyHits ||
        (rock₁ (U := U)).solve u D .billyHits) = (d .shatters).getD true
    rw [bh, Bool.or_not_self]

theorem billy_input (u : U) : Input (rock (U := U)) u .billy := by
  rintro j ⟨a, a', _, h⟩
  exact h rfl

theorem billyHits_inLine (u : U) : InLine (rock₁ (U := U)) u .billyHits := by
  refine ⟨.suzyHits, .shatters, ?_, ?_⟩
  · intro j
    constructor
    · rintro ⟨a, a', same, h⟩
      refine Classical.byContradiction fun q => h ?_
      show (!a .suzyHits _) = (!a' .suzyHits _)
      rw [same .suzyHits (by show 1 < 2; decide) (fun e => q e.symm)]
    · rintro rfl
      exact ⟨fun _ _ => true, fun i _ => decide (i ≠ .suzyHits),
        fun i _ q => (decide_eq_true q).symm, by
          show (!true) ≠ (!decide (Rock₁.suzyHits ≠ .suzyHits)); decide⟩
  · intro k
    constructor
    · rintro ⟨a, a', same, h⟩
      cases k with
      | shatters => rfl
      | suzy => exact absurd rfl h
      | suzyHits => exact absurd (same .suzy (by show 0 < 1; decide) (by decide)) h
      | billyHits =>
        refine absurd ?_ h
        show (!a .suzyHits _) = (!a' .suzyHits _)
        rw [same .suzyHits (by show 1 < 2; decide) (by decide)]
    · rintro rfl
      exact ⟨fun _ _ => false, fun i _ => decide (i = .billyHits),
        fun i _ q => (decide_eq_false q).symm, by
          show (false || false) ≠
            (decide (Rock₁.suzyHits = .billyHits) || decide (Rock₁.billyHits = .billyHits))
          decide⟩

theorem suzy_bystander₂ (u : U) : Bystander (rock₂ (U := U)) u .suzy .shatters := by
  intro d d' same
  rw [Model.solve, Model.solve, same .shatters (by decide)]
  rfl

/-- **Two harmless simplifications are already too many.** Let a rule spare
bystanders and ignore both variables without inputs and variables with one input
and one reader. It does not blame Suzy. In Gallow's theory the second kind has
the extra condition that the input does not also act on the reader. -/
theorem suzy_cleared {β : Type} {zero : β} (Δ : Rule U β) (sp : SparesBystanders zero Δ)
    (h₁ : Ignores Δ (fun N u v => Input N u v)) (h₂ : Ignores Δ (fun N u v => InLine N u v))
    (u : U) : Δ _ _ (rock (U := U)) u (fun k => k = .suzy) .shatters = zero := by
  have one := h₁ _ _ _ Rock₁.old (by intro i j; cases i <;> cases j <;> decide) rock rock₁
    rock_refines₁ u .billy (billy_input u)
    (by
      intro k
      constructor
      · rintro ⟨i, rfl⟩; cases i <;> decide
      · intro q
        cases k with
        | suzy => exact ⟨.suzy, rfl⟩
        | billy => exact absurd rfl q
        | suzyHits => exact ⟨.suzyHits, rfl⟩
        | billyHits => exact ⟨.billyHits, rfl⟩
        | shatters => exact ⟨.shatters, rfl⟩)
    (fun k => k = .suzy) .shatters
  have two := h₂ _ _ _ Rock₂.old (by intro i j; cases i <;> cases j <;> decide) rock₁ rock₂
    rock₁_refines₂ u .billyHits (billyHits_inLine u)
    (by
      intro k
      constructor
      · rintro ⟨i, rfl⟩; cases i <;> decide
      · intro q
        cases k with
        | suzy => exact ⟨.suzy, rfl⟩
        | suzyHits => exact ⟨.suzyHits, rfl⟩
        | billyHits => exact absurd rfl q
        | shatters => exact ⟨.shatters, rfl⟩)
    (fun k => k = .suzy) .shatters
  have im₁ : (fun k => ∃ i : Rock₁, i = .suzy ∧ i.old = k) = fun k => k = Rock.suzy := by
    funext k; apply propext
    exact ⟨fun ⟨i, h, q⟩ => by rw [← q, h]; rfl, fun h => ⟨.suzy, rfl, h.symm⟩⟩
  have im₂ : (fun k => ∃ i : Rock₂, i = .suzy ∧ i.old = k) = fun k => k = Rock₁.suzy := by
    funext k; apply propext
    exact ⟨fun ⟨i, h, q⟩ => by rw [← q, h]; rfl, fun h => ⟨.suzy, rfl, h.symm⟩⟩
  rw [im₁] at one
  rw [im₂] at two
  exact one.trans (two.trans (sp _ _ rock₂ u .suzy .shatters (by decide) (suzy_bystander₂ u)))

end WhichStep.Structural
