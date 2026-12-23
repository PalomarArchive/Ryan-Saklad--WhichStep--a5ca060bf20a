module

public import WhichStep.Joint.Structure
public import WhichStep.Joint.ViewGame
public import WhichStep.Joint.ViewHardStatement
public import WhichStep.Joint.ViewSupport

/-! # The possible test for every view, and a graph in the certain test

A play visits one history of every length. So it meets each visible state at most once, and the
natural answers on a winning play can be copied to the whole states (`View.exists_winning_table`).
This proves `ViewCan` without any condition on the view.

For `ViewHard`, a legal table that respects the view `oneVertexEach` gives one colour to every
vertex at step 2 and one at step 3. The changed run `(v, w)` succeeds if `v = w` and the two colours
differ, or if `v` and `w` are neighbours with equal colours. So step 1 fails exactly if the two
colourings are the same one and it is proper.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open scoped Finset

/-! ### The possible test -/

section Can

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {C : Finset (Fin T)}

/-- A play from the history `h` reads the table only at histories of at least this length. -/
theorem play_congr {u u' : List V → V} {n k : ℕ} {h : List V}
    (same : ∀ x : List V, h.length ≤ x.length → u x = u' x) :
    Play u s g C n h k ↔ Play u' s g C n h k := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    have next (a : V) (j : ℕ) : Play u s g C n (h ++ [a]) j ↔ Play u' s g C n (h ++ [a]) j :=
      ih fun x le => same x (by simp at le; omega)
    rw [Play, Play, backward, backward]
    simp only [same h le_rfl]
    exact exists_congr fun i => and_congr_right fun _ =>
      or_congr (next _ _) (or_congr (and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun b => next b _) (next _ _))

variable [Fintype V] [Inhabited V] {q : View K}

/-- **One table for a winning play.** If the possible test succeeds from the history `h`, then some
legal table that respects the view has a winning play from `h`. -/
theorem View.exists_winning_table (hK : IsRowStochastic K) (hs : Observed K s) {n k : ℕ}
    {h : List V} (len : h.length + n = T) (win : q.can s g C n h k) :
    ∃ u, Legal K s u ∧ q.respects u ∧ Play u s g C n h k := by
  classical
  induction n generalizing h k with
  | zero =>
    choose answer ok using q.exists_permitted hK hs
    obtain ⟨u, legal, tied, -⟩ := View.from_states answer ok
    exact ⟨u, legal, tied, win⟩
  | succ n ih =>
    have longer (a : V) : (h ++ [a]).length + n = T := by simp; omega
    obtain ⟨i, hi, keep | ⟨mem, pos, b, edit⟩ | ⟨a, ok, free⟩⟩ := win
    · obtain ⟨u, legal, tied, play⟩ := ih (longer _) keep
      exact ⟨u, legal, tied, i, hi, .inl play⟩
    · obtain ⟨u, legal, tied, play⟩ := ih (longer _) edit
      exact ⟨u, legal, tied, i, hi, .inr (.inl ⟨mem, pos, b, play⟩)⟩
    · -- change the table at the visible state of `h`, which the rest of the play does not meet
      obtain ⟨u, legal, tied, play⟩ := ih (longer _) free
      let u' (x : List V) : V := if q.rep x = q.rep h then a else u x
      have length_eq {x : List V} (eq : q.rep x = q.rep h) : x.length = h.length := by
        simpa only [q.len] using congrArg List.length eq
      have at_h : u' h = a := ite_eq_left rfl
      refine ⟨u', ⟨fun x lt => ?_, fun x le => ?_⟩, fun x => ?_, i, hi, .inr (.inr ?_)⟩
      · by_cases eq : q.rep x = q.rep h
        · have ok' := (View.compatible eq).mpr ok
          rw [show u' x = a from ite_eq_left eq]
          exact ⟨ok'.1, fun j hj => ok'.2 j (congrArg q.rep hj)⟩
        · rw [show u' x = u x from ite_eq_right eq]
          exact legal.1 x lt
      · have ne : q.rep x ≠ q.rep h := fun eq => by
          have := length_eq eq
          omega
        rw [show u' x = u x from ite_eq_right ne]
        exact legal.2 x le
      · simp only [u', q.fixed, tied x]
      · change Play u' s g C n (h ++ [u' h]) k
        rw [at_h]
        refine (play_congr fun x le => ?_).mp play
        refine (ite_eq_right fun eq => ?_).symm
        have := length_eq eq
        simp at le
        omega

end Can

/-- **The possible test is exact for every view.** -/
theorem view_can : ViewCan := by
  intro V _ _ T K hK s hs q g fail C k
  have tables : (∃ u, Legal K s u ∧ q.respects u ∧ Within g C k u) ↔ q.can s g C T [] k := by
    constructor
    · rintro ⟨u, legal, tied, pass⟩
      exact (View.between legal tied).2 ((play_iff_within legal fail C k).mpr pass)
    · intro win
      obtain ⟨u, legal, tied, play⟩ := View.exists_winning_table hK hs (Nat.zero_add T) win
      exact ⟨u, legal, tied, (play_iff_within legal fail C k).mp play⟩
  exact ⟨tables, (view_support hK q s _).2.trans tables⟩

/-! ### Two colourings of a graph -/

section Hard

open ViewToken

variable {n : ℕ}

/-- The tokens are one recorded token, the pairs of vertices and three colours. -/
def ViewToken.parts (n : ℕ) : ViewToken n ≃ Option (Fin n × Fin n ⊕ Fin 3) where
  toFun
    | zero => none
    | pair v w => some (.inl (v, w))
    | colour x => some (.inr x)
  invFun
    | none => zero
    | some (.inl (v, w)) => pair v w
    | some (.inr x) => colour x
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with _ | (_ | _) <;> rfl

theorem card_viewToken (n : ℕ) : Fintype.card (ViewToken n) = n ^ 2 + 4 := by
  rw [Fintype.card_congr (ViewToken.parts n), Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- A uniform colour has probability `1 / 3` for each of the three colours. -/
theorem uniform_colour_apply (a : ViewToken n) :
    pushMass colour (uniformVec (Fin 3)) a =
      if a ∈ Finset.univ.image colour then 1 / (#(Finset.univ.image (colour (n := n))) : ℝ)
      else 0 := by
  have card : #(Finset.univ.image (colour (n := n))) = 3 := by
    rw [Finset.card_image_of_injective _ fun x y eq => by injection eq]
    rfl
  rw [card, pushMass]
  cases a <;> simp

/-- After every history one token is certain, or three tokens have probability `1 / 3` each. -/
theorem viewKernel_uniform (h : List (ViewToken n)) :
    ∃ S : Finset (ViewToken n), (#S = 1 ∨ #S = 3) ∧
      ∀ a, viewKernel n h a = if a ∈ S then 1 / (#S : ℝ) else 0 := by
  have three : #(Finset.univ.image (colour (n := n))) = 3 := by
    rw [Finset.card_image_of_injective _ fun x y eq => by injection eq]
    rfl
  unfold viewKernel
  split
  · exact ⟨_, .inr three, uniform_colour_apply⟩
  · exact ⟨_, .inr three, uniform_colour_apply⟩
  · refine ⟨{zero}, .inl (Finset.card_singleton _), fun a => ?_⟩
    by_cases h : a = zero <;> simp [h]

theorem isRowStochastic_viewKernel : IsRowStochastic (viewKernel n) := by
  intro h
  unfold viewKernel
  split
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact isProbVec_pushMass _ isProbVec_uniformVec
  · exact Basic.Decision.isProbVec_single _

/-- A token of positive probability after a pair of vertices is a colour. -/
theorem exists_colour {a : ViewToken n} (pos : 0 < pushMass colour (uniformVec (Fin 3)) a) :
    ∃ x, a = colour x := by
  cases a with
  | colour x => exact ⟨x, rfl⟩
  | zero => simp [pushMass] at pos
  | pair v w => simp [pushMass] at pos

/-- The table of a colouring: both later steps answer with the colour of the vertex that they
see. -/
def colouringTable (χ : Fin n → Fin 3) : List (ViewToken n) → ViewToken n
  | [pair v _] => colour (χ v)
  | [pair _ w, _] => colour (χ w)
  | _ => zero

/-- The histories of the recorded run contain only the recorded token. -/
theorem eq_of_mem_before_const {V : Type} {T : ℕ} {a c : V} {i : Fin T}
    (mem : a ∈ before [] (fun _ : Fin T => c) i) : a = c := by
  rw [before, List.nil_append] at mem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
  rfl

theorem colour_pos (x : Fin 3) :
    0 < pushMass (colour (n := n)) (uniformVec (Fin 3)) (colour x) := by
  simp [pushMass]

theorem legal_colouringTable (χ : Fin n → Fin 3) :
    Legal (viewKernel n) (fun _ : Fin 3 => zero) (colouringTable χ) := by
  constructor
  · intro h lt
    rcases h with _ | ⟨_ | ⟨v, w⟩ | x, _ | ⟨b, _ | _⟩⟩
    case cons.pair.nil =>
      exact ⟨colour_pos _, fun i eq => by
        have := eq_of_mem_before_const (a := pair v w) (eq ▸ List.mem_cons_self)
        cases this⟩
    case cons.pair.cons.nil =>
      exact ⟨colour_pos _, fun i eq => by
        have := eq_of_mem_before_const (a := pair v w) (eq ▸ List.mem_cons_self)
        cases this⟩
    all_goals exact ⟨by simp [viewKernel, colouringTable], fun _ _ => rfl⟩
  · intro h le
    rcases h with _ | ⟨_ | _ | _, _ | ⟨_, _ | _⟩⟩ <;> first | rfl | simp at le

theorem respects_colouringTable (χ : Fin n → Fin 3) :
    (oneVertexEach n).respects (colouringTable χ) := by
  intro h
  change colouringTable χ (visiblePart h) = colouringTable χ h
  rcases h with _ | ⟨_ | _ | _, _ | ⟨_, _ | _⟩⟩ <;> rfl

/-- What a changed run of three steps looks like if it passes. -/
theorem pass_viewGrade_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u : List (ViewToken n) → ViewToken n}
    (legal : Legal (viewKernel n) (fun _ : Fin 3 => zero) u) :
    Pass (T := 3) (viewGrade G) {0} u ↔ ∃ v w x y, u [pair v w] = colour x ∧
      u [pair v w, colour x] = colour y ∧ (v = w ∧ x ≠ y ∨ G.Adj v w ∧ x = y) := by
  rw [pass_iff legal rfl]
  constructor
  · rintro ⟨r, win, path⟩
    have two := (path 1).resolve_left (by decide)
    have three := (path 2).resolve_left (by decide)
    have name : List.ofFn r = [r 0, r 1, r 2] := by simp [List.ofFn_succ]
    have past_one : before [] r 1 = [r 0] := by simp [before, List.ofFn_succ]
    have past_two : before [] r 2 = [r 0, r 1] := by simp [before, List.ofFn_succ]
    rw [name] at win
    rw [past_one] at two
    rw [past_two] at three
    unfold viewGrade at win
    split at win
    · next v w x y eq =>
      simp only [List.cons.injEq, and_true] at eq
      obtain ⟨h0, h1, h2⟩ := eq
      rw [h0, h1] at three
      rw [h0, h1] at two
      rw [h2] at three
      refine ⟨v, w, x, y, ?_, ?_, of_decide_eq_true win⟩
      · exact (two.resolve_left (by simp)).symm
      · exact (three.resolve_left (by simp)).symm
    · cases win
  · rintro ⟨v, w, x, y, first, second, win⟩
    refine ⟨![pair v w, colour x, colour y], ?_, fun i => ?_⟩
    · have name : List.ofFn ![pair v w, colour x, colour y] = [pair v w, colour x, colour y] := by
        simp [List.ofFn_succ]
      rw [name]
      exact decide_eq_true win
    · fin_cases i
      · exact .inl (by simp)
      · refine .inr (.inr ?_)
        simpa [before, List.ofFn_succ] using first.symm
      · refine .inr (.inr ?_)
        simpa [before, List.ofFn_succ] using second.symm

/-- **The table and the colouring.** Step 1 fails at some possible table exactly if the graph has a
proper colouring with three colours. -/
theorem exists_failing_table_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∃ u, Legal (viewKernel n) (fun _ : Fin 3 => zero) u ∧ (oneVertexEach n).respects u ∧
      ¬ Pass (T := 3) (viewGrade G) {0} u) ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨u, legal, tied, fail⟩
    -- the colours that the two later steps give to a vertex
    have at_two (v : Fin n) : ∃ x, u [pair v v] = colour x :=
      exists_colour (legal.1 [pair v v] (by simp)).1
    have at_three (w : Fin n) : ∃ x, u [pair w w, zero] = colour x :=
      exists_colour (legal.1 [pair w w, zero] (by simp)).1
    choose χ hχ using at_two
    choose χ' hχ' using at_three
    rw [pass_viewGrade_iff legal] at fail
    push Not at fail
    have rule (v w : Fin n) := fail v w (χ v) (χ' w) ((tied [pair v w]).symm.trans (hχ v))
      ((tied [pair v w, colour (χ v)]).symm.trans (hχ' w))
    have same (v : Fin n) : χ v = χ' v := (rule v v).1 rfl
    exact ⟨SimpleGraph.Coloring.mk χ fun {v w} adj => by
      have := (rule v w).2 adj
      rwa [← same w] at this⟩
  · rintro ⟨χ⟩
    refine ⟨colouringTable χ, legal_colouringTable _, respects_colouringTable _, ?_⟩
    rw [pass_viewGrade_iff (legal_colouringTable _)]
    rintro ⟨v, w, x, y, first, second, win⟩
    have hx : χ v = x := colour.inj first
    have hy : χ w = y := colour.inj second
    rcases win with ⟨rfl, ne⟩ | ⟨adj, eq⟩
    · exact ne (hx.symm.trans hy)
    · exact χ.valid adj (by rw [hx, hy, eq])

end Hard

/-- **The certain test for an arbitrary view is as hard as colouring a graph.** -/
theorem view_hard : ViewHard := by
  intro n G _ K s
  refine ⟨card_viewToken n, viewKernel_uniform, fun i => ?_, rfl, exists_failing_table_iff G, ?_⟩
  · fin_cases i <;> simp [K, s, before, viewKernel, List.ofFn_succ]
  · rw [(view_support isRowStochastic_viewKernel (oneVertexEach n) s _).1,
      ← exists_failing_table_iff G]
    push Not
    rfl

end WhichStep.Joint
