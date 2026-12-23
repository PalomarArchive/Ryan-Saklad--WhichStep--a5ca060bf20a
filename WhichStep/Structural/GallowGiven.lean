module

public import WhichStep.Structural.Gallow
public import WhichStep.Structural.GallowGivenStatement
public import WhichStep.Structural.NewValues

/-! # Added variables without a choice of deviant values

This file proves the first two statements in `GallowGivenStatement.lean`.
`GallowLimits.lean` proves the other two.

* `on_is_always_deviant` uses the refinement `throughCopies` once more. In a model with yes/no
  variables, all added variables are yes/no variables, too. For a yes/no variable it makes no
  difference whether we say that "off" is more deviant, or add its negation in its place. So we
  negate some of the added variables. In the first refinement, all added variables are on. In the
  second one, all of them are off.
* `productive_without_choice` needs one added variable, the record of all values before `y`. If the
  record is wrong, then `y = b`. The network consists of the arrow from `x` to `y`. Every path
  outside of it that connects two of its variables leads from `x` to `y`. So it does not matter
  which values of the record are deviant.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## "On" is always the deviant value -/

section

variable {U ι : Type}

/-- In a model with yes/no variables, the variables of `Relay` are yes/no variables, too. -/
def Relay.toBool (y : ι) : (a : Relay ι) → RelayVal (fun _ => Bool) y a → Bool
  | .copy _ => id | .entry _ => id | .value => id

/-- The way back from `Relay.toBool`. -/
def Relay.ofBool (y : ι) : (a : Relay ι) → Bool → RelayVal (fun _ => Bool) y a
  | .copy _ => id | .entry _ => id | .value => id

/-- **Negate added variables**: those that `s` marks. The old variables stay as they are. -/
def negate (y : ι) (s : Relay ι → Bool) :
    (k : ι ⊕ Relay ι) → Sum.elim (fun _ => Bool) (RelayVal (fun _ => Bool) y) k → Bool
  | .inl _ => id
  | .inr a => fun v => xor (a.toBool y v) (s a)

/-- The way back from `negate`. -/
def negateBack (y : ι) (s : Relay ι → Bool) :
    (k : ι ⊕ Relay ι) → Bool → Sum.elim (fun _ => Bool) (RelayVal (fun _ => Bool) y) k
  | .inl _ => id
  | .inr a => fun v => a.ofBool y (xor v (s a))

/-- Negating twice changes nothing. -/
theorem negateBack_negate (y : ι) (s : Relay ι → Bool) : ∀ k v,
    negateBack y s k (negate y s k v) = v := by
  have twice : ∀ v c : Bool, xor (xor v c) c = v := by decide
  intro k v
  match k with
  | .inl i => rfl
  | .inr (.copy i) => exact twice v _
  | .inr (.entry i) => exact twice v _
  | .inr .value => exact twice v _

/-- The other way round. -/
theorem negate_negateBack (y : ι) (s : Relay ι → Bool) : ∀ k v,
    negate y s k (negateBack y s k v) = v := by
  have twice : ∀ v c : Bool, xor (xor v c) c = v := by decide
  intro k v
  match k with
  | .inl i => rfl
  | .inr (.copy i) => exact twice v _
  | .inr (.entry i) => exact twice v _
  | .inr .value => exact twice v _

/-- If the actual value `c` is renamed "off", then "on" is more deviant exactly for the grades of a
variable at rest. -/
theorem off_at_rest (v w c : Bool) {d : Decidable (w = c)} {d' : Decidable (v = c)} :
    (xor v (xor c false) = true ∧ xor w (xor c false) = false) ↔
      @ite _ (w = c) d 0 1 < @ite _ (v = c) d' 0 1 := by
  cases v <;> cases w <;> cases c <;> simp

/-- If the actual value `c` is renamed "on", then "on" is more deviant exactly for the grades of a
remarkable variable. -/
theorem on_remarkable (v w c : Bool) {d : Decidable (w = c)} {d' : Decidable (v = c)} :
    (xor v (xor c true) = true ∧ xor w (xor c true) = false) ↔
      @ite _ (w = c) d 1 0 < @ite _ (v = c) d' 1 0 := by
  cases v <;> cases w <;> cases c <;> simp

/-- **"On" is always the deviant value.** -/
theorem on_is_always_deviant : OnIsAlwaysDeviant := by
  intro U ι M u y size
  let b : U → Bool := fun u => !M.actual u y
  let N := throughCopies M y b
  have ref : Refines Sum.inl N M := through_refines M y b
  have size' : ∃ l : List (Relay ι), ∀ a, a ∈ l := by
    obtain ⟨l, all⟩ := size
    exact ⟨_, relay_finite all⟩
  have both := sum_finite size size'
  have fin : FiniteBefore N := by
    obtain ⟨l, all⟩ := both
    exact finiteBefore_of_list _ l all
  -- negate the added variables so that all of them have the actual value `t`
  let s : Bool → Relay ι → Bool := fun t a => xor (a.toBool y (N.actual u (.inr a))) t
  let N' : Bool → Model U (ι ⊕ Relay ι) (fun _ => Bool) := fun t =>
    N.withValues (negate y (s t)) (negateBack y (s t))
  have new : ∀ t, NewValues (negate y (s t)) (negateBack y (s t)) (N' t) N := fun t =>
    N.withValues_new (negateBack_negate y _) (negate_negateBack y _)
  have ref' : ∀ t, Refines (W := fun _ => Bool) Sum.inl (N' t) M := fun t =>
    (new t).refines (e := Sum.inl) (M := M) (M' := M)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ ref
  -- the deviant values
  have on : ∀ k v w, onIsDeviant k (negate y (s true) k v) (negate y (s true) k w) ↔
      withGrades onIsDeviant (remarkable N u) k v w := by
    intro k v w
    match k with
    | .inl i => exact Iff.rfl
    | .inr (.copy i) => exact on_remarkable v w _
    | .inr (.entry i) => exact on_remarkable v w _
    | .inr .value => exact on_remarkable v w _
  have off : ∀ k v w, onIsDeviant k (negate y (s false) k v) (negate y (s false) k w) ↔
      withGrades onIsDeviant (atRest N u) k v w := by
    intro k v w
    match k with
    | .inl i => exact Iff.rfl
    | .inr (.copy i) => exact off_at_rest v w _
    | .inr (.entry i) => exact off_at_rest v w _
    | .inr .value => exact off_at_rest v w _
  have other_ : ∀ c : Bool, (!c) ≠ c := by decide
  refine ⟨Relay ι, N' true, N' false, size', ref' true, ref' false, fun x xy => ⟨fun l => ?_, ?_⟩⟩
  · have cause : CausesRather (N' true) onIsDeviant u (.inl x) (.inl y) (!M.actual u x) (b u) :=
      (new true).causesRather on (through_remarkable l (other_ _) (other_ _))
    refine ⟨⟨_, _, cause⟩, fun ⟨v, w, _, hx, hy⟩ => ?_, fun ⟨hx, hy⟩ => ⟨_, _, cause, ?_, ?_⟩⟩
    · exact ⟨((ref' true).actual u x).symm.trans hx.1, ((ref' true).actual u y).symm.trans hy.1⟩
    · exact ⟨((ref' true).actual u x).trans hx, congrArg (fun b => !b) hx⟩
    · exact ⟨((ref' true).actual u y).trans hy, congrArg (fun b => !b) hy⟩
  · refine ((new false).cause off).trans ⟨through_at_rest fin, fun alone => ?_⟩
    exact alone_gallow both _ (fun q => xy (Sum.inl.inj q))
      ((canChange_single inl_inj ref).mpr alone)

end

/-! ## Productive causes -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {dev : Deviance W} {u : U} {x y : κ}

/-- **A single arrow.** Suppose that `y` would take another value `w` if only its input `x` had the
value `v`. If the actual values of `x` and `y` are more deviant than `v` and `w`, then `x` is a
productive cause of `y`, whatever counts as deviant for the other variables. -/
theorem arrow_productive {v : W x} {w : W y}
    (new : N.eqn u y (fun j _ => change (N.actual u) x v j) = w) (ne : w ≠ N.actual u y)
    (hx : dev x (N.actual u x) v) (hy : dev y (N.actual u y) w) :
    GallowProductive N dev u x y := by
  have arrow : Reads N u y x :=
    Reads.of_states (s := change (N.actual u) x v) (s' := N.actual u)
      (fun i h => change_other _ _ h) fun q => ne (new.symm.trans (q.trans (actual_eqn N u y).symm))
  have down := arrow.before
  have yx : y ≠ x := fun q => Nat.lt_irrefl _ (q ▸ down)
  let c : (k : κ) → W k := change (change (N.actual u) y w) x v
  have at_x : c x = v := change_same _ x v
  have at_y : c y = w := (change_other _ v yx).trans (change_same _ y w)
  refine ⟨v, w, ⟨fun j k => j = x ∧ k = y, c, ⟨fun j k ⟨hj, hk⟩ => hj ▸ hk ▸ arrow,
    fun j k ⟨_, hk⟩ => .inl hk, ⟨fun j k ⟨hj, hk⟩ => hj ▸ hk ▸ down, fun j k ⟨hj, _⟩ => .inl hj,
      ⟨x, rfl, rfl⟩, fun k ⟨_, _, hk⟩ => ?_, fun q => ne (at_y.symm.trans q)⟩,
    fun d r hd hr out => ?_⟩, fun n c' h sub j k ⟨hj, hk⟩ => ?_, at_x, at_y⟩, hx, hy⟩
  · -- the contrast of `y`
    subst hk
    refine at_y.trans (new.symm.trans (congrArg (N.eqn u k) (funext fun j => funext fun _ => ?_)))
    by_cases q : j = x
    · subst q
      exact (change_same _ j v).trans (at_x.symm.trans (ite_eq_left ⟨rfl, rfl⟩).symm)
    · exact (change_other _ v q).trans (ite_eq_right fun h => q h.1).symm
  · -- a path between the two variables leads from `x` to `y`
    have up := out.before
    have on : ∀ {k}, OnNetwork (fun j k => j = x ∧ k = y) k → k = x ∨ k = y := by
      rintro k (⟨_, _, hk⟩ | ⟨_, hk, _⟩)
      · exact .inr hk
      · exact .inl hk
    rcases on hd with rfl | rfl <;> rcases on hr with rfl | rfl
    · exact absurd up (Nat.lt_irrefl _)
    · rw [at_x, at_y]
      exact ⟨hx, hy⟩
    · exact absurd (Nat.lt_trans up down) (Nat.lt_irrefl _)
    · exact absurd up (Nat.lt_irrefl _)
  · -- the network has only one arrow
    obtain ⟨i, hi⟩ := h.network.arrives
    exact hj ▸ hk ▸ (sub i y hi).1 ▸ hi

end

/-- **Productive causes need no choice.** -/
theorem productive_without_choice : ProductiveWithoutChoice := by
  intro U ι V M y b
  let N : Model U (ι ⊕ Unit) (Sum.elim V fun _ => (i : ι) → V i) := records M y fun u s r =>
    if r () = s then M.eqn u y (fun j _ => s j) else b u
  have ref : Refines Sum.inl N M := records_refines fun _ _ => ite_eq_left rfl
  refine ⟨_, N, ref, fun u dev x v l hv hb hx hy => ?_⟩
  have act_x : N.actual u (.inl x) = M.actual u x := ref.actual u x
  have act_y : N.actual u (.inl y) = M.actual u y := ref.actual u y
  have act_r : N.actual u (.inr ()) = M.actual u := record_actual (fun _ _ => ite_eq_left rfl) ()
  refine arrow_productive (v := v) (w := b u) ?_ (fun q => hb (q.trans act_y)) ?_ ?_
  · -- the record is wrong after the change of `x`
    refine (records_outcome _).trans (ite_eq_right fun q => hv ?_)
    have at_x := change_same (N.actual u) (.inl x) v
    have at_r := change_other (N.actual u) (x := .inl x) (k := .inr ()) v inr_ne_inl
    exact at_x.symm.trans ((ite_eq_left l).symm.trans ((congrFun q x).symm.trans
      ((congrFun at_r x).trans (congrFun act_r x))))
  · exact (congrArg (fun a => dev (.inl x) a v) act_x).mpr hx
  · exact (congrArg (fun a => dev (.inl y) a (b u)) act_y).mpr hy

end WhichStep.Structural
