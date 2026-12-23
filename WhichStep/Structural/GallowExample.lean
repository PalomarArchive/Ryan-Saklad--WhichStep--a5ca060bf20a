module

public import WhichStep.Structural.ActiveRoutes
public import WhichStep.Structural.GallowStatement

/-! # Gallow's theory on the lamp

This file proves `GallowOnTheLamp`: in the first description of the lamp only the switch `a` is a
cause of the light, in the second one only `b`, and in the full log both are.

The networks consist of variables that are on, and all contrasts are "off". So the condition on
deviant values holds, whatever paths there are outside of the network. In the two descriptions, no
causal network starts at the other switch. It does not contain the first switch, which has no
inputs. So the first switch has its actual value for the light, and the contrast of the light is
its actual value.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U}

/-- The switch is a productive cause of the light. The network is the arrow between them. -/
theorem Backup.productive {x z h y : κ} (b : Backup N u x z h y) :
    GallowProductive N onIsDeviant u x y := by
  obtain ⟨xh, _, _, _⟩ := b.apart
  obtain ⟨act_x, act_h, act_y⟩ := b.actual
  refine ⟨false, false, ⟨fun j k => j = x ∧ k = y, fun _ => false,
    ⟨fun j k ⟨hj, hk⟩ => hj ▸ hk ▸ b.direct, fun j k ⟨_, hk⟩ => .inl hk,
      ⟨fun j k ⟨hj, hk⟩ => hj ▸ hk ▸ b.direct.before, fun j k ⟨hj, _⟩ => .inl hj, ⟨x, rfl, rfl⟩,
        fun k ⟨_, _, hk⟩ => ?_, by rw [act_y]; exact Bool.false_ne_true⟩,
      fun d r hd hr _ => ?_⟩,
    fun n c h sub j k ⟨hj, hk⟩ => ?_, rfl, rfl⟩, ⟨act_x, rfl⟩, ⟨act_y, rfl⟩⟩
  · -- the contrast of the light
    subst hk
    refine ((b.light _).trans ?_).symm
    rw [ite_eq_left (c := x = x ∧ k = k) ⟨rfl, rfl⟩, ite_eq_right fun q => xh q.1.symm, act_h]
    rfl
  · -- every variable on the network is on
    have on : ∀ {k}, OnNetwork (fun j k => j = x ∧ k = y) k → N.actual u k = true := by
      rintro k (⟨_, _, hk⟩ | ⟨_, hk, _⟩)
      · exact hk ▸ act_y
      · exact hk ▸ act_x
    exact ⟨⟨on hd, rfl⟩, on hr, rfl⟩
  · -- the network has only one arrow
    obtain ⟨i, hi⟩ := h.network.arrives
    exact hj ▸ hk ▸ (sub i y hi).1 ▸ hi

/-- The backup is no cause of the light, whatever counts as deviant. -/
theorem Backup.not_gallow {x z h y : κ} (b : Backup N u x z h y)
    (dev : Deviance fun _ : κ => Bool) : ¬ GallowCause N dev u z y := by
  rintro ⟨_, _, n, c, net, _⟩
  obtain ⟨_, xz, _, _⟩ := b.apart
  obtain ⟨act_x, _, act_y⟩ := b.actual
  -- no arrow of the network starts at the switch `x`
  have off : ¬ n x y := fun arrow => by
    rcases net.network.start x y arrow with q | ⟨i, hi⟩
    · exact xz q
    · obtain ⟨s, t, _, ne⟩ := reads_iff.mp (net.arrows i x hi)
      exact ne ((b.switch s).trans (b.switch t).symm)
  refine net.network.differs ((net.network.contrast y net.network.arrives).trans
    ((b.light fun j => if n j y then c j else N.actual u j).trans ?_))
  rw [ite_eq_right off, act_x, act_y]
  rfl

/-- In the full log the switch `x` is a productive cause of the light. The network leads through
`both`. -/
theorem FullLog.productive {x z both only rest y : κ} (f : FullLog N u x z both only rest y) :
    GallowProductive N onIsDeviant u x y := by
  obtain ⟨xz, bx, _, _, ob, rb, _, _, _⟩ := f.apart
  obtain ⟨act_x, act_z, act_b, act_o, act_r, act_y⟩ := f.actual
  have second : Reads N u y both := f.to_light (.inr (.inr rfl))
  have by_ : both ≠ y := fun q => Nat.lt_irrefl _ (q ▸ second.before)
  let n : κ → κ → Prop := fun j k => (j = x ∧ k = both) ∨ (j = both ∧ k = y)
  have arrows : ∀ j k, n j k → Reads N u k j := by
    rintro j k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact f.to_both
    · exact second
  -- every variable on the network is on
  have on : ∀ {k}, OnNetwork n k → N.actual u k = true := by
    rintro k (⟨_, ⟨_, hk⟩ | ⟨_, hk⟩⟩ | ⟨_, ⟨hk, _⟩ | ⟨hk, _⟩⟩)
    · exact hk ▸ act_b
    · exact hk ▸ act_y
    · exact hk ▸ act_x
    · exact hk ▸ act_b
  refine ⟨false, false, ⟨n, fun _ => false, ⟨arrows, ?_, ⟨fun j k h => (arrows j k h).before, ?_,
    ⟨both, .inr ⟨rfl, rfl⟩⟩, ?_, by rw [act_y]; exact Bool.false_ne_true⟩,
    fun d r hd hr _ => ⟨⟨on hd, rfl⟩, on hr, rfl⟩⟩, ?_, rfl, rfl⟩, ⟨act_x, rfl⟩, ⟨act_y, rfl⟩⟩
  · rintro j k (⟨_, hk⟩ | ⟨_, hk⟩)
    · exact .inr (.single (.inr ⟨hk, rfl⟩))
    · exact .inl hk
  · rintro j k (⟨hj, _⟩ | ⟨hj, _⟩)
    · exact .inl hj
    · exact .inr ⟨x, .inl ⟨rfl, hj⟩⟩
  · -- the contrasts follow from the one of `x`
    rintro k ⟨_, ⟨_, hk⟩ | ⟨_, hk⟩⟩
    · subst hk
      refine ((f.at_both _).trans ?_).symm
      rw [ite_eq_left (c := n x k) (.inl ⟨rfl, rfl⟩)]
      rfl
    · subst hk
      refine ((f.light _).trans ?_).symm
      rw [ite_eq_left (c := n both k) (.inr ⟨rfl, rfl⟩),
        ite_eq_right (c := n only k) (fun h => h.elim (fun h => by_ h.2.symm) fun h => ob h.1),
        ite_eq_right (c := n rest k) (fun h => h.elim (fun h => by_ h.2.symm) fun h => rb h.1),
        act_o, act_r]
      rfl
  · -- the network is a single path
    intro n' c h sub
    have a₂ : n' both y := by
      obtain ⟨j, hj⟩ := h.network.arrives
      rcases sub j y hj with ⟨_, q⟩ | ⟨q, _⟩
      · exact absurd q.symm by_
      · exact q ▸ hj
    have a₁ : n' x both := by
      rcases h.network.start both y a₂ with q | ⟨i, hi⟩
      · exact absurd q bx
      · rcases sub i both hi with ⟨q, _⟩ | ⟨_, q⟩
        · exact q ▸ hi
        · exact absurd q by_
    rintro j k (⟨hj, hk⟩ | ⟨hj, hk⟩)
    · exact hj ▸ hk ▸ a₁
    · exact hj ▸ hk ▸ a₂

end

/-- **The lamp.** -/
theorem gallow_on_the_lamp : GallowOnTheLamp := fun _ u =>
  ⟨⟨(lampFirst_backup u).productive, (lampFirst_backup u).not_gallow _⟩,
    ⟨(lampSecond_backup u).not_gallow _, (lampSecond_backup u).productive⟩,
    (lampThree_a u).productive, (lampThree_b u).productive⟩

end WhichStep.Structural
