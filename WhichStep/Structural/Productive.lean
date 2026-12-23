module

public import WhichStep.Structural.ProductiveBlame
public import WhichStep.Structural.ProductiveClear

/-! # No verdict about productive actual causes is final

Any model in which `x` is before `y` can be refined so that `x` is no productive actual cause of
`y`, and it can be refined so that `x` is one. So no verdict is final
(`productive_never_final`). The same two steps can be repeated without end
(`productive_alternates`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- Two added variables can be counted. -/
theorem SizeLimit.two {K : Type → Prop} (hK : SizeLimit K) : K Two :=
  hK.cover (f := fun _ : Unit => .first) (g := fun _ : Unit => .second)
    (fun | .first => .inl ⟨(), rfl⟩ | .second => .inr ⟨(), rfl⟩) hK.one hK.one

/-- **No verdict is final.** -/
theorem productive_never_final : ProductiveNeverFinal := by
  intro U V K hK hx hy a f u r A size hA final
  have clear := final _ (hK.sum size hK.two) _ Sum.inl inl_inj rfl (clearing A.model (.inl .y))
    (clearing_refines A.model _)
  obtain ⟨ν, V', N, ⟨few, _⟩, ref, yes⟩ := blames_in_order A.model u hA.before (hx _) (hy _)
  have sizeν : K ν := few.elim (fun q => q ▸ hK.one) (fun q => q ▸ hK.two)
  have blame := final _ (hK.sum size sizeν) _ Sum.inl inl_inj rfl N ref
  have h := (iff_of_eq (clear.trans blame.symm)).mpr ⟨_, ⟨_, rfl, rfl⟩, yes r⟩
  obtain ⟨_, ⟨_, rfl, rfl⟩, h⟩ := h
  exact clearing_clears A.model (.inl .y) u r _ h

section

variable {U : Type} {u : U}

/-- What a stage of the chain needs for the next step: `x` is before `y`, and both have a value
other than the actual one. -/
def Stage.Ready (u : U) (A : Stage U) : Prop :=
  A.model.rank A.x < A.model.rank A.y ∧ (∃ a, a ≠ A.model.actual u A.x) ∧
    ∃ b, b ≠ A.model.actual u A.y

/-- **One step of the chain.** The next model can have either verdict. -/
theorem Stage.Ready.step {A : Stage U} (h : A.Ready u) (r : Reading) (yes : Prop) :
    ∃ B : Stage U, B.Ready u ∧ A.Next B ∧ (Productive r B.model u B.x B.y ↔ yes) := by
  obtain ⟨κ, W, M, x, y⟩ := A
  obtain ⟨before, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have ready : ∀ {ν : Type} {V' : ν → Type} (N : Model U (κ ⊕ ν) (Sum.elim W V')),
      Refines (Sum.inl (α := κ)) N M → N.rank (.inl x) < N.rank (.inl y) →
      Stage.Ready u ⟨κ ⊕ ν, Sum.elim W V', N, .inl x, .inl y⟩ := fun N ref l =>
    ⟨l, ⟨a, fun q => ha (q.trans (ref.actual u x))⟩, ⟨b, fun q => hb (q.trans (ref.actual u y))⟩⟩
  by_cases q : yes
  · obtain ⟨ν, V', N, ⟨few, l⟩, ref, h⟩ := blames_in_order M u before ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨_, ready N ref l, .mk M N x y ref (at_most_two few), ⟨fun _ => q, fun _ => h r⟩⟩
  · exact ⟨_, ready _ (clearing_refines M y) ((addTwo_order M y _ _ _).mpr before),
      .mk M _ x y (clearing_refines M y) (at_most_two (.inr rfl)),
      ⟨fun h => absurd h (clearing_clears M y u r x), fun h => absurd h q⟩⟩

/-- The stages of the chain. -/
noncomputable def chain (r : Reading) (A : {A : Stage U // A.Ready u}) :
    Nat → {A : Stage U // A.Ready u}
  | 0 => A
  | n + 1 => ⟨((chain r A n).2.step r (n % 2 = 0)).choose,
      ((chain r A n).2.step r (n % 2 = 0)).choose_spec.1⟩

end

/-- **The verdict can alternate forever.** -/
theorem productive_alternates : ProductiveAlternates := by
  intro U A u r before hx hy
  let start : {A : Stage U // A.Ready u} := ⟨A, before, hx, hy⟩
  exact ⟨fun n => (chain r start n).1, rfl, fun n =>
    ((chain r start n).2.step r (n % 2 = 0)).choose_spec.2⟩

end WhichStep.Structural
