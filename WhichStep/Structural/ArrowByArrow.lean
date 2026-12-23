module

public import WhichStep.Structural.Detours

/-! # Changes that travel arrow by arrow

Some theories follow a change arrow by arrow. Each time a variable reads another one, it reads
either the changed or the actual value. Such a theory never blames a bystander on its own
(`no_network_of_finiteBefore`). The variables may have equal ranks, and only finitely many variables
come before each one.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ}

/-- **Changes that travel arrow by arrow.** Let only finitely many variables come before each
variable, and let `x` be a bystander for `y`. Give `x` any value, and recompute all other
variables in order. When `k` reads `j`, it reads the recomputed value if `fresh k j`, and the
actual value if not. This choice is free for each pair. Then the recomputed value of `y` is its
actual value. The variables may have equal ranks. -/
theorem recomputed_actual (fin : FiniteBefore N) (hb : Bystander N u x y)
    (fresh : κ → κ → Prop) (c : (k : κ) → W k)
    (step : ∀ k, k ≠ x →
      c k = N.eqn u k (fun j _ => if fresh k j then c j else N.actual u j)) :
    c y = N.actual u y := by
  have key : ∀ r k, N.rank k = r → PossibleFrom N u (fun k => k = x) k (c k) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hk
      by_cases q : k = x
      · exact .given _ _ q
      · rw [step k q]
        refine .step k id _ (fun j hj => ?_)
        by_cases m : fresh k j
        · simp only [m, ite_true]; exact ih _ (hk ▸ hj) j rfl
        · simp only [m, ite_false]; exact spread_actual (fun _ f => f.elim) j
  exact Classical.byContradiction fun off =>
    bystander_cannot_reach fin hb ⟨c y, key _ y rfl, off⟩

/-- **Theories built on causal networks spare bystanders.** This is `no_network` for models in
which variables may have equal ranks, as long as only finitely many variables come before each
one. -/
theorem no_network_of_finiteBefore (fin : FiniteBefore N) (hb : Bystander N u x y)
    (n : κ → κ → Prop) (c : (k : κ) → W k) : ¬ Network N u x y n c := by
  intro h
  have key : ∀ r k, N.rank k = r → (k = x ∨ ∃ j, n j k) →
      PossibleFrom N u (fun k => k = x) k (c k) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hk hn
      by_cases q : k = x
      · exact .given _ _ q
      · rw [h.contrast k (hn.resolve_left q)]
        refine .step k id _ (fun j hj => ?_)
        by_cases m : n j k
        · simp only [m, ite_true]; exact ih _ (hk ▸ hj) j rfl (h.start j k m)
        · simp only [m, ite_false]; exact spread_actual (fun _ f => f.elim) j
  exact bystander_cannot_reach fin hb ⟨c y, key _ y rfl (.inr h.arrives), h.differs⟩

end

end WhichStep.Structural
