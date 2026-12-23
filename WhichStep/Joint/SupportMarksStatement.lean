module

public import WhichStep.Joint.ListStatement

/-! # The marks depend only on which tokens are possible

* `SupportOnly`: two kernels with the same possible tokens have the same marks.
* `RareToken`: each of the two marks can change when one impossible token becomes a rare one.
* `EqualRows`: a decoding rule that reads only the probabilities and the noise answers equal rows
  alike. The general class of samplers does not have to.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

/-- **Only the support counts.** If the same tokens are possible after every history, then both
marks agree, for every group, history and budget. -/
def SupportOnly : Prop :=
  ∀ {V : Type} {T : ℕ} {K K' : TokenKernel V} (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)), (∀ h a, 0 < K h a ↔ 0 < K' h a) → ∀ (n : ℕ) (h : List V) (k : ℕ),
      (Force K s g D n h k ↔ Force K' s g D n h k) ∧ (Can K s g D n h k ↔ Can K' s g D n h k)

/-- **A rare token matters.** Two bits are drawn and success means that both are one. Every bit is
zero for certain, except that after a first one the second bit is one with probability `1 - e`. The
record is `0 0`.

* If zero is impossible after a first one (`e = 0`), then `Force` holds for the first step. If zero
  is possible there, however rare, then `Force` fails.
* If one is impossible after a first one (`e = 1`), then `Can` fails for the first step. If one is
  possible there, however rare, then `Can` holds. -/
def RareToken : Prop :=
  let g : List Bool → Bool := fun h => h.getD 0 false && h.getD 1 false
  let K (e : ℝ) : TokenKernel Bool := fun h b =>
    if h = [true] then (if b then 1 - e else e) else if b then 0 else 1
  let s : Fin 2 → Bool := fun _ => false
  Force (K 0) s g {0} 2 [] 1 ∧ ¬ Can (K 1) s g {0} 2 [] 1 ∧
    ∀ e, 0 < e → e < 1 → ¬ Force (K e) s g {0} 2 [] 1 ∧ Can (K e) s g {0} 2 [] 1

/-- **Equal rows.** Suppose that a sampler answers by a rule `F` that reads the probabilities of the
current row and the noise of the current step. Then it gives the same answer after two histories of
the same length with equal rows. For two fair bits with the record `0 0`, some sampler answers
differently after the histories `0` and `1` with positive probability given the run. -/
def EqualRows : Prop :=
  (∀ {V Ω : Type} [Inhabited V] {T : ℕ} (K : TokenKernel V) (F : (V → ℝ) → Ω → V)
    (w : Fin T → Ω) (h h' : List V), h.length = h'.length → K h = K h' →
      response (fun h => F (K h)) w h = response (fun h => F (K h)) w h') ∧
  PossibleOnRun (fun _ _ => 1 / 2) (fun _ : Fin 2 => false) fun u => u [false] ≠ u [true]

end WhichStep.Joint
