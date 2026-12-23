module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.FamilyBuild

/-! # Both sampling quantifiers for the complete family of causes -/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

variable {V : Type} {T : ℕ} {g : List V → Bool} {K : TokenKernel V}
    {s : Fin T → V} {v : Version} {F : Family T} {u : List V → V}

theorem family_edits_iff [Inhabited V] (valid : Legal K s u) (fail : g (List.ofFn s) = false) :
    FamilyEdits v s g F u ↔ FamilyRule v g F u := by
  classical
  apply and_congr_right
  intro _
  constructor
  · intro test C pass
    obtain ⟨x, win, covers⟩ := (pass_iff_edited valid fail C).mp pass
    obtain ⟨D, mem, paid, size⟩ := test x win
    exact ⟨D, mem, fun {i} hi => covers i (paid i hi), size⟩
  · intro meet x win
    let C := Finset.univ.filter (Edited s u x)
    have mem (i : Fin T) : i ∈ C ↔ Edited s u x i := by simp [C]
    have p := (pass_iff_edited valid fail C).mpr ⟨x, win, fun i => (mem i).mpr⟩
    obtain ⟨D, h, sub, size⟩ := meet C p
    exact ⟨D, h, fun i hi => (mem i).mp (sub hi), size⟩

theorem family_tests : FamilyTests := by
  intro V _ _ _ T K hK s hs g fail v F good
  obtain ⟨must, ν, W, N, ref, realizes⟩ := family_range v g (fun _ => F) (fun _ => good)
  constructor
  · constructor
    · rintro ⟨ν', W', N', ref', pos⟩
      obtain ⟨t, ok, has⟩ := (possible_iff hK s _).mp pos
      exact ⟨t, ok, (family_edits_iff ok fail).mpr (must ν' W' N' ref' t has)⟩
    · rintro ⟨t, ok, e⟩
      exact ⟨ν, W, N, ref, (possible_iff hK s _).mpr
        ⟨t, ok, (realizes t).mpr ((family_edits_iff ok fail).mp e)⟩⟩
  · constructor
    · rintro ⟨ν', W', N', ref', sure⟩ t ok
      exact (family_edits_iff ok fail).mpr
        (must ν' W' N' ref' t ((sure_iff hK s _).mp sure t ok))
    · intro all
      exact ⟨ν, W, N, ref, (sure_iff hK s _).mpr fun t ok =>
        (realizes t).mpr ((family_edits_iff ok fail).mp (all t ok))⟩

end WhichStep.Joint
