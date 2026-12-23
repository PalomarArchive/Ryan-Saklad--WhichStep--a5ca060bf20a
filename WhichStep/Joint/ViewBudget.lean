module

public import WhichStep.Joint.Structure
public import WhichStep.Joint.ViewGame
public import WhichStep.Joint.ViewSupport

/-! # A single answer works at all histories sharing a state -/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {C : Finset (Fin T)} {q : View K}

namespace View

theorem force_mono {n a b : ℕ} {h : List V} (ab : a ≤ b)
    (win : q.force s g C n h a) : q.force s g C n h b :=
  monotone_budget (fun _ _ _ imp yes x ok => imp x (yes x ok)) ab win

theorem can_mono {n a b : ℕ} {h : List V} (ab : a ≤ b)
    (win : q.can s g C n h a) : q.can s g C n h b :=
  monotone_budget (fun _ _ _ imp ⟨x, ok, yes⟩ => ⟨x, ok, imp x yes⟩) ab win

variable [Fintype V] [Inhabited V]

theorem spoiler (hK : IsRowStochastic K) (hs : Observed K s)
    (good : q.sufficient T g) (C : Finset (Fin T)) (B : ℕ) :
    ∃ u, Legal K s u ∧ q.respects u ∧ ∀ k ≤ B, Play u s g C T [] k → q.force s g C T [] k := by
  classical
  let lose := fun (h : List V) a j =>
    ¬ q.force s g C (T - (h.length + 1)) (h ++ [a]) (B - j)
  choose answer legal best using fun h => select_child (q.permitted s h) (lose h)
    (q.exists_permitted hK hs h) (fun _ _ _ le no yes => no
      (force_mono (Nat.sub_le_sub_left le B) yes)) B
  obtain ⟨u, law, tied, chose⟩ := from_states answer legal
  refine ⟨u, law, tied, fun k cap => ?_⟩
  apply compare_games _ _ _ _ _ B _ (Nat.zero_add _) cap
  intro h n j len cost ih win b hb
  have horizon : T - ((q.rep h).length + 1) = n := by rw [q.len]; omega
  have rem : B - (B - j) = j := by omega
  have at_state (a : V) : lose (q.rep h) a (B - j) ↔ ¬ q.force s g C n (h ++ [a]) j := by
    simp only [lose, horizon, rem]
    exact not_congr (same good (by simp [q.len]; omega) (good.2 h a (by omega))).1
  have natural := ih (u h) win
  rw [chose h (by omega)] at natural
  by_contra lost
  have fail := best (q.rep h) (B - j) (Nat.sub_le _ _) ⟨b,
    (compatible (q.fixed h)).mpr hb, (at_state b).mpr lost⟩
  exact (at_state _).mp fail natural

theorem helper (hK : IsRowStochastic K) (hs : Observed K s)
    (good : q.sufficient T g) (C : Finset (Fin T)) (B : ℕ) :
    ∃ u, Legal K s u ∧ q.respects u ∧ ∀ k ≤ B, q.can s g C T [] k → Play u s g C T [] k := by
  let win := fun (h : List V) a j =>
    q.can s g C (T - (h.length + 1)) (h ++ [a]) j
  choose answer legal best using fun h => select_child (q.permitted s h) (win h)
    (q.exists_permitted hK hs h) (fun _ _ _ le => can_mono le) B
  obtain ⟨u, law, tied, chose⟩ := from_states answer legal
  refine ⟨u, law, tied, fun k cap => ?_⟩
  apply compare_games _ _ _ _ _ B _ (Nat.zero_add _) cap
  intro h n j len cost ih reach
  have horizon : T - ((q.rep h).length + 1) = n := by rw [q.len]; omega
  have at_state (a : V) : win (q.rep h) a j ↔ q.can s g C n (h ++ [a]) j := by
    simp only [win, horizon]
    exact (same good (by simp [q.len]; omega) (good.2 h a (by omega))).2
  apply ih (u h)
  rw [chose h (by omega)]
  obtain ⟨b, hb, hit⟩ := reach
  exact (at_state _).mp (best (q.rep h) j cost
    ⟨b, (compatible (q.fixed h)).mpr hb, (at_state b).mpr hit⟩)

end View

theorem view_budget : ViewBudget := by
  intro V _ _ T K hK s hs q g fail good C k
  obtain ⟨sure, pos⟩ := view_support hK q s (Within g C k)
  rw [sure, pos]
  constructor
  · constructor
    · intro all
      obtain ⟨t, law, tied, bad⟩ := View.spoiler hK hs good C k
      exact bad k le_rfl ((play_iff_within law fail C k).mpr (all t law tied))
    · intro win t law tied
      exact (play_iff_within law fail C k).mp ((View.between law tied).1 win)
  · constructor
    · rintro ⟨t, law, tied, hit⟩
      exact (View.between law tied).2 ((play_iff_within law fail C k).mpr hit)
    · intro win
      obtain ⟨t, law, tied, hit⟩ := View.helper hK hs good C k
      exact ⟨t, law, tied, (play_iff_within law fail C k).mp (hit k le_rfl win)⟩

end WhichStep.Joint
