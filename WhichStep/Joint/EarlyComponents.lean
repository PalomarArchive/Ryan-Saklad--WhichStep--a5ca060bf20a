module

public import WhichStep.Joint.BackwardPassVectors
public import WhichStep.Joint.EarlyComponentsStatement

/-! # The reachable histories are exactly the union of the selected groups

On a cut edge, the incoming history must be active and its answer must agree with
the edge. On any other possible edge, taking that edge is independent of the draw.
The parent of a choice belongs to a strictly earlier step, so the special answers
determine activation by induction on depth.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyComponents

open EarlyProfiles
open scoped Classical

namespace CutTree

variable {V : Type} {T : ℕ} (P : CutTree V T)
  {p : Point V T} {b : V} {k : ℕ} {x : Fin k → V}

theorem owner_snoc (i : Fin T) (y : Fin i → V) (a : V) :
    P.owner (i.val + 1) (Fin.snoc (α := fun _ => V) y a) =
      if P.choice ⟨i, y⟩ ∧ a ≠ P.s i then some (⟨i, y⟩, a) else P.owner i y := by
  rw [owner]
  simp [i.isLt]

/-- A component named by an answer starts strictly after its step, on a nonheld edge. -/
theorem owner_earlier (eq : P.owner k x = some (p, b)) : p.1.val < k ∧ b ≠ P.s p.1 := by
  induction k with
  | zero => simp [owner] at eq
  | succ k ih =>
    rw [owner] at eq
    split at eq
    · dsimp only at eq
      split at eq
      · next edge =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ⟨Nat.lt_succ_self _, edge.2⟩
      · exact (ih eq).imp_left Nat.lt_succ_of_lt
    · exact (ih eq).imp_left Nat.lt_succ_of_lt

variable [Fintype V] {z w : (i : Fin T) → StepRow V i}

theorem mem_sites : p ∈ P.sites ↔
    p.1.val < P.n ∧ P.choice p ∧ ∃ u ∈ P.Z, p.2 ∈ P.seen u p.1 := by
  simp [sites]

theorem mem_selected :
    some (p, b) ∈ P.selected z ↔ p ∈ P.active z ∧ z p.1 p.2 = b := by
  rw [selected, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (impossible | ⟨q, hq, eq⟩)
    · cases impossible
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact .inr ⟨p, hp, rfl⟩

theorem mem_group {g : Group V T} {y : Fin P.n → V} :
    y ∈ P.group g ↔ P.owner P.n y = g ∧ ∃ u ∈ P.Z, y ∈ P.seen u P.n := by
  simp [group]

/-- Components have disjoint sets of final histories, across all supported draws. -/
theorem disjoint_groups {g g' : Group V T} (ne : g ≠ g') :
    Disjoint (P.group g) (P.group g') := by
  refine Finset.disjoint_left.mpr fun _ a b => ne ?_
  exact ((P.mem_group.mp a).1.symm.trans (P.mem_group.mp b).1)

/-- Every special answer is witnessed by at least one choice in its component. -/
theorem special_bound : P.special.card ≤ P.sites.card :=
  (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le

/-- Each choice adds at most one group to the permanent root group. -/
theorem selected_bound (u : (i : Fin T) → StepRow V i) :
    (P.selected u).card ≤ P.sites.card + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))

private theorem seen_step (u : (i : Fin T) → StepRow V i) (i : Fin T) (y : Fin i → V) (a : V) :
    Fin.snoc (α := fun _ => V) y a ∈ P.seen u (i.val + 1) ↔
      y ∈ P.seen u i ∧ a ∈ nextTokens P.s P.D i (earlyRows P.A P.d P.I u i) y := by
  unfold seen
  rw [incoming, dite_eq_left i.isLt, mem_nextStarts, mem_nextTokens]
  constructor
  · rintro ⟨y', hy, a', ha, eq⟩
    obtain ⟨rfl, rfl⟩ := Fin.snoc_injective2 eq
    exact ⟨hy, ha⟩
  · rintro ⟨hy, ha⟩
    exact ⟨y, hy, a, ha, rfl⟩

private theorem tokens_cut (u : (i : Fin T) → StepRow V i) (i : Fin T) (y : Fin i → V) (a : V)
    (cut : P.choice ⟨i, y⟩ ∧ a ≠ P.s i) :
    a ∈ nextTokens P.s P.D i (earlyRows P.A P.d P.I u i) y ↔ u i y = a := by
  obtain ⟨⟨out, free⟩, ne⟩ := cut
  change i ∉ P.D at out
  change ¬(i ∈ P.I ∧ y ∈ P.A i) at free
  by_cases h : i ∈ P.I
  · simp [mem_nextTokens, out, ne, earlyRows, h, EarlyDefaults.force,
      show y ∉ P.A i from fun hy => free ⟨h, hy⟩, eq_comm]
  · simp [mem_nextTokens, out, ne, earlyRows, h, eq_comm]

private theorem tokens_other (i : Fin T) (y : Fin i → V) (a : V)
    (keep : ¬(P.choice ⟨i, y⟩ ∧ a ≠ P.s i))
    (mem : a ∈ nextTokens P.s P.D i (earlyRows P.A P.d P.I w i) y) :
    a ∈ nextTokens P.s P.D i (earlyRows P.A P.d P.I z i) y := by
  rw [mem_nextTokens] at mem ⊢
  rcases mem with edit | hold | nat
  · exact .inl edit
  · exact .inr (.inl hold)
  by_cases fixed : i ∈ P.I ∧ y ∈ P.A i
  · right; right
    simpa [earlyRows, EarlyDefaults.force, fixed.1, fixed.2] using nat
  · by_cases edit : i ∈ P.D
    · exact .inl edit
    · exact .inr (.inl (Classical.byContradiction fun ne => keep ⟨⟨edit, fixed⟩, ne⟩))

/-- A supported draw reaches a possible history exactly when its component is selected. -/
theorem seen_iff_selected (le : k ≤ P.n) (hw : w ∈ P.Z) (possible : x ∈ P.seen w k) :
    x ∈ P.seen z k ↔ P.owner k x ∈ P.selected z := by
  induction k with
  | zero =>
    have eq : x = Fin.elim0 := Subsingleton.elim _ _
    simp [seen, incoming, eq, owner, selected]
  | succ k ih =>
    by_cases lt : k < T
    · let i : Fin T := ⟨k, lt⟩
      obtain ⟨y, a, rfl⟩ : ∃ (y : Fin i → V) (a : V), Fin.snoc (α := fun _ => V) y a = x :=
        ⟨_, _, Fin.snoc_init_self x⟩
      obtain ⟨parent, edge⟩ := (P.seen_step w i y a).mp possible
      rw [P.seen_step z i y a, P.owner_snoc i y a]
      split
      · next cut =>
        have site : (⟨i, y⟩ : Point V T) ∈ P.sites :=
          P.mem_sites.mpr ⟨le, cut.1, w, hw, parent⟩
        rw [P.tokens_cut z i y a cut, P.mem_selected]
        simp only [active, Finset.mem_filter, site, true_and]
      · next keep =>
        exact (and_iff_left (P.tokens_other i y a keep edge)).trans
          (ih (Nat.le_of_succ_le le) parent)
    · simp [seen, incoming, lt] at possible

/-- At the stopping depth, the ordinary traversal is precisely the union of the groups. -/
theorem exact_groups (hz : z ∈ P.Z) : P.seen z P.n = (P.selected z).biUnion P.group := by
  ext y
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    exact ⟨P.owner P.n y, (P.seen_iff_selected le_rfl hz h).mp h,
      P.mem_group.mpr ⟨rfl, z, hz, h⟩⟩
  · rintro ⟨g, hg, hy⟩
    obtain ⟨rfl, u, hu, h⟩ := P.mem_group.mp hy
    exact (P.seen_iff_selected le_rfl hu h).mpr hg

/-- Activation of a choice is equivalent to selecting its parent component. -/
theorem active_iff_selected (u : (i : Fin T) → StepRow V i) (site : p ∈ P.sites) :
    p ∈ P.active u ↔ P.owner p.1 p.2 ∈ P.selected u := by
  obtain ⟨lt, _, w, hw, possible⟩ := P.mem_sites.mp site
  rw [active, Finset.mem_filter, and_iff_right site]
  exact P.seen_iff_selected lt.le hw possible

/-- Activity at one point depends only on special answers from strictly earlier steps. -/
theorem active_before (q : Point V T)
    (same : ∀ p ∈ P.sites, p.1 < q.1 → ∀ b, some (p, b) ∈ P.special →
      (z p.1 p.2 = b ↔ w p.1 p.2 = b)) :
    q ∈ P.active z ↔ q ∈ P.active w := by
  generalize depth : q.1.val = k
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    by_cases site : q ∈ P.sites
    · rw [P.active_iff_selected z site, P.active_iff_selected w site]
      cases e : P.owner q.1 q.2 with
      | none => simp [selected]
      | some pair =>
        obtain ⟨p, b⟩ := pair
        have parent := (P.owner_earlier e).1
        have special : some (p, b) ∈ P.special :=
          Finset.mem_erase.mpr ⟨by simp, Finset.mem_image.mpr ⟨q, site, e⟩⟩
        rw [P.mem_selected, P.mem_selected]
        by_cases hp : p ∈ P.sites
        · refine and_congr (ih _ (parent.trans_eq depth) p ?_ rfl) (same p hp parent b special)
          exact fun r hr lt => same r hr (lt_trans lt parent)
        · simp [active, hp]
    · simp [active, site]

private theorem active_congr_sites
    (same : ∀ q ∈ P.sites, ∀ a, some (q, a) ∈ P.special → (z q.1 q.2 = a ↔ w q.1 q.2 = a)) :
    P.active z = P.active w :=
  Finset.ext fun q => P.active_before q fun p hp _ => same p hp

/-- The answers used by the finite collection of early choices. -/
def answers (u : (i : Fin T) → StepRow V i) (q : ↥P.sites) : V := u q.val.1 q.val.2

/-- Keep answers at the sites, using the recorded token elsewhere. -/
noncomputable def fill (a : ↥P.sites → V) (i : Fin T) (y : Fin i → V) : V :=
  if h : (⟨i, y⟩ : Point V T) ∈ P.sites then a ⟨⟨i, y⟩, h⟩ else P.s i

theorem fill_at (a : ↥P.sites → V) (q : Point V T) (hq : q ∈ P.sites) :
    P.fill a q.1 q.2 = a ⟨q, hq⟩ := by
  simp [fill, hq]

/-- Activation as a function of only the named choices. -/
noncomputable def live (a : ↥P.sites → V) : Finset ↥P.sites :=
  Finset.univ.filter fun q => q.val ∈ P.active (P.fill a)

/-- Retain an answer's identity only if its group contains a further choice. -/
noncomputable def tag (q : ↥P.sites) (a : V) : Option ↥P.special :=
  if h : some (q.val, a) ∈ P.special then some ⟨some (q.val, a), h⟩ else none

/-- At a blank tag the held answer gives the same activation as any ordinary answer. -/
noncomputable def liveTags (t : ↥P.sites → Option ↥P.special) : Finset ↥P.sites :=
  P.live fun q => match (t q).bind Subtype.val with
    | none => P.s q.val.1
    | some (_, a) => a

/-- Every tag tuple arising from actual answers recovers the same active choices. -/
theorem live_eq (a : ↥P.sites → V) :
    P.live a = P.liveTags (fun q => P.tag q (a q)) := by
  unfold liveTags live
  refine congrArg (fun S : Finset (Point V T) =>
    Finset.univ.filter fun q : ↥P.sites => q.val ∈ S) (P.active_congr_sites ?_)
  intro q hq b hb
  rw [P.fill_at _ q hq, P.fill_at _ q hq]
  obtain ⟨p, _, edge⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb).2
  have ne := (P.owner_earlier edge).2
  by_cases special : some (q, a ⟨q, hq⟩) ∈ P.special
  · simp [tag, special]
  · have diff : a ⟨q, hq⟩ ≠ b := fun eq => special (eq.symm ▸ hb)
    simp [tag, special, diff, ne.symm]

/-- Indexing the selected components by the finite set of choices gives exactly
the same group identifiers as the traversal with all history rows supplied. -/
theorem selected_eq (u : (i : Fin T) → StepRow V i) :
    P.selected u = insert none
      ((P.live (P.answers u)).image fun q => some (q.val, P.answers u q)) := by
  have eq : P.active (P.fill (P.answers u)) = P.active u := by
    apply P.active_congr_sites
    intro q hq a _
    rw [P.fill_at _ q hq]
    rfl
  unfold selected live
  rw [eq]
  congr 1
  ext g
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, (Finset.mem_filter.mp hq).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.val, (Finset.mem_filter.mp hq).2, rfl⟩

end CutTree

end WhichStep.Joint.EarlyComponents
