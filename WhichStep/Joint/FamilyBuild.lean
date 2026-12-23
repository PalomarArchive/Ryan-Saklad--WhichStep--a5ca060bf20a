module

public import WhichStep.Joint.FamilyNecessary

/-! # One refinement attains every feasible request -/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {V : Type} {T : ℕ} {g : List V → Bool} {v : Version} {u : List V → V}

namespace Families

variable {L : (List V → V) → Family T}

def target (v : Version) (g : List V → Bool) (L : (List V → V) → Family T)
    (u : List V → V) (z : Option (Fin T)) : Prop :=
  z = none ∧ FamilyRule v g (L u) u

/-- Use the requested family at the feasible tables. Fill all remaining
outcomes at every table with all preceding singleton variables. -/
def ask (v : Version) (g : List V → Bool) (L : (List V → V) → Family T)
    (u : List V → V) (z : Option (Fin T)) (D : Option (Fin T) → Prop) : Prop :=
  (target v g L u z ∧ ∃ C, L u C ∧ D = group C) ∨
    (¬ target v g L u z ∧ ∃ i, (model T g).rank i < (model T g).rank z ∧ D = fun k => k = i)

theorem choice (good : ∀ u, ProperFamily (L u)) :
    CauseChoice (model T g) (ask v g L) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro t z D (⟨⟨rfl, _⟩, C, _, rfl⟩ | ⟨_, i, lt, rfl⟩) j h
    · cases j with
      | none => exact False.elim h
      | some k => exact k.isLt
    · exact h ▸ lt
  · rintro t z D (⟨_, C, mem, rfl⟩ | ⟨_, i, _, rfl⟩)
    · obtain ⟨i, hi⟩ := (good t).1 C mem
      exact ⟨some i, hi⟩
    · exact ⟨i, rfl⟩
  · rintro t z D E (⟨a, C, mem, rfl⟩ | ⟨a, i, _, rfl⟩)
      (⟨b, B, mem', rfl⟩ | ⟨b, j, _, rfl⟩) sub k h
    · cases k with
      | none => exact False.elim h
      | some l =>
        have rev := (good t).2 C B mem mem' (fun {x} hx => sub (some x) hx)
        exact rev h
    · exact (b a).elim
    · exact (a b).elim
    · exact h.trans (sub i rfl).symm

theorem meets (t : List V → V) (z : Option (Fin T)) (D : Option (Fin T) → Prop)
    (before : ∀ j, D j → (model T g).rank j < (model T g).rank z)
    (p : Passes (model T g) t (Keeps (model T g) t z) D) :
    ∃ E, ask v g L t z E ∧ (∀ j, E j → D j) ∧ (v = .modified ∨ ∃ i, E = fun k => k = i) := by
  classical
  by_cases yes : target v g L t z
  · obtain ⟨rfl, rule⟩ := yes
    let C := Finset.univ.filter fun i : Fin T => D (some i)
    have mem (i : Fin T) : i ∈ C ↔ D (some i) := by simp [C]
    have pass : Pass g C t := by
      apply passes_mono _ _ _ _ p
      rintro (_ | i) hi
      · exact False.elim (Nat.lt_irrefl _ (before none hi))
      · exact (mem i).mpr hi
    obtain ⟨E, e, sub, size⟩ := rule.2 C pass
    refine ⟨group E, .inl ⟨⟨rfl, rule⟩, E, e, rfl⟩, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact False.elim hi
      · exact (mem i).mp (sub hi)
    · rcases size with mod | ⟨i, rfl⟩
      · exact .inl mod
      · exact .inr ⟨some i, group_singleton i⟩
  · obtain ⟨i, hi, _⟩ := Version.member (v := .modified) p
      (fun h => Nat.lt_irrefl _ (before z h))
    exact ⟨fun k => k = i, .inr ⟨yes, i, before i hi, rfl⟩, fun _ h => h ▸ hi, .inr ⟨i, rfl⟩⟩

theorem meets_older (older : v ≠ .modified) (t : List V → V)
    (z : Option (Fin T)) (D : Option (Fin T) → Prop)
    (before : ∀ j, D j → (model T g).rank j < (model T g).rank z)
    (p : Passes (model T g) t (Keeps (model T g) t z) D) :
    ∃ i, D i ∧ ask v g L t z (fun k => k = i) := by
  obtain ⟨E, e, sub, size⟩ := meets (L := L) (v := v) t z D before p
  obtain ⟨i, rfl⟩ := size.resolve_left older
  exact ⟨i, sub i rfl, e⟩

theorem single (t : List V → V) (z : Option (Fin T)) (D : Option (Fin T) → Prop)
    (request : ask .original g L t z D) : ∃ i, D = fun k => k = i := by
  rcases request with ⟨⟨_, rule⟩, C, mem, rfl⟩ | ⟨_, i, _, rfl⟩
  · obtain ⟨i, rfl⟩ := rule.1 rfl C mem
    exact ⟨some i, group_singleton i⟩
  · exact ⟨i, rfl⟩

theorem build [Nontrivial V] (v : Version) (g : List V → Bool) (L : (List V → V) → Family T)
    (good : ∀ u, ProperFamily (L u)) :
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ u z (G : Option (Fin T) ⊕ ν → Prop), (∃ i, G (.inl i)) →
          (v.Cause N u G (.inl z) ↔ ∃ D, ask v g L u z D ∧ G = old D) := by
  cases v with
  | modified =>
    apply (modified_range_iff (model T g) (model_total g) (agent_bound g) step_alternatives
      _ (choice good)).mpr
    intro t z D before p
    obtain ⟨E, e, sub, _⟩ := meets (L := L) (v := .modified) t z D before p
    exact ⟨E, e, sub⟩
  | updated =>
    exact (updated_range_iff (model T g) (model_total g) step_alternatives _ (choice good)).mpr
      (meets_older (by intro h; cases h))
  | original =>
    exact (original_range_iff (model T g) (model_total g) step_alternatives _ (choice good)).mpr
      ⟨single, meets_older (by intro h; cases h)⟩

end Families

/-- Sharpness as an equality of events, before taking any probabilities. -/
theorem family_range : FamilyRange := by
  intro V _ T v g F good
  refine ⟨fun ν W N ref u actual => actual.rule (good u) ref, ?_⟩
  obtain ⟨ν, W, N, ref, realizes⟩ := Families.build v g F good
  refine ⟨ν, W, N, ref, fun u => ⟨fun actual => actual.rule (good u) ref, ?_⟩⟩
  rintro rule G ⟨i, hi⟩
  rw [realizes u none G ⟨some i, hi⟩]
  have yes : Families.target v g F u none := ⟨rfl, rule⟩
  constructor
  · rintro ⟨D, (⟨_, C, c, rfl⟩ | ⟨away, _⟩), rfl⟩
    · exact ⟨C, c, rfl⟩
    · exact (away yes).elim
  · rintro ⟨C, c, rfl⟩
    exact ⟨group C, .inl ⟨yes, C, c, rfl⟩, rfl⟩

end WhichStep.Joint
