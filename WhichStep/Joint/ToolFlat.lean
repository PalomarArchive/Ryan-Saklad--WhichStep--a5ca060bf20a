module

public import WhichStep.Joint.Structure
public import WhichStep.Joint.ToolReplay

/-! # Worked example, part II. The flat structural model

For the sampler that keeps the later bits, the factual context is the all-zero
response table. The modified definition blames the pair B,C. Both older
definitions blame the two singletons B and C. A is a bystander.
-/

@[expose] public section

namespace WhichStep.Joint.Tool

open Basic.Sequence Structural

abbrev Step := Option (Fin 3)
abbrev Values := Value Bool (T := 3)
abbrev Context := List Bool → Bool
abbrev flat := model 3 success
abbrev A : Step := some 0
abbrev B : Step := some 1
abbrev C : Step := some 2
abbrev Y : Step := none
def zeros : Context := fun _ => false

theorem same_context (w : Fin 3 → Bool) (run : rollout (sample false) [] 3 w = failed) :
    response (sample false) w = zeros := by
  rw [(tape false w run).1]
  funext h
  unfold response
  split <;> rfl

def bit (d : Act Values) (i : Fin 3) : Bool := (d (some i)).getD false

theorem flat_input (d : Act Values) (i : Fin 3) :
    flat.solve zeros d (some i) = bit d i := by
  rw [Model.solve]
  rfl

theorem flat_output (d : Act Values) :
    flat.solve zeros d Y = (d Y).getD (bit d 1 && bit d 2) := by
  rw [Model.solve]
  change (d Y).getD (flat.solve zeros d B && flat.solve zeros d C) = _
  rw [flat_input, flat_input]

theorem flat_actual : flat.actual zeros Y = false := flat_output _

theorem flat_step (i : Fin 3) : flat.actual zeros (some i) = false := flat_input _ i

/-- Which groups pass the modified test at the recorded table? -/
theorem flat_passes (D : Step → Prop) (hy : ¬ D Y) :
    Version.modified.Passes flat zeros D Y ↔ D B ∧ D C := by
  constructor
  · rintro ⟨d, budget, ne⟩
    change flat.solve zeros d Y ≠ flat.actual zeros Y at ne
    have out : d Y = none := ((budget Y).resolve_left hy).resolve_right fun h =>
      ne (flat.solve_set h)
    rw [flat_output, flat_actual, out] at ne
    have needed (i : Fin 3) (hi : ¬ D (some i)) : bit d i = false := by
      unfold bit
      rcases (budget _).resolve_left hi with e | e
      · rw [e]; rfl
      · rw [e, flat_step]; rfl
    constructor
    · by_contra absent
      rw [needed 1 absent] at ne
      exact ne rfl
    · by_contra absent
      rw [needed 2 absent, Bool.and_false] at ne
      exact ne rfl
  · rintro ⟨hb, hc⟩
    let d : Act Values
      | none => none
      | some i => if i = 0 then none else some true
    refine ⟨d, ?_, ?_⟩
    · rintro (_ | i)
      · exact .inr (.inl rfl)
      fin_cases i
      · exact .inr (.inl rfl)
      · exact .inl hb
      · exact .inl hc
    · change flat.solve zeros d Y ≠ flat.actual zeros Y
      rw [flat_output, flat_actual]
      exact Bool.false_ne_true.symm

theorem flat_modified (D : Step → Prop) :
    Version.modified.Cause flat zeros D Y ↔ D = fun i => i = B ∨ i = C := by
  constructor
  · rintro ⟨hy, p, least⟩
    obtain ⟨b, c⟩ := (flat_passes D hy).mp p
    let E := fun i : Step => i = B ∨ i = C
    have sub : ∀ i, E i → D i := by
      rintro _ (rfl | rfl)
      · exact b
      · exact c
    have q := (flat_passes E (by simp [E, Y, B, C])).mpr ⟨.inl rfl, .inr rfl⟩
    exact funext fun i => propext ⟨least E sub q i, sub i⟩
  · rintro rfl
    let E := fun i : Step => i = B ∨ i = C
    have hy : ¬ E Y := by simp [E, Y, B, C]
    refine ⟨hy, (flat_passes E hy).mpr ⟨.inl rfl, .inr rfl⟩, ?_⟩
    intro F sub p
    obtain ⟨b, c⟩ := (flat_passes F fun h => hy (sub _ h)).mp p
    rintro _ (rfl | rfl)
    · exact b
    · exact c

theorem request_spared (v : Version) : ¬ v.Blames flat zeros A Y := by
  apply Version.spares
  intro d e eq
  rw [flat_output, flat_output, eq Y (by decide)]
  unfold bit
  rw [eq B (by decide), eq C (by decide)]

/-- Both earlier versions permit forcing the other input to true. The result
is still false under every reset returning the candidate to false. -/
theorem flat_updated (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    Version.updated.Cause flat zeros (fun k => k = some i) Y := by
  let w : Act Values
    | none => none
    | some j => if j = i then none else some true
  let D := fun k : Step => k = some i
  have others : ∀ k, D k ∨ k = Y → w k = none := by
    rintro _ (rfl | rfl)
    · simp [w]
    · rfl
  have changes : ∃ c, flat.solve zeros (setGroup D c w) Y ≠ flat.actual zeros Y := by
    refine ⟨assign success (fun _ => true), ?_⟩
    rw [flat_output, flat_actual]
    rcases hi with rfl | rfl <;>
      simp [bit, setGroup, D, assign, w, Y, Option.getD] <;> exact Bool.false_ne_true.symm
  have safe (P Z : Step → Prop) :
      flat.solve zeros (reset flat zeros D w P Z) Y = flat.actual zeros Y := by
    let d := reset flat zeros D w P Z
    have dx : bit d i = false := by
      have set : d (some i) = some (flat.actual zeros (some i)) := reset_group (C := D) rfl
      unfold bit
      rw [set, flat_step]
      rfl
    have hy : ¬ D Y := by simp [D, Y]
    have free : w Y = none := rfl
    change flat.solve zeros d Y = flat.actual zeros Y
    by_cases z : Z Y
    · exact flat.solve_set (reset_back hy free z)
    have dy : d Y = none := reset_free hy free z
    rw [flat_output, flat_actual, dy]
    rcases hi with rfl | rfl
    · rw [dx]; rfl
    · rw [dx, Bool.and_false]; rfl
  exact (Version.single (by simp [Y])).mpr
    ⟨w, ⟨others, changes, safe (fun _ => True)⟩, safe⟩

theorem flat_older (v : Version) (older : v ≠ .modified) (D : Step → Prop) :
    v.Cause flat zeros D Y ↔ (D = fun k => k = B) ∨ (D = fun k => k = C) := by
  have singleton (i : Fin 3) (hi : i = 1 ∨ i = 2) :
      v.Cause flat zeros (fun k => k = some i) Y := by
    have h := flat_updated i hi
    cases v with
    | modified => exact (older rfl).elim
    | updated => exact h
    | original => exact (Version.single (by simp [Y])).mpr (original_of_updated h.2.1)
  have b := singleton 1 (.inl rfl)
  have c := singleton 2 (.inr rfl)
  constructor
  · intro h
    obtain ⟨(_ | i), mem, _⟩ := Version.member h.2.1 h.1
    · exact (h.1 mem).elim
    fin_cases i
    · exact (request_spared v ⟨D, h, mem⟩).elim
    · exact .inl (h.alone mem b.2.1)
    · exact .inr (h.alone mem c.2.1)
  · rintro (rfl | rfl)
    · exact b
    · exact c

end WhichStep.Joint.Tool
