module

public import WhichStep.Replay.PartnerPathStep
public import WhichStep.Replay.PartnerShuffle

/-! # Exact joint label laws from mutually adapted rank paths

Condition on the finite history of labels on both paths. Each new rank has the uniform
law given this history. A shuffle realizes the next joint label law and its inverse
recovers the rank. The construction works at every finite horizon.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

namespace PathLift

variable {m : ℕ}

private theorem prefix_pair (j : ℕ) (z : (Fin m → I) × (Fin m → I)) :
    Prod.map (rankPrefix j) (rankPrefix j) z = (rankPrefix j z.1, rankPrefix j z.2) := rfl

private theorem trim {j k : ℕ} (h : j ≤ k) (x : Fin m → I) :
    rankPrefix j (rankPrefix k x) = rankPrefix j x := by
  funext l
  by_cases t : l.val < j
  · simp only [rankPrefix, t, t.trans_le h, ↓reduceIte]
  · simp only [rankPrefix, t, ↓reduceIte]

private theorem trim_rev {j k : ℕ} (h : j ≤ k) (x : Fin m → I) :
    rankPrefix k (rankPrefix j x) = rankPrefix j x := by
  funext l
  by_cases t : l.val < k
  · simp only [rankPrefix, t, ↓reduceIte]
  have n : ¬ l.val < j := by omega
  simp only [rankPrefix, t, n, ↓reduceIte]

private theorem full (x : Fin m → I) : rankPrefix m x = x := by
  funext j
  exact ite_eq_left j.isLt

private theorem trim_update (i : Fin m) {j : ℕ} (h : j ≤ i.val) (x : Fin m → I) (u : I) :
    rankPrefix j (update x i u) = rankPrefix j x := by
  funext l
  by_cases e : l = i
  · subst l; simp only [rankPrefix, not_lt.mpr h, ↓reduceIte]
  simp only [rankPrefix, update_of_ne e]

private theorem grow (i : Fin m) (x : Fin m → I) :
    update (rankPrefix i x) i (x i) = rankPrefix (i.val+1) x := by
  funext j
  by_cases e : j = i
  · subst j; simp [rankPrefix]
  have test : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp only [update_of_ne e, rankPrefix, test]

private theorem latest (i : Fin m) (x : Fin m → I) : rankPrefix (i.val+1) x i = x i :=
  ite_eq_left (Nat.lt_succ_self _)

private theorem fresh_pair (i : Fin m) {F : (Fin m → I) → (Fin m → I)} (mf : Measurable F)
    (past : ∀ x, F (rankPrefix i x) = F x) :
    MeasurePreserving (fun x : Fin m → I => ((rankPrefix i x, F x), x i)) volume
      (((volume : Measure (Fin m → I)).map (fun x => (rankPrefix i x, F x))).prod volume) := by
  refine ⟨((measurable_rankPrefix _).prodMk mf).prodMk (measurable_pi_apply i), ?_⟩
  have law := observe (measurable_rankPrefix i) (measurable_pi_apply i) (fresh i).map_eq
    (measurable_id.prodMk mf)
  simp only [id_eq, Function.comp_def, past] at law
  exact law

private theorem step_preserving (i : Fin m) {F : (Fin m → I) → (Fin m → I)} (mf : Measurable F)
    (past : ∀ x, F (rankPrefix i x) = F x)
    (law : (volume : Measure (Fin m → I)).map F = (volume : Measure (Fin m → I)).map (rankPrefix i))
    {τ : ((Fin m → I) × (Fin m → I)) → I → I} (mt : Measurable (uncurry τ))
    (ht : ∀ z, volume.map (τ z) = volume) :
    (volume : Measure (Fin m → I)).map (fun x => update (F x) i (τ (rankPrefix i x, F x) (x i))) =
      (volume : Measure (Fin m → I)).map (rankPrefix (i.val + 1)) := by
  have marg : MeasurePreserving Prod.snd
      ((volume : Measure (Fin m → I)).map (fun x => (rankPrefix i x, F x)))
      ((volume : Measure (Fin m → I)).map (rankPrefix i)) :=
    ⟨measurable_snd, by
      rw [Measure.map_map measurable_snd ((measurable_rankPrefix _).prodMk mf)]
      exact law⟩
  have pair := (marg.skew_product mt (ae_of_all _ ht)).comp (fresh_pair i mf past)
  have upd : Measurable (fun p : (Fin m → I) × I => update p.1 i p.2) := measurable_update'
  have eq := congrArg (Measure.map (fun p : (Fin m → I) × I => update p.1 i p.2))
    (pair.map_eq.trans (fresh i).map_eq.symm)
  rw [Measure.map_map upd pair.measurable, Measure.map_map upd (fresh i).measurable] at eq
  simpa only [Function.comp_def, grow] using eq

variable {B : Type}
  {label : I → B}

/-- The label of each coordinate of both paths. -/
def labels (l : I → B) (z : (Fin m → I) × (Fin m → I)) : (Fin m → B) × (Fin m → B) :=
  ((fun i => l (z.1 i)), (fun i => l (z.2 i)))

private theorem meas_labels [MeasurableSpace B] (ml : Measurable label) :
    Measurable (labels (m := m) label) :=
  (Measurable.of_eval fun i => ml.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (Measurable.of_eval fun i => ml.comp ((measurable_pi_apply i).comp measurable_snd))

private theorem write_labels (i : Fin m) (x y : Fin m → I) (a b : I) :
    labels label (update x i a, update y i b) =
      (update (labels label (x,y)).1 i (label a), update (labels label (x,y)).2 i (label b)) := by
  ext j <;> by_cases e : j = i <;> simp [labels, e]

/-- Both paths have a fresh uniform rank conditional on both full prefixes. -/
def FreshRanks (ρ : Measure ((Fin m → I) × (Fin m → I))) : Prop :=
  ∀ i : Fin m,
    let P := Prod.map (rankPrefix i.val) (rankPrefix i.val)
    ρ.map (fun z => (P z, z.1 i)) = (ρ.map P).prod volume ∧
    ρ.map (fun z => (P z, z.2 i)) = (ρ.map P).prod volume

variable {ρ : Measure ((Fin m → I) × (Fin m → I))} [IsProbabilityMeasure ρ] [MeasurableSpace B]

/-- A transformation up to time t preserves the uniform law on the first t coordinates,
matches the prescribed joint labels and admits an inverse from every shorter prefix. -/
structure Matched (ρ : Measure ((Fin m → I) × (Fin m → I))) (l : I → B)
    (t : ℕ) (F S : (Fin m → I) → (Fin m → I)) : Prop where
  mf : Measurable F
  ms : Measurable S
  adapted : ∀ j ≤ t, ∀ x, rankPrefix j (F (rankPrefix j x)) = rankPrefix j (F x)
  inverse : ∀ j ≤ t, ∀ x, rankPrefix j (S (rankPrefix j (F x))) = rankPrefix j x
  padded : ∀ x, rankPrefix t (F x) = F x
  law : (volume : Measure (Fin m → I)).map F = (volume : Measure (Fin m → I)).map (rankPrefix t)
  joint : (volume : Measure (Fin m → I)).map (fun x => labels l (rankPrefix t x, F x)) =
    ρ.map (labels l ∘ Prod.map (rankPrefix t) (rankPrefix t))

private theorem start (ρ : Measure ((Fin m → I) × (Fin m → I))) [IsProbabilityMeasure ρ]
    (l : I → B) :
    Matched ρ l 0 (rankPrefix 0) (rankPrefix 0) := by
  refine ⟨measurable_rankPrefix _, measurable_rankPrefix _, ?_, ?_, trim le_rfl, rfl, ?_⟩
  · intro j h x
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp only [trim le_rfl]
  · intro j h x
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp only [trim le_rfl]
  · have ez : rankPrefix (m := m) 0 = fun _ _ => 0 := by
      funext x i; simp [rankPrefix]
    simp [ez, Function.comp_def, Prod.map, Measure.map_const]

variable [Fintype B] [MeasurableSingletonClass B]

private theorem advance (i : Fin m) (ml : Measurable label) (hs : HasShuffle label)
    (hρ : FreshRanks ρ) {F S : (Fin m → I) → (Fin m → I)} (M : Matched ρ label i F S) :
    ∃ F' S', Matched ρ label (i.val + 1) F' S' := by
  let P := Prod.map (rankPrefix (m := m) i.val) (rankPrefix (m := m) i.val)
  have mp : Measurable P := (measurable_rankPrefix _).prodMap (measurable_rankPrefix _)
  have ml' := meas_labels (m := m) ml
  have mx : Measurable (fun z : (Fin m → I) × (Fin m → I) => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have my : Measurable (fun z : (Fin m → I) × (Fin m → I) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  obtain ⟨T, U, mt, mu, law, inv, mass⟩ :=
    shuffle_step (ρ := ρ) (ml'.comp mp) mx my ml hs (observe mp mx (hρ i).1 ml')
      (observe mp my (hρ i).2 ml')
  let J (x : Fin m → I) := (rankPrefix i x, F x)
  let K (y : Fin m → I) := (rankPrefix i (S (rankPrefix i y)), rankPrefix i y)
  let F' (x : Fin m → I) := update (F x) i (T (labels label (J x)) (x i))
  let S' (y : Fin m → I) := update (K y).1 i (U (labels label (K y)) (y i))
  have past (x : Fin m → I) : F (rankPrefix i x) = F x := by
    simpa only [M.padded] using M.adapted i le_rfl x
  have mj : Measurable J := (measurable_rankPrefix _).prodMk M.mf
  have mk : Measurable K :=
    ((measurable_rankPrefix _).comp (M.ms.comp (measurable_rankPrefix _))).prodMk
      (measurable_rankPrefix _)
  have upd : Measurable (fun p : (Fin m → I) × I => update p.1 i p.2) := measurable_update'
  have pref (j : ℕ) (h : j ≤ i.val) (x : Fin m → I) :
      rankPrefix j (F' x) = rankPrefix j (F x) := trim_update i h _ _
  have fixed (x : Fin m → I) : rankPrefix (i.val+1) (F' x) = F' x := by
    unfold F'
    funext j
    by_cases e : j = i
    · subst j; rw [latest]
    by_cases t : j.val < i.val + 1
    · simp only [rankPrefix, t, ↓reduceIte]
    have n : ¬ j.val < i.val := by omega
    have zero := congrFun (M.padded x) j
    simpa only [rankPrefix, t, n, update_of_ne e, ↓reduceIte] using zero
  refine ⟨F', S', upd.comp (M.mf.prodMk (mt.comp
    ((ml'.comp mj).prodMk (measurable_pi_apply i)))), upd.comp (mk.fst.prodMk
    (mu.comp ((ml'.comp mk).prodMk (measurable_pi_apply i)))), ?_, ?_, fixed, ?_, ?_⟩
  · intro j h x
    rcases Nat.eq_or_lt_of_le h with rfl | hj
    · rw [fixed, fixed]
      simp only [F', J, trim (Nat.le_succ _), latest]
      have prev : F (rankPrefix (i.val+1) x) = F x := by
        rw [← past, trim (Nat.le_succ _), past]
      rw [prev]
    · rw [pref _ (Nat.le_of_lt_succ hj), pref _ (Nat.le_of_lt_succ hj)]
      exact M.adapted _ (Nat.le_of_lt_succ hj) x
  · intro j h x
    rcases Nat.eq_or_lt_of_le h with rfl | hj
    · have eq : K (F' x) = J x := by
        unfold K J
        rw [pref _ le_rfl, M.inverse _ le_rfl, M.padded]
      rw [fixed]
      unfold S'
      rw [eq, show F' x i = T (labels label (J x)) (x i) from update_self .., inv]
      change rankPrefix _ (update (rankPrefix i x) i (x i)) = _
      rw [grow, trim le_rfl]
    · have le := Nat.le_of_lt_succ hj
      unfold S' K
      simp only [trim_update i le, pref j le, trim le, trim_rev le]
      exact M.inverse j le x
  · exact step_preserving i M.mf past M.law (τ := fun z => T (labels label z))
      (mt.comp (ml'.prodMap measurable_id)) (fun z => law _)
  · have freshJ := fresh_pair i M.mf past
    have obs := observe mj (measurable_pi_apply i) freshJ.map_eq ml'
    have joint : (volume : Measure (Fin m → I)).map (labels label ∘ J) =
        ρ.map (labels label ∘ P) := M.joint
    rw [joint] at obs
    let e (z : ((Fin m → B) × (Fin m → B)) × I) := (z.1, label z.2, label (T z.1 z.2))
    have me : Measurable e := measurable_fst.prodMk
      ((ml.comp measurable_snd).prodMk (ml.comp mt))
    let f (z : ((Fin m → B) × (Fin m → B)) × B × B) := (update z.1.1 i z.2.1, update z.1.2 i z.2.2)
    have mf : Measurable f := measurable_of_countable _
    have eq := (congrArg (Measure.map e) obs).trans mass
    have m₁ : Measurable (fun z => (labels label (J z), z i)) :=
      (ml'.comp mj).prodMk (measurable_pi_apply i)
    have m₂ : Measurable (fun z => ((labels label ∘ P) z, label (z.1 i), label (z.2 i))) :=
      (ml'.comp mp).prodMk ((ml.comp mx).prodMk (ml.comp my))
    rw [Measure.map_map me m₁] at eq
    have step := congrArg (Measure.map f) eq
    rw [Measure.map_map mf (me.comp m₁), Measure.map_map mf m₂] at step
    simpa only [Function.comp_def, f, e, F', J, P, prefix_pair, ← write_labels, grow] using step

/-- Every finite label map admitting one-step shuffles admits a biadapted graph
realization of the joint label law of a pair of paths with conditionally uniform ranks. -/
theorem match_paths (ml : Measurable label) (hs : HasShuffle label)
    (hρ : FreshRanks ρ) :
    ∃ q, PartnerPlan m rankPrefix volume volume q ∧
      q.map (labels label) = ρ.map (labels label) := by
  have aux (t : ℕ) (h : t ≤ m) : ∃ F S, Matched ρ label t F S := by
    induction t with
    | zero => exact ⟨_, _, start ρ label⟩
    | succ t ih =>
      obtain ⟨F, S, M⟩ := ih (Nat.le_of_succ_le h)
      exact advance ⟨t,h⟩ ml hs hρ M
  obtain ⟨F, S, M⟩ := aux m le_rfl
  refine ⟨(volume : Measure (Fin m → I)).map (fun x => (x, F x)), ⟨fun j x => rankPrefix j (F x),
    fun j y => rankPrefix j (S y), fun j => (measurable_rankPrefix j).comp M.mf,
    fun j => (measurable_rankPrefix j).comp M.ms, ?_, ?_, ?_⟩, ?_⟩
  · have eq : rankPrefix (m := m) m = id := funext full
    simp only [eq, id_eq, M.law, Measure.map_id]
  · simp only [full]
  · intro i hi
    exact ae_of_all _ fun x => by
      simp only [full]
      exact ⟨M.adapted i hi x, M.inverse i hi x⟩
  · have mg : Measurable (fun x => (x, F x)) := measurable_id.prodMk M.mf
    rw [Measure.map_map (meas_labels ml) mg]
    simpa only [Function.comp_def, full, prefix_pair] using M.joint

end PathLift

/-- At any finite resolution the prescribed joint bin law of two uniform rank paths
is exactly the bin law of a biadapted graph coupling of two product uniform laws. -/
theorem partnerPath {m N : ℕ} [NeZero N]
    (ρ : Measure ((Fin m → I) × (Fin m → I))) [IsProbabilityMeasure ρ]
    (hρ : ∀ i : Fin m,
      let P := Prod.map (rankPrefix i.val) (rankPrefix i.val)
      ρ.map (fun z => (P z, z.1 i)) = (ρ.map P).prod volume ∧
      ρ.map (fun z => (P z, z.2 i)) = (ρ.map P).prod volume) :
    ∃ q, PartnerPlan m rankPrefix volume volume q ∧
      q.map (Prod.map (fun (u : Fin m → I) i => bin N (u i)) (fun v i => bin N (v i))) =
      ρ.map (Prod.map (fun (u : Fin m → I) i => bin N (u i)) (fun v i => bin N (v i))) :=
  PathLift.match_paths (measurable_bin N) partnerShuffle hρ

end WhichStep.Replay.ContinuousPartners
