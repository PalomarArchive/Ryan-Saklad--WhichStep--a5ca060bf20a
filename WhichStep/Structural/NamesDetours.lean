module

public import WhichStep.Structural.LeaveOut

/-! # No kind of detour can be ignored, for rules that look at names

A rule that may look at names spares bystanders. Its verdicts do not change when a variable
without inputs is left out, or a variable that nothing reads, or a detour with exactly `i` inputs and
`r` readers. Then the rule does not blame Suzy, whatever the names of the variables in her story are
(`NamedRule.no_detour_ignored`). The proof goes through larger stories and needs `(i - 1) + (r - 1)`
names that the story does not use.

The large story `story` has all variables that occur in the proof. The other models leave some
of them out.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## One large story -/

/-- The story of Suzy and Billy with more detail around Billy's hit. The hit has `m` further
needs, and `n` further variables record it. -/
inductive Story (m n : Nat)
  | suzy | billy | suzyHits | need (t : Fin m) | billyHits | record (c : Fin n) | shatters

/-- The order `r` fits the large story. -/
structure StoryOrder {m n : Nat} (r : Story m n → Nat) : Prop where
  suzy : r .suzy < r .suzyHits
  billy : r .billy < r .billyHits
  need : ∀ t, r (.need t) < r .billyHits
  first : r .suzyHits < r .billyHits
  record : ∀ c, r .billyHits < r (.record c)
  hit : r .suzyHits < r .shatters
  backup : r .billyHits < r .shatters

section

variable {U : Type} {m n : Nat} {r : Story m n → Nat} (h : StoryOrder r)

/-- Both throw, and all further needs are met. Billy hits if he throws, Suzy does not hit and
all needs are met. The bottle shatters if one of them hits. The order `r` can be any one that
fits. -/
def story : Model U (Story m n) (fun _ => Bool) where
  rank := r
  eqn _ i x := match i with
    | .suzy => true
    | .billy => true
    | .suzyHits => x .suzy h.suzy
    | .need _ => true
    | .billyHits => (x .billy h.billy && !x .suzyHits h.first) &&
        decide (∀ t, x (.need t) (h.need t) = true)
    | .record c => x .billyHits (h.record c)
    | .shatters => x .suzyHits h.hit || x .billyHits h.backup

/-- The variables of the story in the paper. -/
def Rock.inStory : Rock → Story m n
  | .suzy => .suzy | .billy => .billy | .suzyHits => .suzyHits | .billyHits => .billyHits
  | .shatters => .shatters

/-- The variables of the story without Billy's throw. -/
def Fan.inStory : Fan m n → Story m n
  | .suzy => .suzy | .suzyHits => .suzyHits | .need t => .need t | .billyHits => .billyHits
  | .record c => .record c | .shatters => .shatters

/-- Different variables stay different. -/
theorem Fan.inStory_inj : ∀ i j : Fan m n, i.inStory = j.inStory → i = j := by
  intro i j q
  cases i <;> cases j <;> first | rfl | (cases q; rfl) | exact absurd q nofun

/-- The needs and the records only add detail to the story of Suzy and Billy. -/
theorem story_refines_rock : Refines (Rock.inStory (m := m) (n := n)) (story (U := U) h) rock := by
  refine refines_of_equations (fun u D new i free => ?_)
  have all : ∀ t, (story (U := U) h).solve u D (.need t) = true := fun t =>
    Model.solve_free _ (new (.need t) (by intro i; cases i <;> exact nofun))
  rw [Model.solve_free _ free]
  cases i with
  | billyHits =>
    show (((story (U := U) h).solve u D .billy && !(story (U := U) h).solve u D .suzyHits) &&
      decide (∀ t, (story (U := U) h).solve u D (.need t) = true)) =
      ((story (U := U) h).solve u D .billy && !(story (U := U) h).solve u D .suzyHits)
    rw [decide_eq_true all, Bool.and_true]
  | _ => rfl

/-- Without Billy's throw, the large story is the model `fan`. -/
theorem story_refines_fan : Refines (Fan.inStory (m := m) (n := n)) (story (U := U) h)
    (fan m n) := by
  refine refines_of_equations (fun u D new i free => ?_)
  have throws : (story (U := U) h).solve u D .billy = true :=
    Model.solve_free _ (new .billy (by intro i; cases i <;> exact nofun))
  rw [Model.solve_free _ free]
  cases i with
  | billyHits =>
    show (((story (U := U) h).solve u D .billy && !(story (U := U) h).solve u D .suzyHits) &&
      decide (∀ t, (story (U := U) h).solve u D (.need t) = true)) =
      (!(story (U := U) h).solve u D .suzyHits &&
        decide (∀ t, (story (U := U) h).solve u D (.need t) = true))
    rw [throws, Bool.true_and]
  | _ => rfl

/-- Billy's throw has no inputs. -/
theorem story_billy_input (u : U) : Input (story h) u .billy := fun _ ⟨_, _, _, ne⟩ => ne rfl

/-- A need has no inputs. -/
theorem story_need_input (u : U) (t : Fin m) : Input (story h) u (.need t) :=
  fun _ ⟨_, _, _, ne⟩ => ne rfl

/-- Nothing reads a record. -/
theorem story_record_unread (u : U) (c : Fin n) : Unread (story h) u (.record c) := by
  intro k q
  obtain ⟨s, s', same, ne⟩ := reads_iff.mp q
  apply ne
  cases k with
  | suzy => rfl
  | billy => rfl
  | suzyHits => exact same .suzy nofun
  | need t => rfl
  | billyHits =>
    show ((s .billy && !s .suzyHits) && decide (∀ t, s (.need t) = true)) =
      ((s' .billy && !s' .suzyHits) && decide (∀ t, s' (.need t) = true))
    rw [same .billy nofun, same .suzyHits nofun]
    congr 2
    exact propext (forall_congr' fun t => by rw [same (.need t) nofun])
  | record c' => exact same .billyHits nofun
  | shatters =>
    show (s .suzyHits || s .billyHits) = (s' .suzyHits || s' .billyHits)
    rw [same .suzyHits nofun, same .billyHits nofun]

end

section

variable {U κ β : Type} {m n : Nat} {r : Story m n → Nat} (h : StoryOrder r)
  {T : κ → Prop} {g : Story m n → {k // T k}}

/-- The names of the needs and the records. -/
def extraNames (g : Story m n → {k // T k}) : List κ :=
  (List.finRange m).map (fun t => (g (.need t)).val) ++
    (List.finRange n).map (fun c => (g (.record c)).val)

/-- **In the large story Suzy is not blamed.** The variables have any names, and the ranks can be
in any order that fits. -/
theorem NamedRule.not_blamed_in_story {zero : β} {Δ : NamedRule U κ β}
    (sp : Δ.SparesBystanders zero) (ig₁ : Δ.Ignores (fun N u v => Input N u v))
    (ig₂ : 1 < n + 1 → Δ.Ignores (fun N u v => Unread N u v))
    (ig₃ : Δ.Ignores (fun N u v => Detour N u v ∧ Exactly (m + 1) (Reads N u v) ∧
      Exactly (n + 1) (fun k => Reads N u k v)))
    (inj : ∀ i j, g i = g j → i = j) (onto : ∀ k, ∃ i, g i = k)
    {N : Model U {k // T k} (fun _ => Bool)} (ref : Refines g N (story h)) (u : U) :
    Δ T _ N u (fun k => k = g .suzy) (g .shatters) = zero := by
  have other : ∀ {i j}, i ≠ j → (g i).val ≠ (g j).val :=
    fun ne q => ne (inj _ _ (Subtype.ext q))
  have apart : (g .shatters).val ≠ (g .suzy).val := other nofun
  -- leave out Billy's throw
  let T₁ : κ → Prop := fun k => T k ∧ k ≠ (g .billy).val
  let N₁ : Model U {k // T₁ k} (fun _ => Bool) := leaveOut N (g .billy)
  let suzy₁ : {k // T₁ k} := ⟨(g .suzy).val, (g .suzy).property, other nofun⟩
  let shatters₁ : {k // T₁ k} := ⟨(g .shatters).val, (g .shatters).property, other nofun⟩
  have one := ig₁ T _ N u (g .billy) (fun k q => by
      obtain ⟨j, rfl⟩ := onto k
      exact story_billy_input h u j ((reads_along inj onto ref).mp q))
    (fun k => k = suzy₁) shatters₁ (fun q => apart (Subtype.mk.inj q))
  -- now Billy's hit is a detour with the right numbers of inputs and readers
  let hit₁ : {k // T₁ k} := ⟨(g .billyHits).val, (g .billyHits).property, other nofun⟩
  let f : Fan m n → {k // T₁ k} := fun i =>
    ⟨(g i.inStory).val, (g i.inStory).property, other (by cases i <;> exact nofun)⟩
  have injf : ∀ i j, f i = f j → i = j := by
    intro i j q
    have q := inj _ _ (Subtype.ext (Subtype.mk.inj q))
    exact Fan.inStory_inj i j q
  have ontof : ∀ k, ∃ i, f i = k := by
    rintro ⟨k, hk, ne⟩
    obtain ⟨i, q⟩ := onto ⟨k, hk⟩
    have q : (g i).val = k := congrArg Subtype.val q
    subst q
    cases i with
    | billy => exact absurd rfl ne
    | suzy => exact ⟨.suzy, rfl⟩
    | suzyHits => exact ⟨.suzyHits, rfl⟩
    | need t => exact ⟨.need t, rfl⟩
    | billyHits => exact ⟨.billyHits, rfl⟩
    | record c => exact ⟨.record c, rfl⟩
    | shatters => exact ⟨.shatters, rfl⟩
  have sub₁ : ∀ k, T₁ k → T k := fun _ h => h.1
  have ref₁ : Refines f N₁ (fan m n) :=
    Refines.cancel (keep_inj sub₁) (N.refines_project (keep_inj sub₁))
      (Refines.trans inj ref (story_refines_fan h))
  -- leave out Billy's hit
  let T₂ : κ → Prop := fun k => T₁ k ∧ k ≠ hit₁.val
  let N₂ : Model U {k // T₂ k} (fun _ => Bool) := leaveOut N₁ hit₁
  let suzy₂ : {k // T₂ k} := ⟨suzy₁.val, suzy₁.property, other nofun⟩
  let shatters₂ : {k // T₂ k} := ⟨shatters₁.val, shatters₁.property, other nofun⟩
  have two := ig₃ T₁ _ N₁ u hit₁
    ⟨(detour_along injf ontof ref₁ (h := .billyHits)).mpr (fan_detour u),
      exactly_along injf ontof (fun i => reads_along injf ontof ref₁ (i := .billyHits))
        (fan_inputs u),
      exactly_along injf ontof (fun i => reads_along injf ontof ref₁ (j := .billyHits))
        (fan_readers u)⟩
    (fun k => k = suzy₂) shatters₂ (fun q => apart (Subtype.mk.inj q))
  have sub₂ : ∀ k, T₂ k → T₁ k := fun _ h => h.1
  -- leave out the needs and the records
  let e : Rock₂ → Story m n := fun i => Fan.inStory (Rock₁.inFan i.old)
  let T₃ : κ → Prop := fun k => ∃ i, (g (e i)).val = k
  have sub₃ : ∀ k, T₃ k → T₂ k := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨(g _).property, other (by cases i <;> exact nofun)⟩,
      other (by cases i <;> exact nofun)⟩
  let f₃ : Rock₂ → {k // T₃ k} := fun i => ⟨(g (e i)).val, i, rfl⟩
  have rest : ∀ k : {k // T₂ k}, ¬ T₃ k.val →
      (∃ t, (g (.need t)).val = k.val) ∨ ∃ c, (g (.record c)).val = k.val := by
    rintro ⟨k, ⟨hk, ne⟩, ne'⟩ out
    obtain ⟨i, q⟩ := onto ⟨k, hk⟩
    have q : (g i).val = k := congrArg Subtype.val q
    cases i with
    | billy => exact absurd q.symm ne
    | billyHits => exact absurd q.symm ne'
    | suzy => exact absurd ⟨.suzy, q⟩ out
    | suzyHits => exact absurd ⟨.suzyHits, q⟩ out
    | shatters => exact absurd ⟨.shatters, q⟩ out
    | need t => exact .inl ⟨t, q⟩
    | record c => exact .inr ⟨c, q⟩
  have three := NamedRule.ignores_many ig₁ ig₂ (extraNames g) sub₃ N₂ u
    (fun k h n => List.mem_append.mpr ((rest ⟨k, h⟩ n).imp
      (fun ⟨t, q⟩ => List.mem_map.mpr ⟨t, List.mem_finRange t, q⟩)
      (fun ⟨c, q⟩ => List.mem_map.mpr ⟨c, List.mem_finRange c, q⟩)))
    (fun k n => (rest k n).imp
      (fun ⟨t, q⟩ => Input.leaveOut (N := N₁) (Input.leaveOut (N := N) (fun j a => by
        obtain ⟨j, rfl⟩ := onto j
        have q : keep sub₁ (keep sub₂ k) = g (.need t) := Subtype.ext q.symm
        rw [q] at a
        exact story_need_input h u t j ((reads_along inj onto ref).mp a))))
      (fun ⟨c, q⟩ => ⟨by have := c.isLt; omega,
        Unread.leaveOut (N := N₁) (Unread.leaveOut (N := N) (fun j a => by
          obtain ⟨j, rfl⟩ := onto j
          have q : keep sub₁ (keep sub₂ k) = g (.record c) := Subtype.ext q.symm
          rw [q] at a
          exact story_record_unread h u c j ((reads_along inj onto ref).mp a)))⟩))
    (fun k => k = f₃ .suzy) (f₃ .shatters) (fun q => apart (Subtype.mk.inj q))
  -- the bottle breaks whatever Suzy does
  have inj₃ : ∀ i j, f₃ i = f₃ j → i = j := by
    intro i j q
    have q := inj _ _ (Subtype.ext (Subtype.mk.inj q))
    cases i <;> cases j <;> first | rfl | exact absurd q nofun
  have ref₃ : Refines f₃ (N₂.project (keep sub₃)) rock₂ :=
    Refines.cancel (f := fun k => keep sub₁ (keep sub₂ (keep sub₃ k)))
      (fun i j q => keep_inj sub₃ _ _ (keep_inj sub₂ _ _ (keep_inj sub₁ _ _ q)))
      (Refines.trans (keep_inj sub₁) (N.refines_project (keep_inj sub₁))
        (Refines.trans (keep_inj sub₂) (N₁.refines_project (keep_inj sub₂))
          (N₂.refines_project (keep_inj sub₃))))
      (Refines.trans inj ref (Refines.trans (e := fun i => Rock₁.inFan (Rock₂.old i))
        Fan.inStory_inj (story_refines_fan h) (Refines.trans (by
          intro i j q; cases i <;> cases j <;> first | rfl | exact absurd q nofun)
          fan_refines rock₁_refines₂)))
  have four := sp T₃ _ (N₂.project (keep sub₃)) u (f₃ .suzy) (f₃ .shatters)
    (fun q => absurd (inj₃ _ _ q) nofun)
    (Bystander.along inj₃ (fun ⟨_, i, q⟩ => ⟨i, Subtype.ext q⟩) ref₃ (suzy_bystander₂ u))
  rw [image_single] at one two three
  exact one.trans (two.trans (three.trans four))

/-- Every order that fits the story of Suzy and Billy is also one for the large story, if the
needs come together with Billy's throw and the records right after his hit. -/
theorem rock_order {q : Rock → Nat} (u : U) (fit : Fits (rock (U := U)) q) :
    StoryOrder (m := m) (n := n) (fun
      | .suzy => q .suzy | .billy => q .billy | .suzyHits => q .suzyHits | .need _ => q .billy
      | .billyHits => q .billyHits | .record _ => q .billyHits + 1 | .shatters => q .shatters) := by
  have only : ∀ j i : Rock, i ≠ j → decide (i = j) = false := fun _ _ => decide_eq_false
  have hit : ∀ i : Rock, i ≠ .suzyHits → decide (i ≠ .suzyHits) = true := fun _ => decide_eq_true
  have one := fit.before (u := u) (k := .suzyHits) _ _ (only .suzy) nofun
  have two := fit.before (u := u) (k := .billyHits) _ _ (only .billy) nofun
  have three := fit.before (u := u) (k := .billyHits) _ _ hit nofun
  have four := fit.before (u := u) (k := .shatters) _ _ (only .suzyHits) nofun
  have five := fit.before (u := u) (k := .shatters) _ _ (only .billyHits) nofun
  exact ⟨one, two, fun _ => two, three, fun _ => Nat.lt_succ_self _, four, five⟩

/-- **No kind of detour can be ignored as well.** Let a rule spare bystanders, and let its
verdicts not change when one variable of the following kinds is left out: a variable without
inputs, a variable that nothing reads, or a detour with exactly `i` inputs and exactly `r`
readers, for some fixed `i` and `r` that are at least 1. Then the rule does not blame Suzy. The
rule may look at names. The model `N` is the story of Suzy and Billy with any names, and
`(i - 1) + (r - 1)` further names are not used in it. The assumption on variables that nothing
reads is used only for `r > 1`. -/
theorem NamedRule.no_detour_ignored {zero : β} {i r : Nat} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (Δ : NamedRule U κ β) (sp : Δ.SparesBystanders zero)
    (ig₁ : Δ.Ignores (fun N u v => Input N u v))
    (ig₂ : 1 < r → Δ.Ignores (fun N u v => Unread N u v))
    (ig₃ : Δ.Ignores (fun N u v => Detour N u v ∧ Exactly i (Reads N u v) ∧
      Exactly r (fun k => Reads N u k v)))
    {S : κ → Prop} {f : Rock → {k // S k}} (inj : ∀ a b, f a = f b → a = b)
    (onto : ∀ k, ∃ a, f a = k) {N : Model U {k // S k} (fun _ => Bool)} (ref : Refines f N rock)
    (spare : Fin (i - 1 + (r - 1)) → κ) (apart : ∀ a b, spare a = spare b → a = b)
    (unused : ∀ a, ¬ S (spare a)) (u : U) :
    Δ S _ N u (fun k => k = f .suzy) (f .shatters) = zero := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let spare : Fin (m + n) → κ := spare
  have h := rock_order (m := m) (n := n) u (ref.fits inj)
  -- the large story, with the unused names for the needs and the records
  let T : κ → Prop := fun k => S k ∨ ∃ a, spare a = k
  have sub : ∀ k, S k → T k := fun _ h => .inl h
  let g : Story m n → {k // T k} := fun
    | .suzy => keep sub (f .suzy) | .billy => keep sub (f .billy)
    | .suzyHits => keep sub (f .suzyHits) | .billyHits => keep sub (f .billyHits)
    | .shatters => keep sub (f .shatters)
    | .need t => ⟨spare (Fin.castAdd n t), .inr ⟨_, rfl⟩⟩
    | .record c => ⟨spare (Fin.natAdd m c), .inr ⟨_, rfl⟩⟩
  have old : (fun a => g (Rock.inStory a)) = fun a => keep sub (f a) := by
    funext a; cases a <;> rfl
  have injg : ∀ i j, g i = g j → i = j := by
    intro i j q
    have q : (g i).val = (g j).val := congrArg Subtype.val q
    cases i <;> cases j <;> first
      | rfl
      | exact absurd (inj _ _ (Subtype.ext q)) nofun
      | exact absurd (q ▸ (f _).property) (unused _)
      | exact absurd (q.symm ▸ (f _).property) (unused _)
      | (have := congrArg Fin.val (apart _ _ q)
         simp only [Fin.val_castAdd, Fin.val_natAdd] at this
         first | (congr 1; omega) | omega)
  have ontog : ∀ k, ∃ i, g i = k := by
    rintro ⟨k, hk | ⟨a, rfl⟩⟩
    · obtain ⟨a, q⟩ := onto ⟨k, hk⟩
      have q : (f a).val = k := congrArg Subtype.val q
      exact ⟨a.inStory, (congrFun old a).trans (Subtype.ext q)⟩
    · refine Fin.addCases (fun t => ?_) (fun c => ?_) a
      · exact ⟨.need t, rfl⟩
      · exact ⟨.record c, rfl⟩
  obtain ⟨L, names⟩ := exists_newNames (W := fun _ => Bool) injg ontog (story (U := U) h)
  -- without the needs and the records it is the model `N`
  have refL : Refines (fun a => keep sub (f a)) L rock :=
    refines_congr (V := fun _ => Bool) old rfl rfl
      (Refines.trans injg names.refines (story_refines_rock h))
  have same : L.project (keep sub) = N := by
    refine Model.eq_of_solve (fun k => ?_) (fun u d k => Refines.same_solve (keep_inj sub)
      (L.refines_project (keep_inj sub)) (Refines.of_onto onto refL ref) u d k)
    obtain ⟨a, rfl⟩ := onto k
    show L.rank (keep sub (f a)) = N.rank (f a)
    rw [← congrFun old a, ← names.rank]
    cases a <;> rfl
  have one := NamedRule.ignores_many ig₁ ig₂ (extraNames g) sub L u
    (fun k hk out => by
      obtain ⟨i, q⟩ := ontog ⟨k, hk⟩
      have q : (g i).val = k := congrArg Subtype.val q
      subst q
      cases i with
      | need t =>
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩))
      | record c =>
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))
      | _ => exact absurd (f _).property out)
    (fun k out => by
      obtain ⟨i, rfl⟩ := ontog k
      cases i with
      | need t =>
        refine .inl fun j a => ?_
        obtain ⟨j, rfl⟩ := ontog j
        exact story_need_input h u t j ((names.reads u _ _).mp a)
      | record c =>
        refine .inr ⟨by have := c.isLt; omega, fun j a => ?_⟩
        obtain ⟨j, rfl⟩ := ontog j
        exact story_record_unread h u c j ((names.reads u _ _).mp a)
      | _ => exact absurd (f _).property out)
    (fun k => k = f .suzy) (f .shatters) (fun q => absurd (inj _ _ q) nofun)
  rw [image_single, same] at one
  exact one.symm.trans
    (NamedRule.not_blamed_in_story h sp ig₁ ig₂ ig₃ injg ontog names.refines u)

end

end WhichStep.Structural
