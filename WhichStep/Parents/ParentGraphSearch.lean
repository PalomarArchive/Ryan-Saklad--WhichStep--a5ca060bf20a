module

public import WhichStep.Parents.ParentLocalPrograms

/-! # Finding parents with an ideal independence oracle

The baseline assumes that no common cause is hidden and that the oracle is faithful after
randomized hard interventions. An intervention on a set of vertices cuts all arrows into the set
and gives these vertices independent nondegenerate values. The oracle then reports marginal
independence. If the set holds all vertices except the target, a candidate has either an arrow
to the target or no arrow at all.

Full verification concerns a proposed graph. Subset verification concerns a specified set of
ordered pairs of that graph. Search must succeed for every candidate graph. These tests suffice.
They are not claimed to be the fewest.
-/

@[expose] public section

namespace WhichStep.Parents

variable {V : Type*}

/-- A directed graph without directed cycles. The rank grows along every arrow. -/
structure Graph (V : Type*) where
  /-- `edge i j` is the arrow from `i` to `j`. -/
  edge : V → V → Prop
  rank : V → ℕ
  rank_lt : ∀ i j, edge i j → rank i < rank j

/-- The graph after an intervention on the set `X`. All arrows into `X` are cut. -/
def Graph.cut (G : Graph V) (X : Set V) : Graph V where
  edge i j := G.edge i j ∧ j ∉ X
  rank := G.rank
  rank_lt i j h := G.rank_lt i j h.1

/-- Marginal d-separation: no vertex is an ancestor of both `i` and `j`, where every vertex
counts as an ancestor of itself. If nothing is given, then a walk is open exactly when no two of
its arrows meet head to head. Such a walk consists of two directed paths from one vertex. -/
def Graph.Separated (G : Graph V) (i j : V) : Prop :=
  ¬ ∃ k, Relation.ReflTransGen G.edge k i ∧ Relation.ReflTransGen G.edge k j

/-- The batch for the target `j` sets every other vertex. -/
def leaveTarget (j : V) : Set V := {k | k ≠ j}

/-- For distinct vertices, a marginal dependence after this intervention is a direct arrow. -/
theorem edge_iff_dependent (G : Graph V) {i j : V} (ij : i ≠ j) :
    G.edge i j ↔ ¬ (G.cut (leaveTarget j)).Separated i j := by
  rw [Graph.Separated, not_not]
  constructor
  · exact fun edge => ⟨i, .refl, .single ⟨edge, fun h => h rfl⟩⟩
  · rintro ⟨k, toI, toJ⟩
    rcases toI.cases_tail with eq | ⟨_, _, into⟩
    · subst eq
      rcases toJ.cases_tail with eq | ⟨m, path, edge⟩
      · exact (ij eq.symm).elim
      · rcases path.cases_tail with eq | ⟨_, _, into⟩
        · exact eq ▸ edge.1
        · have eq : m = j := by_contra fun ne => into.2 ne
          subst eq
          exact (lt_irrefl _ (G.rank_lt _ _ edge.1)).elim
    · exact (into.2 ij).elim

/-- The assumption that the baseline makes about its oracle, for the marginal tests that it uses.
A constant forced value generally violates it. -/
def FaithfulRead (G : Graph V) (independent : Set V → V → V → Prop) : Prop :=
  ∀ i j, i ≠ j →
    (independent (leaveTarget j) i j ↔ (G.cut (leaveTarget j)).Separated i j)

/-- One batch per requested target suffices to read the directed graph. -/
theorem search_parents {G : Graph V} {independent : Set V → V → V → Prop}
    (faithful : FaithfulRead G independent) (i j : V) :
    G.edge i j ↔ i ≠ j ∧ ¬ independent (leaveTarget j) i j := by
  by_cases eq : i = j
  · subst eq
    exact iff_of_false (fun edge => lt_irrefl _ (G.rank_lt i i edge)) fun h => h.1 rfl
  · rw [edge_iff_dependent G eq, faithful i j eq, and_iff_right eq]

/-- Verify the requested pairs of a proposed graph against all candidates that agree with it on
the specified independence tests. -/
def VerifiesPairs (candidates : Set (Graph V)) (G : Graph V) (tests : Set (Set V))
    (pairs : Set (V × V)) : Prop :=
  ∀ H ∈ candidates,
    (∀ X ∈ tests, ∀ i j, i ≠ j → ((G.cut X).Separated i j ↔ (H.cut X).Separated i j)) →
    ∀ a ∈ pairs, G.edge a.1 a.2 ↔ H.edge a.1 a.2

/-- The same target tests work for every graph in the candidate class. All ordered pairs give
full verification. If the tests must work for every candidate, they give search. -/
theorem verifiesPairs_of_targets (candidates : Set (Graph V)) (G : Graph V)
    {tests : Set (Set V)} {pairs : Set (V × V)} (covers : ∀ a ∈ pairs, leaveTarget a.2 ∈ tests) :
    VerifiesPairs candidates G tests pairs := by
  intro H _ agree
  rintro ⟨i, j⟩ mem
  change G.edge i j ↔ H.edge i j
  by_cases eq : i = j
  · subst eq
    exact iff_of_false (fun h => lt_irrefl _ (G.rank_lt i i h)) fun h => lt_irrefl _ (H.rank_lt i i h)
  · rw [edge_iff_dependent G eq, edge_iff_dependent H eq]
    exact not_congr (agree _ (covers _ mem) i j eq)

/-- The graph of a program whose variables read their declared parents only. -/
def programGraph {n : ℕ} (P : ParentSets n) : Graph (Fin n) where
  edge := P.edge
  rank := Fin.val
  rank_lt := P.lt_of_edge

/-- A faithful oracle on the graph of such a program recovers its declared parents. The
functional parents in the paired experiment need no such oracle. -/
theorem search_program_parents {n : ℕ} (P : ParentSets n)
    {independent : Set (Fin n) → Fin n → Fin n → Prop}
    (faithful : FaithfulRead (programGraph P) independent) (i j : Fin n) :
    i ∈ P.parents j ↔ i ≠ j ∧ ¬ independent (leaveTarget j) i j :=
  P.mem_parents.trans (search_parents faithful i j)

end WhichStep.Parents
