import Copson.MetricSpaces.Chapter05.Unions
import Copson.MetricSpaces.Chapter01.Limits
import Mathlib.Analysis.Convex.PathConnected

open Set
namespace Copson.MetricSpaces.Chapter05

variable {X : Type*} [MetricSpace X] {A B C : Set X}

theorem exercise_5_1 (left : Separated A B) (right : Separated B C) : Separated B (A ∪ C) :=
  separated_iff_neighborhoods.mpr ((separated_iff_neighborhoods.mp left).symm.union_right
    (separated_iff_neighborhoods.mp right))
abbrev SeparationAcrossUnion := @exercise_5_1

theorem exercise_5_2 (first : IsClosed A) (second : IsClosed B) :
    Separated (A ∩ Bᶜ) (B ∩ Aᶜ) :=
  ⟨disjoint_left.mpr fun _ left right => left.2 (closure_minimal inter_subset_left second right),
   disjoint_left.mpr fun _ left right => right.2 (closure_minimal inter_subset_left first left)⟩
abbrev ExclusivePartsOfClosedSetsSeparated := @exercise_5_2

private lemma attachOnePart [PreconnectedSpace X] (connected : IsPreconnected A)
    (partition : Aᶜ = B ∪ C) (apart : Separated B C) : IsPreconnected (A ∪ B) := by
  by_contra disconnected
  obtain ⟨D, E, nonemptyD, nonemptyE, cover, split⟩ := (p069_l21 _).mp disconnected
  have impossible : ∀ P Q : Set X, P.Nonempty → Q.Nonempty → A ∪ B = P ∪ Q →
      Separated P Q → A ⊆ P → False := by
    intro P Q inhabitedP inhabitedQ pieces separation contains
    have within : Q ⊆ B := by
      intro x inside
      have member : x ∈ A ∪ B := by rw [pieces]; exact Or.inr inside
      exact member.resolve_left fun inA => disjoint_left.mp (p068_l06 separation) (contains inA) inside
    have full : (univ : Set X) = Q ∪ (P ∪ C) := by
      rw [← union_compl_self A, partition, ← union_assoc, pieces, union_comm P Q, union_assoc]
    exact (p069_l21 univ).mpr
      ⟨Q, P ∪ C, inhabitedQ, inhabitedP.mono subset_union_left, full,
        exercise_5_1 separation (p068_l23 within subset_rfl apart)⟩ isPreconnected_univ
  have covered : A ⊆ D ∪ E := by rw [← cover]; exact subset_union_left
  rcases p070_l24 connected split covered with first | second
  · exact impossible D E nonemptyD nonemptyE cover split first
  · exact impossible E D nonemptyE nonemptyD (cover.trans (union_comm D E)) (separated_symm split) second

theorem exercise_5_3_i [PreconnectedSpace X] (connected : IsPreconnected A)
    (partition : Aᶜ = B ∪ C) (apart : Separated B C) :
    IsPreconnected (A ∪ B) ∧ IsPreconnected (A ∪ C) :=
  ⟨attachOnePart connected partition apart,
   attachOnePart connected (partition.trans (union_comm B C)) (separated_symm apart)⟩
abbrev AdjoinEitherComplementPart := @exercise_5_3_i

private lemma complementOfOtherPart (partition : Aᶜ = B ∪ C) (disjoint : Disjoint B C) :
    A ∪ B = Cᶜ := by
  ext x
  constructor
  · rintro (inside | inB) inC
    · have outside : x ∈ Aᶜ := by rw [partition]; exact Or.inr inC
      exact outside inside
    · exact disjoint_left.mp disjoint inB inC
  · intro outside
    by_cases inside : x ∈ A
    · exact Or.inl inside
    · have member : x ∈ Aᶜ := inside
      rw [partition] at member
      exact Or.inr (member.resolve_right outside)

theorem exercise_5_3_ii [PreconnectedSpace X] (_connected : IsPreconnected A)
    (partition : Aᶜ = B ∪ C) (apart : Separated B C) (closed : IsClosed A) :
    IsClosed (A ∪ B) ∧ IsClosed (A ∪ C) := by
  obtain ⟨openB, openC⟩ := (separated_iff_neighborhoods.mp apart).isOpen_union_iff.mp
    (partition ▸ closed.isOpen_compl : IsOpen (B ∪ C))
  have disjoint := p068_l06 apart
  have left := complementOfOtherPart partition disjoint
  have right := complementOfOtherPart (partition.trans (union_comm B C)) disjoint.symm
  rw [left, right]
  exact ⟨openC.isClosed_compl, openB.isClosed_compl⟩
abbrev ClosedAfterAdjoiningComplementPart := @exercise_5_3_ii

theorem exercise_5_4 (closedA : IsClosed A) (closedB : IsClosed B)
    (whole : IsPreconnected (A ∪ B)) (overlap : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  by_contra disconnected
  obtain ⟨D, E, nonemptyD, nonemptyE, cover, split⟩ := (p069_l21 _).mp disconnected
  have impossible : ∀ P Q : Set X, P.Nonempty → Q.Nonempty → A = P ∪ Q →
      Separated P Q → A ∩ B ⊆ P → False := by
    intro P Q inhabitedP inhabitedQ pieces separation contains
    have closedQ := (separated_iff_neighborhoods.mp separation).isClosed_right_of_isClosed_union
      (pieces ▸ closedA : IsClosed (P ∪ Q))
    have disjoint : Disjoint Q B := by
      refine disjoint_left.mpr fun x inside inB =>
        disjoint_left.mp (p068_l06 separation) (contains ⟨?_, inB⟩) inside
      rw [pieces]
      exact Or.inr inside
    have full : A ∪ B = Q ∪ (P ∪ B) := by rw [pieces, union_comm P Q, union_assoc]
    exact (p069_l21 _).mpr
      ⟨Q, P ∪ B, inhabitedQ, inhabitedP.mono subset_union_left, full,
        exercise_5_1 separation ((p068_l27 closedQ closedB).mpr disjoint)⟩ whole
  have covered : A ∩ B ⊆ D ∪ E := by rw [← cover]; exact inter_subset_left
  rcases p070_l24 overlap split covered with first | second
  · exact impossible D E nonemptyD nonemptyE cover split first
  · exact impossible E D nonemptyE nonemptyD (cover.trans (union_comm D E)) (separated_symm split) second
abbrev ClosedSummandConnected := @exercise_5_4

theorem exercise_5_5_i (inside : (A ∩ B).Nonempty) (outside : (Aᶜ ∩ B).Nonempty)
    (connected : IsPreconnected B) : (frontier A ∩ B).Nonempty := by
  obtain ⟨a, inA, left⟩ := inside
  obtain ⟨b, notA, right⟩ := outside
  rw [frontier_eq_closure_inter_closure, inter_comm]
  exact isPreconnected_closed_iff.mp connected _ _ isClosed_closure isClosed_closure
    (fun x _ => (show x ∈ A ∪ Aᶜ by simp).imp
      (fun inside => subset_closure inside) (fun outside => subset_closure outside))
    ⟨a, left, subset_closure inA⟩ ⟨b, right, subset_closure notA⟩
abbrev ConnectedCrossingMeetsFrontier := @exercise_5_5_i

theorem exercise_5_5_ii [PreconnectedSpace X] (proper : A ≠ univ) (inhabited : A ≠ ∅) :
    (frontier A).Nonempty := by
  have outside : Aᶜ.Nonempty := by
    by_contra none
    apply proper
    apply eq_univ_of_forall
    intro x
    by_contra notMember
    exact none ⟨x, notMember⟩
  have crossing := exercise_5_5_i (A := A) (B := univ)
    (by rw [inter_univ]; exact nonempty_iff_ne_empty.mpr inhabited)
    (by rw [inter_univ]; exact outside) isPreconnected_univ
  rwa [inter_univ] at crossing
abbrev ProperNonemptySubsetHasFrontier := @exercise_5_5_ii

theorem exercise_5_6 (A : Set X) :
    IsPreconnected A ↔ ¬ ∃ F G : Set X, IsClosed F ∧ IsClosed G ∧ A ⊆ F ∪ G ∧
      F ∩ G ∩ A = ∅ ∧ (F ∩ A).Nonempty ∧ (G ∩ A).Nonempty := by
  rw [isPreconnected_closed_iff]
  constructor
  · rintro connected ⟨F, G, first, second, cover, empty, left, right⟩
    rw [inter_comm] at empty left right
    exact (connected F G first second cover left right).ne_empty empty
  · intro noSplit F G first second cover left right
    by_contra empty
    rw [not_nonempty_iff_eq_empty, inter_comm] at empty
    rw [inter_comm] at left right
    exact noSplit ⟨F, G, first, second, cover, empty, left, right⟩
abbrev ClosedCoverDisjointOnlyOnSubset := @exercise_5_6

theorem exercise_5_7_metric (a b : ℝ) (f g : C(Icc a b, ℝ)) :
    dist f g = ⨆ t, |f t - g t| :=
  Chapter01.p007_l14 f g
abbrev IntervalSupremumMetric := exercise_5_7_metric

theorem exercise_5_7 (a b : ℝ) : ConnectedSpace C(Icc a b, ℝ) :=
  connectedSpace_iff_univ.mpr
    ((convex_univ : Convex ℝ (univ : Set C(Icc a b, ℝ))).isConnected univ_nonempty)
abbrev ContinuousIntervalFunctionsConnected := exercise_5_7

theorem exercise_5_8 {ι : Type*} {family : ι → Set X} (connected : ∀ i, IsPreconnected (family i))
    (hub : ι) (meets : ∀ i, i ≠ hub → (family hub ∩ family i).Nonempty) :
    IsPreconnected (⋃ i, family i) := by
  by_cases occupied : (family hub).Nonempty
  · have linked : ∀ i, (family hub ∩ family i).Nonempty := by
      intro i
      by_cases same : i = hub
      · simpa [same] using occupied
      · exact meets i same
    obtain ⟨x, member⟩ := occupied
    apply isPreconnected_of_forall x
    intro y inside
    obtain ⟨i, inPart⟩ := mem_iUnion.mp inside
    exact ⟨family hub ∪ family i, union_subset (subset_iUnion family hub) (subset_iUnion family i),
      Or.inl member, Or.inr inPart, p070_l33 (connected hub) (connected i) (linked i)⟩
  · have sole : ∀ i, i = hub := fun i => by
      by_contra other
      exact occupied ((meets i other).mono inter_subset_left)
    have equality : (⋃ i, family i) = family hub :=
      Subset.antisymm (iUnion_subset fun i => by rw [sole i]) (subset_iUnion family hub)
    rw [equality]
    exact connected hub
abbrev UnionWithDistinguishedMeetingMember := @exercise_5_8

end Copson.MetricSpaces.Chapter05
