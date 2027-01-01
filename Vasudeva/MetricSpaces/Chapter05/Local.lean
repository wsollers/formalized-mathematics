import Vasudeva.MetricSpaces.Chapter05.Images
import Vasudeva.MetricSpaces.Chapter02.Bases
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Topology TopologicalSpace Chapter02
variable {X : Type*} [MetricSpace X]

theorem definition_5_4_1 (X : Type*) [MetricSpace X] :
    LocallyCompactSpace X ↔ ∀ x : X, ∃ r > 0, IsCompact (closure (ball x r)) := by
  constructor
  · intro localCompact x
    obtain ⟨r, positive, compact⟩ := Metric.exists_isCompact_closedBall x
    exact ⟨r, positive, compact.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall⟩
  · intro balls
    haveI : WeaklyLocallyCompactSpace X := ⟨fun x => by
      obtain ⟨r, positive, compact⟩ := balls x
      exact ⟨_, compact, mem_of_superset (ball_mem_nhds x positive) subset_closure⟩⟩
    infer_instance
abbrev CompactBallClosuresLocally := @definition_5_4_1

theorem example_5_4_2_i :
    LocallyCompactSpace ℝ ∧ (∀ x ε : ℝ, 0 < ε →
      closure (Ioo (x-ε) (x+ε)) = Icc (x-ε) (x+ε) ∧ IsCompact (Icc (x-ε) (x+ε))) ∧
    FailsFiniteSubcover univ (fun n : ℤ => Ioo ((n : ℝ)-1) (n+1)) ∧ ¬CompactSpace ℝ := by
  have failure : FailsFiniteSubcover univ (fun n : ℤ => Ioo ((n : ℝ)-1) (n+1)) := by
    refine ⟨fun _ => isOpen_Ioo, fun x _ => mem_iUnion.mpr ⟨round x, ?_⟩, ?_⟩
    · obtain ⟨lower, upper⟩ := abs_le.mp (abs_sub_round x)
      constructor <;> linarith
    intro indices covers
    obtain ⟨bound, above⟩ := indices.finite_toSet.bddAbove
    obtain ⟨n, selected, _, upper⟩ := mem_iUnion₂.mp (covers (mem_univ ((bound : ℝ)+1)))
    have le : (n : ℝ) ≤ bound := by exact_mod_cast (above selected : n ≤ bound)
    linarith
  exact ⟨inferInstance, fun x ε positive => ⟨closure_Ioo (by linarith), isCompact_Icc⟩,
    failure, fun compact => failure.notCompact (isCompact_univ_iff.mpr compact)⟩
abbrev RealLineLocallyButNotGloballyCompact := example_5_4_2_i

theorem example_5_4_2_ii [Infinite X] (unit : UnitDiscrete X) :
    LocallyCompactSpace X ∧ ¬CompactSpace X ∧ ∀ x : X, closure (ball x (1/2)) = {x} := by
  have singleton (x : X) : closure (ball x (1/2)) = {x} := by
    rw [(example_2_1_2_iii unit x (by norm_num : (0 : ℝ) < 1/2)).1 (by norm_num),
      isClosed_singleton.closure_eq]
  exact ⟨(definition_5_4_1 X).mpr fun x => ⟨1/2, by norm_num, by
    rw [singleton]; exact isCompact_singleton⟩, (remark_5_1_6_discrete unit).2.2, singleton⟩
abbrev DiscreteCompactNeighborhoods := @example_5_4_2_ii

theorem p192_l17 (X : Type*) [MetricSpace X] [CompactSpace X] : LocallyCompactSpace X :=
  inferInstance
abbrev CompactImpliesLocallyCompact := @p192_l17

theorem proposition_5_4_3 {A : Set X} (inhabited : A.Nonempty) {r : ℝ} (positive : 0 < r) :
    {x | infDist x A < r} = thickening r A ∧ IsOpen (thickening r A) ∧ A ⊆ thickening r A :=
  ⟨Set.ext fun _ => (mem_thickening_iff_infDist_lt inhabited).symm, isOpen_thickening,
    self_subset_thickening positive A⟩
abbrev OpenDistanceNeighborhood := @proposition_5_4_3

theorem p192_l27_counterexample :
    let A := ({0, 3} : Set ℝ)
    0 ∈ A ∧ 3 ∈ A ∧ 0 ∈ ball (0 : ℝ) (1 - infDist 0 A) ∧ ¬dist (0 : ℝ) 0 + dist (0 : ℝ) 3 < 1 := by
  intro A
  have center : (0 : ℝ) ∈ A := by simp [A]
  norm_num [infDist_zero_of_mem center, A, Real.dist_eq, mem_ball, infDist_zero_of_mem
    (show (0 : ℝ) ∈ ({0,3} : Set ℝ) by simp)]
abbrev DistantMemberDoesNotControlInfimum := p192_l27_counterexample

-- Errata Vasudeva-041: the proof uses the infimum, not one point of `A`.
theorem p192_l27_corrected (A : Set X) (x : X) (r : ℝ) :
    ball x (r - infDist x A) ⊆ {y | infDist y A < r} := by
  intro y near
  exact lt_of_le_of_lt (infDist_le_infDist_add_dist (x := y) (y := x) (s := A))
    (by linarith [mem_ball.mp near])
abbrev DistanceNeighborhoodBall := @p192_l27_corrected

theorem theorem_5_4_4 [LocallyCompactSpace X] {K : Set X} (compact : IsCompact K) :
    ∃ r > 0, IsCompact (closure (thickening r K)) := by
  obtain ⟨r, positive, larger⟩ := compact.exists_isCompact_cthickening
  exact ⟨r, positive, larger.of_isClosed_subset isClosed_closure
    (closure_minimal (thickening_subset_cthickening r K) isClosed_cthickening)⟩
abbrev CompactClosureOfSmallThickening := @theorem_5_4_4

theorem p193_l27_counterexample :
    IsCompact (univ : Set Unit) ∧ ¬0 < infDist () (univ : Set Unit)ᶜ := by
  simp [isCompact_univ]
abbrev FullNeighborhoodHasEmptyComplement := p193_l27_counterexample

-- `outside` added because of Errata Vasudeva-042.
theorem p193_l27_corrected {K U : Set X} (compact : IsCompact K) (inhabited : K.Nonempty)
    (opened : IsOpen U) (inside : K ⊆ U) (outside : Uᶜ.Nonempty) :
    ∃ x ∈ K, 0 < infDist x Uᶜ ∧ IsMinOn (fun y => infDist y Uᶜ) K x ∧
      thickening (infDist x Uᶜ) K ⊆ U := by
  obtain ⟨x, member, minimum⟩ := compact.exists_isMinOn inhabited
    (continuous_infDist_pt Uᶜ).continuousOn
  refine ⟨x, member, (opened.isClosed_compl.notMem_iff_infDist_pos outside).mp
    (not_not.mpr (inside member)), minimum, ?_⟩
  intro y near
  by_contra omitted
  obtain ⟨z, inK, close⟩ := mem_thickening_iff.mp near
  exact (minimum inK).not_gt ((infDist_le_dist_of_mem (show y ∈ Uᶜ from omitted)).trans_lt
    (by rwa [dist_comm]))
abbrev PositiveMinimumDistanceToExterior := @p193_l27_corrected

def OpenExhaustion (G : ℕ → Set X) :=
  (∀ n, IsOpen (G n) ∧ IsCompact (closure (G n)) ∧ closure (G n) ⊆ G (n+1)) ∧
    ⋃ n, G n = univ

theorem theorem_5_4_5 (X : Type*) [MetricSpace X] [LocallyCompactSpace X] :
    ((∃ G : ℕ → Set X, OpenExhaustion G) ↔ SigmaCompactSpace X) ∧
    (SigmaCompactSpace X ↔ SeparableSpace X) := by
  constructor
  · constructor
    · rintro ⟨G, properties, covers⟩
      refine SigmaCompactSpace_iff_exists_compact_covering.mpr
        ⟨fun n => closure (G n), fun n => (properties n).2.1, ?_⟩
      exact eq_univ_of_univ_subset (covers ▸
        (show ⋃ n, G n ⊆ ⋃ n, closure (G n) from iUnion_mono fun _ => subset_closure))
    · intro countable
      let K := CompactExhaustion.choice X
      have contained (n : ℕ) : closure (interior (K n)) ⊆ K n :=
        closure_minimal interior_subset (K.isCompact n).isClosed
      refine ⟨fun n => interior (K n), fun n => ⟨isOpen_interior,
        (K.isCompact n).of_isClosed_subset isClosed_closure (contained n),
        (contained n).trans (K.subset_interior_succ n)⟩, iUnion_eq_univ_iff.mpr fun x => ?_⟩
      obtain ⟨n, inside⟩ := K.exists_mem x
      exact ⟨n+1, K.subset_interior_succ n inside⟩
  · constructor
    · intro countable
      letI : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
      infer_instance
    · intro separable
      haveI : SecondCountableTopology X := inferInstance
      infer_instance
abbrev ExhaustionSigmaCompactnessSeparability := @theorem_5_4_5

theorem p194_l01 (K D : ℕ → Set X) (covers : ⋃ n, K n = univ)
    (countable : ∀ n, (D n).Countable) (dense : ∀ n, K n ⊆ closure (D n)) :
    (⋃ n, D n).Countable ∧ Dense (⋃ n, D n) := by
  refine ⟨countable_iUnion countable, fun x => ?_⟩
  obtain ⟨n, inside⟩ := iUnion_eq_univ_iff.mp covers x
  exact closure_mono (subset_iUnion D n) (dense n inside)
abbrev DenseUnionFromCountableCover := @p194_l01

theorem p194_l14 [LocallyCompactSpace X] {B : Set (Set X)} (basis : definition_2_3_4 B)
    (countable : B.Countable) :
    {U ∈ B | IsCompact (closure U)}.Countable ∧
      definition_2_3_4 {U ∈ B | IsCompact (closure U)} := by
  refine ⟨countable.mono fun _ member => member.1, fun member => basis.1 member.1,
    isTopologicalBasis_of_isOpen_of_nhds (fun _ member => basis.2.isOpen member.1) ?_⟩
  intro x G inside opened
  obtain ⟨r, positive, compact⟩ := (definition_5_4_1 X).mp inferInstance x
  obtain ⟨U, basic, contains, fits⟩ := basis.2.exists_subset_of_mem_open
    (show x ∈ G ∩ ball x r from ⟨inside, mem_ball_self positive⟩) (opened.inter isOpen_ball)
  exact ⟨U, ⟨basic, compact.of_isClosed_subset isClosed_closure
    (closure_mono (fits.trans inter_subset_right))⟩, contains, fits.trans inter_subset_left⟩
abbrev RetainRelativelyCompactBasisMembers := @p194_l14

theorem p194_l23 [LocallyCompactSpace X] (V : ℕ → Set X)
    (regular : ∀ n, IsOpen (V n) ∧ IsCompact (closure (V n))) (covers : ⋃ n, V n = univ) :
    ∃ G : ℕ → Set X, OpenExhaustion G ∧ G 0 = V 0 ∧
      ∀ n, ∃ r > 0, G (n+1) = V (n+1) ∪ thickening r (closure (G n)) := by
  let Good := {U : Set X // IsOpen U ∧ IsCompact (closure U)}
  choose radius positive compact using fun U : Good => theorem_5_4_4 U.property.2
  let enlarge (n : ℕ) (U : Good) : Good := ⟨V (n+1) ∪ thickening (radius U) (closure U.val),
    (regular _).1.union isOpen_thickening, by
      rw [closure_union]; exact (regular _).2.union (compact U)⟩
  let G : ℕ → Good := Nat.rec ⟨V 0, regular 0⟩ enlarge
  refine ⟨fun n => (G n).val, ⟨fun n => ⟨(G n).property.1, (G n).property.2,
    (self_subset_thickening (positive (G n)) _).trans subset_union_right⟩, ?_⟩,
    rfl, fun n => ⟨_, positive (G n), rfl⟩⟩
  apply iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨n, member⟩ := iUnion_eq_univ_iff.mp covers x
  refine ⟨n, ?_⟩
  cases n with
  | zero => exact member
  | succ n => exact Or.inl member
abbrev BuildExhaustionByThickening := @p194_l23

theorem theorem_5_4_6 [LocallyCompactSpace X] {A : Set X} (either : IsOpen A ∨ IsClosed A) :
    LocallyCompactSpace A := either.elim IsOpen.locallyCompactSpace IsClosed.locallyCompactSpace
abbrev OpenOrClosedLocallyCompactSubspace := @theorem_5_4_6

theorem p194_l29 [LocallyCompactSpace X] {A : Set X} (opened : IsOpen A)
    {x : X} (member : x ∈ A) :
    ∃ r > 0, closure (ball x r) ⊆ A ∧ IsCompact (closure (ball x r)) := by
  obtain ⟨δ, positive, inside⟩ := Metric.isOpen_iff.mp opened x member
  obtain ⟨s, radius, compact⟩ := (definition_5_4_1 X).mp inferInstance x
  refine ⟨min (δ/2) s, lt_min (half_pos positive) radius,
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball
      ((min_le_left _ s).trans_lt (half_lt_self positive))).trans inside),
    compact.of_isClosed_subset isClosed_closure (closure_mono (ball_subset_ball
      (min_le_right _ _)))⟩
abbrev RelativelyCompactBallInsideOpenSet := @p194_l29

theorem p194_l39 {A : Set X} (closed : IsClosed A) {T : Set X} (inside : T ⊆ A) :
    Subtype.val '' closure ((Subtype.val : A → X) ⁻¹' T) = closure T := by
  have image : (Subtype.val : A → X) '' (Subtype.val ⁻¹' T) = T :=
    image_preimage_eq_of_subset (by simpa using inside)
  ext x
  constructor
  · rintro ⟨y, member, rfl⟩
    simpa only [image] using closure_subtype.mp member
  · intro member
    exact ⟨⟨x, closure_minimal inside closed member⟩, closure_subtype.mpr
      (by rw [image]; exact member), rfl⟩
abbrev ClosedSubspaceClosureAgreement := @p194_l39

end Vasudeva.MetricSpaces.Chapter05
