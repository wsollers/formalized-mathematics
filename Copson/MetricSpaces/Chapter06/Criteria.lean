import Copson.MetricSpaces.Chapter06.Nets

open Set Filter Metric Topology
namespace Copson.MetricSpaces.Chapter06
universe u
variable {X : Type u} [MetricSpace X] {ι : Type*} {family : ι → Set X}

theorem p083_l08 (fails : ¬ ∃ ε > 0, ∀ x : X, ∃ i, ball x ε ⊆ family i) :
    ∃ centers : ℕ → X, ∀ n i, ¬ ball (centers n) (MeshRadius n) ⊆ family i := by
  push Not at fails
  choose centers bad using fun n => fails _ (meshPositive n)
  exact ⟨centers, bad⟩
abbrev BadCentersAtEveryReciprocalScale := @p083_l08

theorem p083_l15 {terms : ℕ → X} {point : X} (cover : OpenCover family)
    (converges : Tendsto terms atTop (𝓝 point)) {indices : ℕ → ℕ}
    (increasing : StrictMono indices) :
    ∃ i k, ball point (2 * MeshRadius k) ⊆ family i ∧
      ∀ᶠ n in atTop, k < indices n ∧ terms n ∈ ball point (MeshRadius k) ∧
        ball (terms n) (MeshRadius (indices n)) ⊆ ball (terms n) (MeshRadius k) ∧
        ball (terms n) (MeshRadius k) ⊆ ball point (2 * MeshRadius k) := by
  obtain ⟨i, contains⟩ := mem_iUnion.mp (cover.2 (mem_univ point))
  obtain ⟨radius, positive, inside⟩ := Metric.isOpen_iff.mp (cover.1 i) point contains
  obtain ⟨k, small⟩ := exists_nat_one_div_lt (half_pos positive)
  change MeshRadius k < radius / 2 at small
  refine ⟨i, k, (ball_subset_ball (by linarith : 2 * MeshRadius k ≤ radius)).trans inside, ?_⟩
  filter_upwards [increasing.tendsto_atTop.eventually (eventually_gt_atTop k),
    converges.eventually (ball_mem_nhds _ (meshPositive k))] with n late near
  refine ⟨late, near, ball_subset_ball (meshDescending late.le), fun x close => mem_ball.mpr ?_⟩
  rw [two_mul]
  exact (dist_triangle _ (terms n) _).trans_lt (add_lt_add (mem_ball.mp close) (mem_ball.mp near))
abbrev LateSelectedBallsFitInsideCoverMember := @p083_l15

theorem p083_l04 [SeqCompactSpace X] (cover : OpenCover family) :
    ∃ ε > 0, ∀ x : X, ∃ i, ball x ε ⊆ family i := by
  by_contra fails
  obtain ⟨centers, bad⟩ := p083_l08 fails
  obtain ⟨point, indices, increasing, converges⟩ := SeqCompactSpace.tendsto_subseq centers
  obtain ⟨i, _, inside, eventual⟩ := p083_l15 cover converges increasing
  obtain ⟨n, _, _, first, second⟩ := eventual.exists
  exact bad (indices n) i (first.trans (second.trans inside))
abbrev SequentialLebesgueNumber := @p083_l04

theorem p083_l26 {ε : ℝ} (fits : ∀ x : X, ∃ i, ball x ε ⊆ family i)
    {centers : Set X} (net : EpsilonNet ε centers) :
    ∃ chosen : Finset ι, univ ⊆ ⋃ i ∈ chosen, family i := by
  classical
  choose pick contains using fits
  refine ⟨(net.1.image pick).toFinset, fun x _ => ?_⟩
  obtain ⟨center, member, near⟩ := mem_iUnion₂.mp (net.2 (mem_univ x))
  exact mem_iUnion₂.mpr ⟨pick center, (net.1.image pick).mem_toFinset.mpr ⟨center, member, rfl⟩,
    contains center near⟩
abbrev NetGivesFiniteSubcover := @p083_l26

theorem p083_l25 [SeqCompactSpace X] : CompactSpace X := by
  apply p078_l13.mpr
  intro I family cover
  obtain ⟨ε, positive, fits⟩ := p083_l04 cover
  obtain ⟨centers, net⟩ := p081_l20_b (X := X) positive
  exact p083_l26 fits net
abbrev SequentialImpliesCompact := @p083_l25

theorem p084_l08 : CompactSpace X ↔ BolzanoWeierstrass X :=
  p078_l21.trans p079_l13
abbrev CompactIffBolzanoWeierstrass := @p084_l08

theorem p084_l09 : CompactSpace X ↔ SeqCompactSpace X :=
  ⟨fun compact => p079_l32, fun sequential => p083_l25⟩
abbrev CompactIffSequential := @p084_l09

theorem p084_l10 : CompactSpace X ↔ CompleteSpace X ∧ TotallyBoundedSpace X := by
  rw [p084_l09]
  exact ⟨fun sequential => (p081_l02 (X := X)).symm, fun ⟨complete, total⟩ => p082_l04 total⟩
abbrev CompactIffCompleteAndTotallyBounded := @p084_l10

def p084_l13 (family : ι → Set X) : Prop :=
  ∀ chosen : Finset ι, (⋂ i ∈ chosen, family i).Nonempty
abbrev FiniteIntersectionProperty (family : ι → Set X) := p084_l13 family

theorem p084_l22 (closed : ∀ i, IsClosed (family i)) :
    (⋂ i, family i) = ∅ ↔ OpenCover (fun i => (family i)ᶜ) := by
  unfold OpenCover p078_l07
  rw [← compl_iInter]
  constructor
  · intro empty
    exact ⟨fun i => (closed i).isOpen_compl, by simp [empty]⟩
  · intro cover
    exact eq_empty_of_forall_notMem fun x inside => cover.2 (mem_univ x) inside
abbrev EmptyIntersectionByComplementCover := @p084_l22

theorem p084_l25 [CompactSpace X] (closed : ∀ i, IsClosed (family i))
    (empty : (⋂ i, family i) = ∅) :
    ∃ chosen : Finset ι, (⋃ i ∈ chosen, (family i)ᶜ) = univ ∧ (⋂ i ∈ chosen, family i) = ∅ := by
  obtain ⟨chosen, avoids⟩ := isCompact_univ.elim_finite_subfamily_closed family closed
    (by rw [empty, inter_empty])
  rw [univ_inter] at avoids
  refine ⟨chosen, ?_, avoids⟩
  simpa only [compl_iInter, compl_empty] using congrArg (fun A : Set X => Aᶜ) avoids
abbrev FiniteComplementCoverAndEmptyIntersection := @p084_l25

theorem p085_l02 (noncompact : ¬ CompactSpace X) :
    ∃ (I : Type u) (_ : Infinite I) (cover : I → Set X), OpenCover cover ∧
      ∀ chosen : Finset I, (⋃ i ∈ chosen, cover i) ⊂ univ := by
  classical
  by_contra noWitness
  apply noncompact
  apply p078_l13.mpr
  intro I cover valid
  rcases finite_or_infinite I with finite | infinite
  · letI := Fintype.ofFinite I
    exact ⟨Finset.univ, by simpa using valid.2⟩
  · by_contra noSelection
    exact noWitness ⟨I, infinite, cover, valid, fun chosen =>
      ⟨subset_univ _, fun covered => noSelection ⟨chosen, covered⟩⟩⟩
abbrev NoncompactSpaceHasCoverWithoutFiniteSelection := @p085_l02

theorem p085_l04 (cover : OpenCover family)
    (proper : ∀ chosen : Finset ι, (⋃ i ∈ chosen, family i) ⊂ univ) :
    (∀ i, IsClosed (family i)ᶜ) ∧ FiniteIntersectionProperty (fun i => (family i)ᶜ) ∧
      (⋂ i, (family i)ᶜ) = ∅ := by
  refine ⟨fun i => (cover.1 i).isClosed_compl, fun chosen => ?_, ?_⟩
  · obtain ⟨x, _, missed⟩ := not_subset.mp (proper chosen).2
    exact ⟨x, mem_iInter₂.mpr fun i selected inside => missed (mem_iUnion₂.mpr ⟨i, selected, inside⟩)⟩
  · apply eq_empty_of_forall_notMem
    intro x inside
    obtain ⟨i, member⟩ := mem_iUnion.mp (cover.2 (mem_univ x))
    exact mem_iInter.mp inside i member
abbrev ComplementFamilyWitnessesFailure := @p085_l04

theorem p084_l18 : CompactSpace X ↔ ∀ (I : Type u) [Infinite I] (family : I → Set X),
    (∀ i, IsClosed (family i)) → FiniteIntersectionProperty family → (⋂ i, family i).Nonempty := by
  constructor
  · intro compact I infinite family closed finite
    exact CompactSpace.iInter_nonempty closed finite
  · intro intersection
    by_contra noncompact
    obtain ⟨I, infinite, cover, covers, proper⟩ := p085_l02 noncompact
    obtain ⟨closed, finite, empty⟩ := p085_l04 covers proper
    exact (intersection I _ closed finite).ne_empty empty
abbrev CompactnessByFiniteIntersectionProperty := @p084_l18

end Copson.MetricSpaces.Chapter06
