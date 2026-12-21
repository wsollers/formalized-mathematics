import Copson.MetricSpaces.Chapter03.Density
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Clopen

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter03

variable {X ι : Type*} [MetricSpace X] {A : Set X}

theorem p044_l25 (finite : A.Finite) : IsClosed A := finite.isClosed
abbrev FiniteSetsClosed := @p044_l25

theorem p044_l26 (X : Type*) [MetricSpace X] : IsClopen (∅ : Set X) := isClopen_empty
abbrev EmptySetClopen := p044_l26

theorem p044_l26_b (X : Type*) [MetricSpace X] : IsClopen (univ : Set X) := isClopen_univ
abbrev WholeSpaceClopen := p044_l26_b

abbrev twinDiscs := ball (1 : ℂ) 1 ∪ ball (-1) 1
abbrev rightDisc : Set twinDiscs := Subtype.val ⁻¹' ball (1 : ℂ) 1
abbrev leftDisc : Set twinDiscs := Subtype.val ⁻¹' ball (-1 : ℂ) 1

theorem p044_l28 :
    twinDiscs = {z : ℂ | ‖z - 1‖ < 1 ∨ ‖z + 1‖ < 1} ∧
      ∀ z w : twinDiscs, dist z w = ‖z.val - w.val‖ := by
  refine ⟨?_, fun z w => dist_eq_norm z.val w.val⟩
  ext z
  simp only [twinDiscs, mem_union, mem_ball, dist_eq_norm, sub_neg_eq_add, mem_setOf_eq]
abbrev TangentDiscSubspace := p044_l28

theorem p044_l31 : rightDiscᶜ = leftDisc := by
  have apart : Disjoint (ball (1 : ℂ) 1) (ball (-1) 1) := by
    apply ball_disjoint_ball
    rw [dist_eq_norm, show (1 : ℂ) - (-1) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  ext z
  have either : z.val ∈ ball (1 : ℂ) 1 ∨ z.val ∈ ball (-1 : ℂ) 1 := z.property
  exact ⟨fun notRight => either.resolve_left notRight,
    fun inLeft inRight => disjoint_left.mp apart inRight inLeft⟩
abbrev RelativeDiscComplements := p044_l31

theorem p044_l33 : IsClopen rightDisc ∧ IsClopen leftDisc ∧
    rightDisc.Nonempty ∧ leftDisc.Nonempty := by
  have rightOpen : IsOpen rightDisc := isOpen_ball.preimage continuous_subtype_val
  have leftOpen : IsOpen leftDisc := isOpen_ball.preimage continuous_subtype_val
  have rightClosed : IsClosed rightDisc := isOpen_compl_iff.mp (p044_l31.symm ▸ leftOpen)
  have leftClosed : IsClosed leftDisc := p044_l31 ▸ rightOpen.isClosed_compl
  exact ⟨⟨rightClosed, rightOpen⟩, ⟨leftClosed, leftOpen⟩,
    ⟨⟨1, Or.inl (mem_ball_self one_pos)⟩, mem_ball_self one_pos⟩,
    ⟨⟨-1, Or.inr (mem_ball_self one_pos)⟩, mem_ball_self one_pos⟩⟩
abbrev BothRelativeDiscsClopen := p044_l33

theorem p044_l35 : ¬ IsClosed (ball (1 : ℂ) 1) ∧ ¬ IsClosed (ball (-1 : ℂ) 1) := by
  have excludes (center : ℂ) (unit : ‖center‖ = 1) : ¬ IsClosed (ball center 1) := by
    intro closed
    have limit : (0 : ℂ) ∈ closure (ball center 1) := by
      simpa only [closure_ball center one_ne_zero, mem_closedBall, dist_zero_left, unit]
        using (le_refl (1 : ℝ))
    have inside := closed.closure_subset limit
    rw [mem_ball, dist_zero_left, unit] at inside
    exact lt_irrefl _ inside
  exact ⟨excludes _ norm_one, excludes _ (by rw [norm_neg, norm_one])⟩
abbrev DiscsNotClosedInAmbientPlane := p044_l35

theorem p045_l04 (closed : IsClosed A) : IsOpen Aᶜ := closed.isOpen_compl
abbrev ClosedComplementOpen := @p045_l04

theorem p045_l04_b (opened : IsOpen A) : IsClosed Aᶜ := opened.isClosed_compl
abbrev OpenComplementClosed := @p045_l04_b

theorem p045_l06 (A : Set X) : IsClosed A ↔ IsOpen Aᶜ := isOpen_compl_iff.symm
abbrev ClosedIffOpenComplement := @p045_l06

theorem p045_l07 : IsOpen (Iio (0 : ℝ)) ∧ (Iio (0 : ℝ))ᶜ = Ici 0 ∧ IsClosed (Ici (0 : ℝ)) :=
  ⟨isOpen_Iio, compl_Iio, isClosed_Ici⟩
abbrev OppositeRays := p045_l07

theorem p045_l08 :
    let segment := Icc (-1 : ℝ) 1
    let upper := {x : segment | x.val ∈ Icc 0 1}
    let lower := {x : segment | x.val ∈ Ico (-1) 0}
    IsClosed upper ∧ upperᶜ = lower ∧ IsOpen lower := by
  intro segment upper lower
  have closed : IsClosed upper := isClosed_Icc.preimage continuous_subtype_val
  have same : upperᶜ = lower := by
    ext x
    change ¬ (0 ≤ x.val ∧ x.val ≤ 1) ↔ -1 ≤ x.val ∧ x.val < 0
    simp [x.property.1, x.property.2, not_le]
  exact ⟨closed, same, same ▸ closed.isOpen_compl⟩
abbrev SegmentRelativeHalves := p045_l08

theorem p045_l14 (closed : IsClosed A) {x : X} (outside : x ∉ A) :
    ∃ radius > 0, Disjoint (ball x radius) A :=
  (p042_l33 x A).mp (by rw [p043_l03, closed.closure_eq]; exact outside)
abbrev MissingBallOutsideClosedSet := @p045_l14

theorem p045_l25 (center : X) {radius : ℝ} (_positive : 0 < radius) :
    IsClosed (closedBall center radius) := isClosed_closedBall
abbrev ClosedBallClosed := @p045_l25

theorem p045_l29 {center y : X} {radius margin : ℝ} (positive : 0 < margin)
    (gap : dist y center = radius + 2 * margin) :
    ball y margin ⊆ {z | radius + margin < dist z center} := by
  intro z inside
  change radius + margin < dist z center
  linarith [mem_ball.mp inside, dist_triangle y z center, dist_comm z y]
abbrev HalfGapOutsideClosedBall := @p045_l29

theorem p045_l33 (center : X) {radius : ℝ} (_positive : 0 < radius) :
    ball center radius ⊆ closedBall center radius ∧
      closure (ball center radius) ⊆ closedBall center radius :=
  ⟨ball_subset_closedBall, closure_ball_subset_closedBall⟩
abbrev ClosedBallBoundsClosure := @p045_l33

theorem p046_l07 (family : ι → Set X) (closed : ∀ i, IsClosed (family i)) :
    IsClosed (⋂ i, family i) := isClosed_iInter closed
abbrev ArbitraryClosedIntersection := @p046_l07

theorem p046_l14 [Finite ι] (family : ι → Set X) (closed : ∀ i, IsClosed (family i)) :
    IsClosed (⋃ i, family i) := isClosed_iUnion_of_finite closed
abbrev FiniteClosedUnion := @p046_l14

def growingSegment (n : ℕ) := Icc (1 / (n + 1 : ℝ)) 1

theorem p046_l16 : (∀ n, IsClosed (growingSegment n)) ∧
    (⋃ n, growingSegment n) = Ioc 0 1 ∧ ¬ IsClosed (Ioc (0 : ℝ) 1) := by
  refine ⟨fun _ => isClosed_Icc, ?_, ?_⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, lower, upper⟩
      exact ⟨lt_of_lt_of_le (by positivity) lower, upper⟩
    · rintro ⟨positive, upper⟩
      obtain ⟨n, small⟩ := exists_nat_one_div_lt positive
      exact ⟨n, small.le, upper⟩
  · intro closed
    have endpoint : (0 : ℝ) ∈ closure (Ioc 0 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    exact (lt_irrefl _) (closed.closure_subset endpoint).1
abbrev InfiniteClosedUnionFailure := p046_l16

theorem p046_l21 (A : Set X) : closure A = ⋂₀ {F | IsClosed F ∧ A ⊆ F} := rfl
abbrev IntersectionOfClosedSupersets := @p046_l21

theorem p046_l29 (A : Set X) : IsLeast {F | IsClosed F ∧ A ⊆ F} (closure A) :=
  ⟨⟨isClosed_closure, subset_closure⟩, fun _ member => closure_minimal member.2 member.1⟩
abbrev LeastClosedSuperset := @p046_l29

end Copson.MetricSpaces.Chapter03
