import Copson.MetricSpaces.Chapter07.Continuity
import Copson.MetricSpaces.Chapter06.Covers
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section
open Filter Set Metric Function Topology
namespace Copson.MetricSpaces.Chapter07

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {A : Set X}

theorem p101_l35 [CompactSpace X] (regular : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous regular
abbrev CompactDomainUniformContinuity := @p101_l35

theorem p102_l02 : UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y⦄,
    dist x y < δ → dist (f x) (f y) < ε := Metric.uniformContinuous_iff
abbrev UniformRadiusCriterion := @p102_l02

theorem p102_l08 (regular : Continuous f) (a : X) {ε : ℝ} (positive : 0 < ε) :
    {δ : ℝ | 0 < δ ∧ MapsTo f (ball a δ) (ball (f a) ε)}.Infinite := by
  obtain ⟨δ, valid, control⟩ := p095_l13.mp (regular.continuousAt (x := a)) ε positive
  exact (Ioo_infinite valid).mono fun _ inside =>
    ⟨inside.1, fun _ near => control (ball_subset_ball inside.2.le near)⟩
abbrev InfinitelyManyLocalTolerances := @p102_l08

theorem p102_l13 (δ : X → ℝ) (positive : ∀ x, 0 < δ x) :
    (∀ x, IsOpen (ball x (δ x / 2))) ∧ univ ⊆ ⋃ x, ball x (δ x / 2) :=
  ⟨fun _ => isOpen_ball, fun x _ => mem_iUnion.mpr
    ⟨x, mem_ball_self (half_pos (positive x))⟩⟩
abbrev HalfRadiusCover := @p102_l13

theorem p102_l15 [CompactSpace X] [Nonempty X] (δ : X → ℝ) (positive : ∀ x, 0 < δ x) :
    ∃ centers : Finset X, univ ⊆ ⋃ x ∈ centers, ball x (δ x / 2) ∧
      ∃ least ∈ centers, ∀ x ∈ centers, δ least ≤ δ x := by
  obtain ⟨opened, cover⟩ := p102_l13 δ positive
  obtain ⟨centers, finiteCover⟩ := isCompact_univ.elim_finite_subcover _ opened cover
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, contains⟩ := mem_iUnion.mp (finiteCover (mem_univ x))
  obtain ⟨member, _⟩ := mem_iUnion.mp contains
  exact ⟨centers, finiteCover, centers.exists_min_image δ ⟨a, member⟩⟩
abbrev FiniteSubcoverAndMinimum := @p102_l15

theorem p102_l20 {a x y : X} {ε δ least : ℝ}
    (control : MapsTo f (ball a δ) (ball (f a) ε)) (minimum : least ≤ δ)
    (covered : x ∈ ball a (δ / 2)) (near : dist x y < least / 2) :
    y ∈ ball a δ ∧ dist (f x) (f a) < ε ∧ dist (f y) (f a) < ε ∧
      dist (f x) (f y) < 2 * ε := by
  have first := mem_ball.mp covered
  have second : y ∈ ball a δ := mem_ball.mpr (by linarith [dist_triangle y x a, dist_comm x y])
  have closeX := mem_ball.mp (control (mem_ball.mpr (by linarith [dist_nonneg (x := x) (y := a)] :
    dist x a < δ)))
  have closeY := mem_ball.mp (control second)
  exact ⟨second, closeX, closeY, by linarith [dist_triangle (f x) (f a) (f y), dist_comm (f a) (f y)]⟩
abbrev TwiceToleranceOnCover := @p102_l20

theorem p102_l28 {ε least : ℝ} (radius : X → ℝ) (centers : Finset X)
    (control : ∀ a ∈ centers, MapsTo f (ball a (radius a)) (ball (f a) (ε / 2)))
    (minimum : ∀ a ∈ centers, least ≤ radius a)
    (cover : univ ⊆ ⋃ a ∈ centers, ball a (radius a / 2))
    {x y : X} (near : dist x y < least / 2) : dist (f x) (f y) < ε := by
  obtain ⟨a, hit⟩ := mem_iUnion.mp (cover (mem_univ x))
  obtain ⟨member, inside⟩ := mem_iUnion.mp hit
  have bound := (p102_l20 (control a member) (minimum a member) inside near).2.2.2
  linarith
abbrev HalfToleranceBeforeTakingMinimum := @p102_l28

theorem p102_l30 [CompactSpace X] (regular : Continuous f) (onto : Surjective f) :
    CompactSpace Y := ⟨by simpa [onto.range_eq] using isCompact_range regular⟩
abbrev CompactSurjectiveImage := @p102_l30

theorem p102_l32 [CompactSpace X] (regular : Continuous f) (onto : Surjective f)
    (terms : ℕ → Y) : ∃ (lifts : ℕ → X) (indices : ℕ → ℕ) (x : X),
      f ∘ lifts = terms ∧ StrictMono indices ∧ Tendsto (lifts ∘ indices) atTop (𝓝 x) ∧
        Tendsto (terms ∘ indices) atTop (𝓝 (f x)) := by
  choose lifts equal using fun n => onto (terms n)
  obtain ⟨x, indices, increasing, converges⟩ := CompactSpace.tendsto_subseq lifts
  have same : f ∘ lifts = terms := funext equal
  exact ⟨lifts, indices, x, same, increasing, converges, by
    rw [← same]
    exact (regular.tendsto x).comp converges⟩
abbrev LiftSequenceAndSelect := @p102_l32

theorem p103_l06 (regular : Continuous f) (compact : IsCompact A) : IsCompact (f '' A) :=
  compact.image regular
abbrev CompactSubsetImage := @p103_l06

theorem p103_l08 : IsCompact A ↔ CompactSpace A := isCompact_iff_compactSpace
abbrev CompactInducedSubspace := @p103_l08

theorem p103_l13 [CompactSpace X] (regular : Continuous f) : IsClosedMap f :=
  fun _ closed => (closed.isCompact.image regular).isClosed
abbrev ContinuousClosedMapOnCompactSpace := @p103_l13

theorem p103_l16 [CompactSpace X] (regular : Continuous f) (closed : IsClosed A) :
    IsCompact (f '' A) ∧ Bornology.IsBounded (f '' A) :=
  ⟨closed.isCompact.image regular, (closed.isCompact.image regular).isBounded⟩
abbrev BoundedCompactImageOfClosedSet := @p103_l16

theorem p103_l18 [CompactSpace X] (regular : Continuous f) (bijective : Bijective f) :
    IsHomeomorph f := isHomeomorph_iff_continuous_bijective.mpr ⟨regular, bijective⟩
abbrev CompactBijectionIsHomeomorphism := @p103_l18

end Copson.MetricSpaces.Chapter07
