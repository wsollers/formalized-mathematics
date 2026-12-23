import Zorich.MathematicalAnalysis2.Chapter09.FunctionMetrics
import Zorich.MathematicalAnalysis1.Chapter07.Neighborhoods

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric
open Zorich.MathematicalAnalysis1.Chapter07

variable {X ι : Type*} [MetricSpace X] {r : ℝ}

-- PDF 22:9–13. The text writes the center as the first argument.
theorem definition_9_1_2 (a : X) (r : ℝ) (_ : 0 < r) :
    ball a r = {x | dist a x < r} := by
  ext x
  rw [mem_ball, dist_comm, mem_setOf_eq]

-- PDF 22:16–18. The strict pointwise bound is uniform here because the
-- maximum in (9.6) is achieved at an argument in the closed interval.
theorem example_9_1_11 {a b : ℝ} (ab : a ≤ b) :
    ball (0 : SegmentFunction a b) 1 = {f | ∀ x, |f x| < 1} := by
  ext f
  obtain ⟨⟨x, attained⟩, bound⟩ := p020_l24 ab f 0
  rw [mem_ball, mem_setOf_eq]
  constructor
  · intro small y
    have atPoint : |f y - (0 : SegmentFunction a b) y| ≤ dist f 0 := bound ⟨y, rfl⟩
    simpa using atPoint.trans_lt small
  · intro small
    rw [← attained]
    simpa using small x

-- PDF 22:19–23. Inside the square use the ambient Euclidean distance,
-- with the radius compared to the half-diagonal, including its endpoint.
abbrev UnitSquare := {x : Point 2 // ∀ i, x i ∈ Icc (0 : ℝ) 1}
abbrev SquareInterior := {x : Point 2 // ∀ i, x i ∈ Ioo (0 : ℝ) 1}
def squareCenter : UnitSquare := ⟨!₂[1/2, 1/2], by intro i; fin_cases i <;> norm_num⟩
def interiorCenter : SquareInterior := ⟨!₂[1/2, 1/2], by intro i; fin_cases i <;> norm_num⟩

theorem p022_l19 : definition_9_1_1 (dist : UnitSquare → UnitSquare → ℝ) ∧
    ∀ x y : UnitSquare, dist x y = dist (x : Point 2) (y : Point 2) :=
  ⟨definition_9_1_1.ofMetricSpace, fun _ _ => rfl⟩

private lemma centerFormula (x : Point 2) :
    dist x !₂[1/2, 1/2] = √((x 0 - 1/2)^2 + (x 1 - 1/2)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma halfDiagonal : √((1 : ℝ)/2) = √2/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
    Real.sqrt_nonneg 2, Real.sqrt_nonneg (1/2)]

theorem example_9_1_12_obstruction :
    ∃ x : UnitSquare, dist x squareCenter = √2/2 ∧ x ∉ ball squareCenter (√2/2) := by
  let corner : UnitSquare := ⟨0, by simp⟩
  have distance : dist corner squareCenter = √2/2 := by
    change dist (0 : Point 2) !₂[1/2, 1/2] = _
    rw [centerFormula, ← halfDiagonal]
    norm_num
  exact ⟨corner, distance, by rw [mem_ball, distance]; exact lt_irrefl _⟩

theorem example_9_1_12_corrected (ρ : ℝ) :
    (ball squareCenter ρ = univ ↔ √2/2 < ρ) ∧
      (√2/2 ≤ ρ → ball interiorCenter ρ = univ) := by
  constructor
  · constructor
    · intro full
      obtain ⟨corner, distance, _⟩ := example_9_1_12_obstruction
      rw [← distance, ← mem_ball, full]
      exact mem_univ _
    · intro larger
      apply eq_univ_of_forall
      intro x
      have side (i) : (x.val i - 1/2)^2 ≤ 1/4 := by
        nlinarith [(x.property i).1, (x.property i).2]
      change dist x.val !₂[1/2, 1/2] < ρ
      rw [centerFormula]
      refine lt_of_le_of_lt ?_ larger
      rw [← halfDiagonal]
      exact Real.sqrt_le_sqrt (by linarith [side 0, side 1])
  · intro sufficient
    apply eq_univ_of_forall
    intro x
    have side (i) : (x.val i - 1/2)^2 < 1/4 := by
      nlinarith [(x.property i).1, (x.property i).2]
    change dist x.val !₂[1/2, 1/2] < ρ
    rw [centerFormula]
    refine lt_of_lt_of_le ?_ sufficient
    rw [← halfDiagonal]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [side 0, side 1])

-- PDF 22:26–31. Choose the positive distance left to the sphere.
theorem definition_9_1_3 (G : Set X) :
    IsOpen G ↔ ∀ x ∈ G, ∃ δ > 0, ball x δ ⊆ G := Metric.isOpen_iff

theorem p022_l28 : IsOpen (univ : Set X) ∧ IsOpen (∅ : Set X) := by
  constructor
  · exact (definition_9_1_3 _).mpr fun _ _ => ⟨1, zero_lt_one, subset_univ _⟩
  · exact (definition_9_1_3 _).mpr fun _ h => h.elim

theorem p022_l29 (a : X) (r : ℝ) : IsOpen (ball a r) := by
  refine (definition_9_1_3 _).mpr fun x inside =>
    ⟨r - dist x a, sub_pos.mpr inside, ?_⟩
  intro y near
  exact (dist_triangle y x a).trans_lt (lt_sub_iff_add_lt.mp (mem_ball.mp near))

-- The scan has ≥ at PDF 22:30. A point on the unit sphere of the
-- real line has points of the ball arbitrarily close to it.
theorem p022_l30_obstruction : ¬ IsOpen {x : ℝ | 1 ≤ dist 0 x} := by
  intro outside
  obtain ⟨δ, positive, inside⟩ := (definition_9_1_3 _).mp outside 1 (by simp)
  let step := min (δ/2) (1/2)
  have small : step < δ := (min_le_left _ _).trans_lt (by linarith)
  have oneSide : step ≤ 1/2 := min_le_right _ _
  have forward : 0 < step := by unfold step; positivity
  have near : 1 - step ∈ ball (1:ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos forward]
    exact small
  have far : 1 ≤ dist (0 : ℝ) (1-step) := inside near
  rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at far
  linarith

theorem p022_l30_corrected (a : X) (r : ℝ) : IsOpen {x | r < dist a x} := by
  refine (definition_9_1_3 _).mpr fun x outside =>
    ⟨dist a x - r, sub_pos.mpr outside, ?_⟩
  intro y near
  change r < dist a y
  linarith [mem_ball.mp near, dist_triangle a y x]

-- PDF 22:32–36. The strict exterior is exactly the required complement.
theorem definition_9_1_4 (F : Set X) : IsClosed F ↔ IsOpen Fᶜ := isOpen_compl_iff.symm

theorem p022_l34 (a : X) (r : ℝ) :
    closedBall a r = {x | dist a x ≤ r} ∧ IsClosed (closedBall a r) := by
  have identity : closedBall a r = {x | dist a x ≤ r} := by
    ext x
    rw [mem_closedBall, dist_comm, mem_setOf_eq]
  refine ⟨identity, (definition_9_1_4 _).mpr ?_⟩
  rw [identity, compl_setOf]
  simpa only [not_le] using p022_l30_corrected a r

-- PDF 23:3–17. The author refers to §7.1 Proposition 1. Repeat its
-- ball argument and take complements for the two closed families.
theorem proposition_9_1_1_a {G : ι → Set X} (family : ∀ i, IsOpen (G i)) :
    IsOpen (⋃ i, G i) := by
  apply (definition_9_1_3 _).mpr
  intro x member
  obtain ⟨i, atIndex⟩ := mem_iUnion.mp member
  obtain ⟨δ, positive, inside⟩ := (definition_9_1_3 _).mp (family i) x atIndex
  exact ⟨δ, positive, inside.trans (subset_iUnion G i)⟩

theorem proposition_9_1_1_b [Finite ι] {G : ι → Set X} (family : ∀ i, IsOpen (G i)) :
    IsOpen (⋂ i, G i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl empty => simp
  | inr inhabited =>
    letI := Fintype.ofFinite ι
    apply (definition_9_1_3 _).mpr
    intro x member
    choose δ positive inside using fun i =>
      (definition_9_1_3 _).mp (family i) x (mem_iInter.mp member i)
    obtain ⟨j, _, smallest⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
    exact ⟨δ j, positive j, subset_iInter fun i =>
      (ball_subset_ball (smallest i (Finset.mem_univ i))).trans (inside i)⟩

theorem proposition_9_1_1_a_prime {F : ι → Set X} (family : ∀ i, IsClosed (F i)) :
    IsClosed (⋂ i, F i) := by
  rw [definition_9_1_4, compl_iInter]
  exact proposition_9_1_1_a fun i => (definition_9_1_4 _).mp (family i)

theorem proposition_9_1_1_b_prime [Finite ι] {F : ι → Set X} (family : ∀ i, IsClosed (F i)) :
    IsClosed (⋃ i, F i) := by
  rw [definition_9_1_4, compl_iUnion]
  exact proposition_9_1_1_b fun i => (definition_9_1_4 _).mp (family i)

-- PDF 23:18–26. All book neighborhoods are themselves open sets.
def definition_9_1_5 (x : X) (U : Set X) : Prop := IsOpen U ∧ x ∈ U

-- In the first clause of Definition 6 the scan says “contained in X”.
-- Such a neighborhood exists even when the proposed set E is empty.
def definition_9_1_6_printed (x : X) : Prop :=
  ∃ U ⊆ (univ : Set X), definition_9_1_5 x U

theorem p023_l21_obstruction (x : X) :
    definition_9_1_6_printed x ∧ x ∉ interior (∅ : Set X) :=
  ⟨⟨univ, subset_rfl, (p022_l28 (X := X)).1, mem_univ _⟩, by simp⟩

theorem definition_9_1_6_interior (E : Set X) (x : X) :
    x ∈ interior E ↔ ∃ U ⊆ E, definition_9_1_5 x U := mem_interior

theorem definition_9_1_6_exterior (E : Set X) (x : X) :
    x ∈ interior Eᶜ ↔ ∃ U ⊆ Eᶜ, definition_9_1_5 x U :=
  definition_9_1_6_interior Eᶜ x

theorem definition_9_1_6_boundary (E : Set X) (x : X) :
    x ∈ frontier E ↔ x ∉ interior E ∧ x ∉ interior Eᶜ := by
  simp only [frontier_eq_inter_compl_interior, mem_inter_iff, mem_compl_iff]

theorem p023_l24 (E : Set X) (x : X) :
    x ∈ frontier E ↔ ∀ U, definition_9_1_5 x U →
      (U ∩ E).Nonempty ∧ (U ∩ Eᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, _root_.mem_closure_iff, _root_.mem_closure_iff]
  constructor
  · rintro ⟨inside, outside⟩ U ⟨opened, member⟩
    exact ⟨inside U opened member, outside U opened member⟩
  intro meets
  exact ⟨fun U opened member => (meets U ⟨opened, member⟩).1,
    fun U opened member => (meets U ⟨opened, member⟩).2⟩

-- PDF 23:27–31. In an arbitrary metric, the closed ball may be larger
-- than the closure of the open ball. Check the two assertions separately.
theorem example_9_1_13 (a : X) (r : ℝ) : interior (ball a r) = ball a r :=
  (p022_l29 a r).interior_eq

theorem p023_l29_obstruction :
    (1 : ℕ) ∈ interior (ball (0 : ℕ) 1)ᶜ ∧ (1 : ℕ) ∈ closedBall (0 : ℕ) 1 := by
  constructor
  · apply (definition_9_1_6_exterior _ _).mpr
    exact ⟨{1}, by simp [Nat.dist_eq], isOpen_discrete _, rfl⟩
  · simp [Nat.dist_eq]

theorem p023_l29_corrected (a : X) (r : ℝ) :
    (closedBall a r)ᶜ ⊆ interior (ball a r)ᶜ ∧
      interior (ball a r)ᶜ = (closure (ball a r))ᶜ := by
  refine ⟨?_, interior_compl⟩
  intro x outside
  apply (definition_9_1_6_exterior _ _).mpr
  exact ⟨(closedBall a r)ᶜ, compl_subset_compl.mpr ball_subset_closedBall,
    (definition_9_1_4 _).mp (p022_l34 a r).2, outside⟩

theorem p023_l30 {n : ℕ} (a : Point n) (positive : 0 < r) :
    frontier (ball a r) = {x | dist a x = r} ∧
      interior (ball a r)ᶜ = (closedBall a r)ᶜ := by
  rw [(example_7_1_7 a positive).1, interior_compl, closure_ball a positive.ne']
  exact ⟨by ext x; rw [mem_sphere, dist_comm, mem_setOf_eq], rfl⟩

-- PDF 23:32–36. Keep the infinite-intersection formulation and relate
-- it to the punctured-neighborhood description as in Volume I.
open Filter Topology

theorem definition_9_1_7 (E : Set X) (x : X) :
    AccPt x (𝓟 E) ↔ ∀ U, definition_9_1_5 x U → (E ∩ U).Infinite := by
  constructor
  · intro accumulation U neighborhood
    rw [inter_comm]
    exact Set.Infinite.of_accPt (accumulation.nhds_inter
      (neighborhood.1.mem_nhds neighborhood.2))
  intro infinite
  refine accPt_iff_nhds.mpr fun V large => ?_
  obtain ⟨U, inside, opened, contains⟩ := _root_.mem_nhds_iff.mp large
  by_contra isolated
  apply infinite U ⟨opened, contains⟩
  refine (finite_singleton x).subset fun y member => ?_
  by_contra different
  exact isolated ⟨y, ⟨inside member.2, member.1⟩, different⟩

theorem definition_9_1_8 (E : Set X) : closure E = E ∪ {x | AccPt x (𝓟 E)} := by
  ext x
  exact mem_closure_iff_clusterPt.trans clusterPt_principal

-- PDF 23:37–43. Repeat the complement proof of §7.1 Proposition 2.
-- A finite intersection can be removed from an open neighborhood.
theorem proposition_9_1_2 (F : Set X) :
    IsClosed F ↔ ∀ x, AccPt x (𝓟 F) → x ∈ F := by
  constructor
  · intro closed x limit
    by_contra missing
    have infinite := (definition_9_1_7 F x).mp limit Fᶜ
      ⟨(definition_9_1_4 F).mp closed, missing⟩
    rw [inter_compl_self] at infinite
    exact infinite finite_empty
  intro contains
  apply (definition_9_1_4 F).mpr
  apply (definition_9_1_3 _).mpr
  intro x outside
  have isolated : ¬ AccPt x (𝓟 F) := fun limit => outside (contains x limit)
  rw [definition_9_1_7] at isolated
  push Not at isolated
  obtain ⟨U, ⟨opened, member⟩, finite⟩ := isolated
  have clear : IsOpen (U \ (F ∩ U)) := opened.sdiff finite.isClosed
  have here : x ∈ U \ (F ∩ U) := ⟨member, fun both => outside both.1⟩
  obtain ⟨δ, positive, inside⟩ := (definition_9_1_3 _).mp clear x here
  exact ⟨δ, positive, inside.trans fun y hy belongs => hy.2 ⟨belongs, hy.1⟩⟩

theorem p023_l39 (F : Set X) : IsClosed F ↔ F = closure F := by
  rw [proposition_9_1_2, definition_9_1_8, eq_comm, union_eq_left]
  exact ⟨fun contains _ limit => contains _ limit, fun subset _ limit => subset limit⟩

abbrev PositiveBall := @definition_9_1_2
abbrev UniformUnitBall := @example_9_1_11
abbrev SquareMetric := @p022_l19
abbrev MissingCorner := @example_9_1_12_obstruction
abbrev HalfDiagonalTest := @example_9_1_12_corrected
abbrev BallTest := @definition_9_1_3
abbrev BasicOpenSets := @p022_l28
abbrev MetricBallOpen := @p022_l29
abbrev NonStrictExteriorFailure := @p022_l30_obstruction
abbrev StrictExteriorOpen := @p022_l30_corrected
abbrev ComplementTest := @definition_9_1_4
abbrev ClosedMetricBall := @p022_l34
abbrev OpenUnion := @proposition_9_1_1_a
abbrev FiniteOpenIntersection := @proposition_9_1_1_b
abbrev ClosedIntersection := @proposition_9_1_1_a_prime
abbrev FiniteClosedUnion := @proposition_9_1_1_b_prime
abbrev OpenNeighborhood := @definition_9_1_5
abbrev PrintedInterior := @definition_9_1_6_printed
abbrev AmbientInteriorFailure := @p023_l21_obstruction
abbrev InteriorPoint := @definition_9_1_6_interior
abbrev ExteriorPoint := @definition_9_1_6_exterior
abbrev BoundaryPoint := @definition_9_1_6_boundary
abbrev BothSides := @p023_l24
abbrev BallInterior := @example_9_1_13
abbrev IsolatedSpherePoint := @p023_l29_obstruction
abbrev ExteriorOfBall := @p023_l29_corrected
abbrev EuclideanBallBoundary := @p023_l30
abbrev InfiniteNeighborhoodTest := @definition_9_1_7
abbrev AdjoinLimitPoints := @definition_9_1_8
abbrev ClosedLimitTest := @proposition_9_1_2
abbrev ClosedEqualsClosure := @p023_l39

end
end Zorich.MathematicalAnalysis2.Chapter09
