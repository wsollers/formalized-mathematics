import OSearcoid.MetricSpaces.Chapter12.LocalCompactness
import OSearcoid.MetricSpaces.Chapter09.Evaluation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Metric Bornology Chapter07 Chapter09
open scoped Topology BoundedContinuousFunction
universe u v
variable {D : Type u} {Y : Type v} [MetricSpace Y]

theorem finiteEvaluationCode {A : Type (max u v)} [MetricSpace A] {S : Set A}
    (evaluate : D → (S →ᵇ Y))
    (controls : ∀ f g : S, ∀ r : ℝ, 0 ≤ r →
      (∀ x, dist (evaluate x f) (evaluate x g) ≤ r) → dist f.val g.val ≤ r)
    (total : TotallyBounded (range evaluate))
    (pointwise : ∀ x, TotallyBounded (range (evaluate x))) : TotallyBounded S := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε positive
  let δ := ε / 6
  have size : 0 < δ := by unfold δ; positivity
  obtain ⟨tests, sub, finite, cover⟩ := Metric.finite_approx_of_totallyBounded total δ size
  letI := finite.fintype
  have each (test : tests) : TotallyBounded (range test.val) := by
    obtain ⟨x, equal⟩ := sub test.property
    rw [← equal]; exact pointwise x
  choose grid finiteGrid covers using fun test => Metric.totallyBounded_iff.mp (each test) δ size
  letI (test : tests) := (finiteGrid test).fintype
  have represented (f : S) (test : tests) :
      ∃ y : grid test, dist (test.val f) y.val < δ := by
    obtain ⟨y, member, near⟩ := mem_iUnion₂.mp (covers test (mem_range_self f))
    exact ⟨⟨y, member⟩, near⟩
  choose code approximates using represented
  refine ⟨(∀ test : tests, grid test), inferInstance, code, ?_⟩
  intro f g same
  refine lt_of_le_of_lt (controls f g (4*δ) (by positivity) ?_) (by unfold δ; linarith)
  intro x
  obtain ⟨test, chosen, close⟩ := mem_iUnion₂.mp (cover (mem_range_self x))
  let index : tests := ⟨test, chosen⟩
  have nearSharedCode := approximates f index
  rw [same] at nearSharedCode
  have testGap := (dist_triangle_right (test f) (test g) (code g index).val).trans_lt
    (add_lt_add nearSharedCode (approximates g index))
  have evaluationError (member : S) : dist (evaluate x member) (test member) < δ :=
    (BoundedContinuousFunction.dist_coe_le_dist (f := evaluate x) (g := test) member).trans_lt
      (mem_ball.mp close)
  linarith [dist_triangle (evaluate x f) (test f) (evaluate x g),
    dist_triangle_right (test f) (evaluate x g) (test g), evaluationError f, evaluationError g]

-- The proof uses finite covers, not one subsequence, because of Errata OSearcoid-036.
theorem theorem_12_8_1 [Nonempty D] {S : Set (BMap D Y)}
    (evaluate : D → (S →ᵇ Y)) (values : ∀ x f, evaluate x f = p172_l15 S x f)
    (total : TotallyBounded (range evaluate)) :
    TotallyBounded S ↔ ∀ x, TotallyBounded (range (evaluate x)) := by
  constructor
  · intro bounded x
    have internal : TotallyBounded (univ : Set S) :=
      (totallyBounded_image_iff isometry_subtype_coe.isUniformInducing).mp (by simpa using bounded)
    have uniform : UniformContinuous (evaluate x) := by
      rw [show (evaluate x : S → Y) = p172_l15 S x from funext (values x)]
      exact (asLipschitz (example_9_4_6 S x)).uniformContinuous
    simpa using internal.image uniform
  intro pointwise
  refine finiteEvaluationCode evaluate ?_ total pointwise
  intro f g r _ estimate
  apply ciSup_le
  intro x
  simpa only [values, p172_l15] using estimate x
abbrev TotalBoundednessByTotallyBoundedEvaluationsAndFibers := @theorem_12_8_1

theorem p232_l45_counterexample :
    (∀ ε > (0 : ℝ), ∃ selection : ℕ → ℕ, StrictMono selection ∧
      ∀ m n, dist ((-1 : ℝ) ^ selection m) ((-1 : ℝ) ^ selection n) < ε) ∧
      (∀ m n : ℕ, dist ((-1 : ℝ) ^ m) ((-1 : ℝ) ^ n) < 3) ∧
      ¬ CauchySeq (fun n : ℕ => (-1 : ℝ) ^ n) := by
  refine ⟨fun ε positive => ⟨fun n => 2*n, by intro a b less; dsimp; omega,
    fun _ _ => by simpa [pow_mul] using positive⟩, ?_, ?_⟩
  · intro m n
    exact (dist_triangle_right _ _ (0 : ℝ)).trans_lt (by norm_num [Real.dist_eq, abs_pow])
  intro cauchy
  obtain ⟨k, close⟩ := Metric.cauchySeq_iff.mp cauchy 1 zero_lt_one
  have apart := close (2*k) (by omega) (2*k+1) (by omega)
  norm_num [pow_succ, pow_mul, Real.dist_eq] at apart
abbrev ExistenceOfGoodSelectionsDoesNotControlAnArbitrarySelection := p232_l45_counterexample

variable [MetricSpace D] [CompactSpace D] {S : Set C(D, Y)}

theorem corollary_12_8_2_i (bounded : IsBounded S) (x : D) :
    IsBounded (range (fun f : S => f.val x)) := by
  obtain ⟨C, familyBound⟩ := Metric.isBounded_iff.mp bounded
  exact Metric.isBounded_range_iff.mpr ⟨C, fun f g =>
    (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) x).trans
      (familyBound f.property g.property)⟩
abbrev PointEvaluationOnABoundedContinuousFamilyHasBoundedRange := @corollary_12_8_2_i

def evaluation (bounded : IsBounded S) (x : D) : S →ᵇ Y :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun f : S => f.val x, (continuous_subtype_val : Continuous (fun f : S => f.val)).eval_const x⟩
    (diam S)
    (fun f g => (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) x).trans
      (dist_le_diam_of_mem bounded f.property g.property))

omit [CompactSpace D] in
theorem p233_l55 {ι : Type*} (maps : ι → D → Y) (z : D) :
    EquicontinuousAt maps z ↔ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ ball z δ,
      ∀ i, maps i x ∈ ball (maps i z) ε := by
  simp only [Metric.equicontinuousAt_iff, mem_ball, dist_comm (maps _ z)]
abbrev EquicontinuityAtAPointByCommonBallRadii := @p233_l55

theorem p233_l57 (bounded : IsBounded S) :
    Continuous (evaluation bounded) ↔ Equicontinuous (fun f : S => ⇑f.val) := by
  rw [continuous_iff_continuousAt]
  apply forall_congr'
  intro z
  rw [p233_l55, Metric.continuousAt_iff]
  constructor
  · intro continuous ε positive
    obtain ⟨δ, size, near⟩ := continuous ε positive
    exact ⟨δ, size, fun x close f =>
      (BoundedContinuousFunction.dist_coe_le_dist f).trans_lt (near close)⟩
  intro equicontinuous ε positive
  obtain ⟨δ, size, near⟩ := equicontinuous (ε/2) (half_pos positive)
  exact ⟨δ, size, fun {x} close =>
    ((BoundedContinuousFunction.dist_le (half_pos positive).le).mpr
      fun f => (mem_ball.mp (near x close f)).le).trans_lt (half_lt_self positive)⟩
abbrev SupremumContinuityOfEvaluationEqualsEquicontinuity := @p233_l57

theorem p233_l04 (compact : IsCompact S) :
    Equicontinuous (fun f : S => ⇑f.val) := by
  letI := isCompact_iff_compactSpace.mp compact
  have continuous : Continuous (fun pair : D × S => pair.2.val pair.1) := by fun_prop
  have uniform := CompactSpace.uniformContinuous_of_continuous continuous
  intro z
  rw [p233_l55]
  intro ε positive
  obtain ⟨δ, size, close⟩ := Metric.uniformContinuous_iff.mp uniform ε positive
  refine ⟨δ, size, fun x near f => mem_ball.mpr (close (a := (x,f)) (b := (z,f)) ?_)⟩
  simpa [Prod.dist_eq, size] using mem_ball.mp near
abbrev CompactContinuousFamiliesAreEquicontinuous := @p233_l04

theorem p233_l24 (nearest : definition_7_11_2 Y) (bounded : IsBounded S)
    (continuous : Continuous (evaluation bounded)) : TotallyBounded S := by
  refine finiteEvaluationCode (evaluation bounded) ?_ (isCompact_range continuous).totallyBounded ?_
  · intro f g r nonnegative pointwiseBound
    exact (ContinuousMap.dist_le (f := f.val) (g := g.val) nonnegative).mpr pointwiseBound
  exact fun x => (theorem_7_11_1_v.mp nearest).2 _ (corollary_12_8_2_i bounded x)
abbrev ProperTargetAndContinuousEvaluationGiveTotalBoundedness := @p233_l24

theorem corollary_12_8_2_ii (nearest : definition_7_11_2 Y) (closed : IsClosed S)
    (bounded : IsBounded S) : IsCompact S ↔ Continuous (evaluation bounded) := by
  letI := (theorem_7_11_1_v.mp nearest).1
  exact ⟨fun compact => (p233_l57 bounded).mpr (p233_l04 compact),
    fun continuous => (p233_l24 nearest bounded continuous).isCompact_of_isClosed closed⟩
abbrev ArzelaAscoliByContinuityOfTheEvaluationMap := @corollary_12_8_2_ii

end OSearcoid.MetricSpaces.Chapter12
