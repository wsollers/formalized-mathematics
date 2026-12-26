import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.MetricAxioms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- Real n-tuples, with the Euclidean metric used in Example A.1.4. -/
abbrev p232_l27 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RealCoordinates := p232_l27 -- 232:27-30

/-- The double sum in Lebl's proof on p. 233. Each square is
nonnegative and expanding gives twice the required difference. -/
theorem p233_l03 {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ ∑ j, ∑ k, (x j*y k - x k*y j)^2 ∧
    (∑ j, ∑ k, (x j*y k - x k*y j)^2) =
      2 * ((∑ j, x j^2) * (∑ k, y k^2) - (∑ j, x j*y j)^2) := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ j, ∑ k, (x j^2*y k^2 + y j^2*x k^2 - 2*((x j*y j)*(x k*y k))) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
abbrev DoubleSumOfSquaredMinors := @p233_l03 -- 233:3-80

/-- Lemma A.1.3. Divide the double sum identity by the positive
factor two. No division by the length of either vector is needed. -/
theorem lemma_A_1_3 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ j, x j * y j) ^ 2 ≤ (∑ j, x j ^ 2) * (∑ k, y k ^ 2) := by
  obtain ⟨nonnegative, expansion⟩ := p233_l03 x y
  rw [expansion] at nonnegative
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nonnegative zero_lt_two)
abbrev FiniteCauchySchwarz := @lemma_A_1_3 -- 232:31-233:81

private lemma euclideanDistance {n : ℕ} (x y : RealCoordinates n) :
    dist x y = Real.sqrt (∑ i, (x i - y i)^2) := by
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

private lemma distanceNonnegative {n : ℕ} (x y : RealCoordinates n) : 0 ≤ dist x y := by
  rw [euclideanDistance]
  exact Real.sqrt_nonneg _

private lemma distanceSquared {n : ℕ} (x y : RealCoordinates n) :
    dist x y ^ 2 = ∑ i, (x i - y i)^2 := by
  rw [euclideanDistance, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Split each coordinate displacement at y. Lemma A.1.3 bounds
the cross term by the product of the two shorter distances. -/
theorem p233_l92 {n : ℕ} (x y z : RealCoordinates n) :
    dist x z ^ 2 = dist x y ^ 2 + dist y z ^ 2 +
      2 * ∑ i, (x i - y i) * (y i - z i) ∧
    dist x z ^ 2 ≤ (dist x y + dist y z)^2 := by
  have expansion : dist x z ^ 2 = dist x y ^ 2 + dist y z ^ 2 +
      2 * ∑ i, (x i - y i) * (y i - z i) := by
    rw [distanceSquared, distanceSquared, distanceSquared, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨expansion, ?_⟩
  have cross : (∑ i, (x i - y i) * (y i - z i)) ≤ dist x y * dist y z := by
    apply le_of_sq_le_sq _ (mul_nonneg (distanceNonnegative x y) (distanceNonnegative y z))
    rw [mul_pow, distanceSquared, distanceSquared]
    exact lemma_A_1_3 (fun i => x i - y i) (fun i => y i - z i)
  calc
    _ = _ := expansion
    _ ≤ dist x y ^ 2 + dist y z ^ 2 + 2 * (dist x y * dist y z) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left cross zero_le_two)
    _ = _ := by ring
abbrev SquaredEuclideanTriangle := @p233_l92 -- 233:90-150

/-- Example A.1.4, p. 233. Check the metric conditions using the
coordinate formula and take square roots in the squared inequality. -/
theorem example_A_1_4 (n : ℕ) :
    MetricConditions (dist (α := RealCoordinates n)) ∧
    ∀ x y : RealCoordinates n, dist x y = Real.sqrt (∑ i, (x i - y i)^2) := by
  refine ⟨⟨distanceNonnegative, ?_, ?_, ?_⟩, euclideanDistance⟩
  · intro x y
    constructor
    · intro zero
      have squares : (∑ i, (x i - y i)^2) = 0 := by rw [← distanceSquared, zero, zero_pow (by decide)]
      have each := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp squares
      ext i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (each i (Finset.mem_univ _)))
    · rintro rfl
      rw [euclideanDistance]
      simp
  · intro x y
    rw [euclideanDistance, euclideanDistance y x]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro x y z
    have bound := Real.sqrt_le_sqrt (p233_l92 x y z).2
    rwa [Real.sqrt_sq (distanceNonnegative x z),
      Real.sqrt_sq (add_nonneg (distanceNonnegative x y) (distanceNonnegative y z))] at bound
abbrev EuclideanDistanceFormula := @example_A_1_4 -- 233:82-150

/-- At n = 1 the sum contains one square, recovering the
absolute difference in Example A.1.2. -/
theorem p233_l89 (x y : RealCoordinates 1) : dist x y = |x 0 - y 0| := by
  rw [(example_A_1_4 1).2 x y, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
abbrev EuclideanLine := @p233_l89 -- 233:89-90

/-- Example A.1.5. Identify z with its real and imaginary coordinates
and transport the four laws proved for the Euclidean plane. -/
theorem example_A_1_5 :
    MetricConditions (dist (α := ℂ)) ∧
    ∀ z w : ℂ, dist z w = Real.sqrt ((z.re - w.re)^2 + (z.im - w.im)^2) := by
  let coordinates (z : ℂ) : RealCoordinates 2 := WithLp.toLp 2 ![z.re, z.im]
  have injective : Function.Injective coordinates := by
    intro z w same
    exact Complex.ext (congrArg (fun v : RealCoordinates 2 => v 0) same)
      (congrArg (fun v : RealCoordinates 2 => v 1) same)
  obtain ⟨⟨nonnegative, separate, symmetric, triangle⟩, euclidean⟩ := example_A_1_4 2
  have formula (z w : ℂ) :
      dist z w = Real.sqrt ((z.re - w.re)^2 + (z.im - w.im)^2) := by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      sq, sq]
  have preserve (z w : ℂ) : dist z w = dist (coordinates z) (coordinates w) := by
    rw [formula, euclidean, Fin.sum_univ_two]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, formula⟩
  · intro z w
    rw [preserve]
    exact nonnegative _ _
  · intro z w
    rw [preserve, separate, injective.eq_iff]
  · intro z w
    rw [preserve, preserve w z, symmetric]
  · intro z w v
    rw [preserve, preserve z w, preserve w v]
    exact triangle _ _ _
abbrev PlaneMetricInCoordinates := @example_A_1_5 -- 233:151-152

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
