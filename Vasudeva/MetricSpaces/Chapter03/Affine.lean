import Vasudeva.MetricSpaces.Chapter03.Contractions

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Function
open scoped ENNReal
variable {n : ℕ}

def affineStep (A : Fin n → Fin n → ℂ) (b x : Fin n → ℂ) (i : Fin n) :=
  (∑ j, A i j * x j) + b i

lemma rowEstimate (A : Fin n → Fin n → ℂ) (b x y : Fin n → ℂ) (i : Fin n) :
    dist (affineStep A b x i) (affineStep A b y i) ≤ ∑ j, ‖A i j‖ * dist (x j) (y j) := by
  simp only [affineStep, dist_eq_norm, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    ← mul_sub, ← norm_mul]
  exact norm_sum_le _ _

lemma uniqueFixed {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X] {T : X → X}
    (shrinks : Contraction T) : ∃! x, T x = x := by
  obtain ⟨x, fixed, unique, _⟩ := theorem_3_7_4 shrinks
  exact ⟨x, fixed, unique⟩

-- 142:28-143:34 Small absolute row sums yield a unique solution in the maximum metric.
theorem p142_l37 (A : Fin n → Fin n → ℂ) (b : Fin n → ℂ) {c : ℝ}
    (small : c < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ c) :
    Contraction (affineStep A b) ∧ ∃! x, affineStep A b x = x := by
  suffices shrinks : Contraction (affineStep A b) from ⟨shrinks, uniqueFixed shrinks⟩
  apply contractionOfBound (max_lt (by norm_num : (0:ℝ) < 1) small)
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (le_max_left _ _) dist_nonneg)).mpr
  intro i
  refine (rowEstimate A b x y i).trans ?_
  calc
    _ ≤ ∑ j, ‖A i j‖ * dist x y := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((rows i).trans (le_max_right _ _)) dist_nonneg
abbrev SmallRowSums := @p142_l37

abbrev ComplexTuple (p : ℝ≥0∞) (n : ℕ) := PiLp p (fun _ : Fin n => ℂ)
def affinePower (p : ℝ≥0∞) (A : Fin n → Fin n → ℂ) (b : Fin n → ℂ)
    (x : ComplexTuple p n) : ComplexTuple p n := WithLp.toLp p (affineStep A b x)

-- 143:35-110 Small absolute column sums give contraction in the sum metric.
theorem p143_l35 (A : Fin n → Fin n → ℂ) (b : Fin n → ℂ) {c : ℝ}
    (small : c < 1) (columns : ∀ j, ∑ i, ‖A i j‖ ≤ c) :
    Contraction (affinePower 1 A b) ∧ ∃! x, affinePower 1 A b x = x := by
  suffices shrinks : Contraction (affinePower 1 A b) from ⟨shrinks, uniqueFixed shrinks⟩
  apply contractionOfBound small
  intro x y
  rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
  refine (Finset.sum_le_sum (fun i _ => rowEstimate A b x y i)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (columns j) dist_nonneg
abbrev SmallColumnSums := @p143_l35

-- 144:1-79 A squared Frobenius bound controls the Euclidean operator.
theorem p144_l01 (A : Fin n → Fin n → ℂ) (b : Fin n → ℂ) {c : ℝ}
    (small : c^2 < 1) (squares : ∑ i, ∑ j, ‖A i j‖^2 ≤ c^2) :
    Contraction (affinePower 2 A b) ∧ ∃! x, affinePower 2 A b x = x := by
  suffices shrinks : Contraction (affinePower 2 A b) from ⟨shrinks, uniqueFixed shrinks⟩
  apply contractionOfBound (show |c| < 1 by nlinarith [sq_abs c])
  intro x y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right squares (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact (pow_le_pow_left₀ dist_nonneg (rowEstimate A b x y i) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
abbrev SmallFrobeniusNorm := @p144_l01

end Vasudeva.MetricSpaces.Chapter03
