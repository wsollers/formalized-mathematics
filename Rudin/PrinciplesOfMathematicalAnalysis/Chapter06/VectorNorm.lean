import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.VectorIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {n : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin n)}

theorem helper_finite_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hab : a ≤ b) (A : MonotoneOn α (Icc a b)) (H : ∀ i, RSIntegrable (F i) α a b) :
    RSIntegrable (fun t => ∑ i ∈ s, F i t) α a b ∧
    RSIntegral (fun t => ∑ i ∈ s, F i t) α a b = ∑ i ∈ s, RSIntegral (F i) α a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using helper_constant hab A 0
  | @insert i s hi ih =>
    have T := theorem_6_12 (H i) ih.1
    rw [ih.2] at T
    simpa only [Finset.sum_insert hi] using T
noncomputable abbrev IntegralOfFiniteSum := @helper_finite_sum

theorem theorem_6_25_norm (hab : a ≤ b) (A : MonotoneOn α (Icc a b))
    (H : VectorIntegrable u α a b) : RSIntegrable (fun t => ‖u t‖) α a b := by
  have K := helper_finite_sum Finset.univ (fun i t => (u t i)^2) hab A
    (fun i => helper_continuous_transform (H i) (show Continuous (fun t : ℝ => t^2) by fun_prop))
  have T := helper_continuous_transform K.1 Real.continuous_sqrt
  simpa [Function.comp_def,EuclideanSpace.norm_eq,Real.norm_eq_abs] using T
noncomputable abbrev NormIntegrability := @theorem_6_25_norm

theorem theorem_6_25_projection (hab : a ≤ b) (A : MonotoneOn α (Icc a b))
    (H : VectorIntegrable u α a b) (p : EuclideanSpace ℝ (Fin n)) :
    RSIntegrable (fun t => inner ℝ (u t) p) α a b ∧
    RSIntegral (fun t => inner ℝ (u t) p) α a b = inner ℝ (VectorIntegral u α a b) p := by
  have T := helper_finite_sum Finset.univ (fun i t => p i * u t i) hab A
    (fun i => (theorem_6_12_scale (H i) (p i)).1)
  simp_rw [fun i => (theorem_6_12_scale (H i) (p i)).2] at T
  simpa [PiLp.inner_apply,Real.inner_apply,VectorIntegral,definition_6_23_value] using T
noncomputable abbrev ProjectionCommutesWithIntegration := @theorem_6_25_projection

theorem theorem_6_25 (hab : a ≤ b) (A : MonotoneOn α (Icc a b))
    (H : VectorIntegrable u α a b) :
    ‖VectorIntegral u α a b‖ ≤ RSIntegral (fun t => ‖u t‖) α a b := by
  let p := VectorIntegral u α a b
  have N := theorem_6_25_norm hab A H
  have J := theorem_6_25_projection hab A H p
  have L := theorem_6_12_scale N ‖p‖
  have K := theorem_6_12_b J.1 L.1 (fun t _ => by
    rw [mul_comm]; exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _))
  rw [J.2,L.2] at K
  change inner ℝ p p ≤ _ at K
  rw [real_inner_self_eq_norm_sq,pow_two] at K
  rcases (norm_nonneg p).eq_or_lt with e|e
  · have W := helper_constant hab A 0
    have B := theorem_6_12_b W.1 N (fun _ _ => norm_nonneg _)
    rw [W.2,zero_mul] at B
    exact e.symm.trans_le B
  exact le_of_mul_le_mul_left K e
noncomputable abbrev EuclideanNormIntegralBound := @theorem_6_25

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
