import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.IntegralTest
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real
variable {p q : ℝ}

theorem exercise_6_10 (hp : 0 < p) (hq : 0 < q) (e : 1/p+1/q = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ x^p/p+y^q/q ∧ (x*y = x^p/p+y^q/q ↔ x^p = y^q) := by
  have H : p.HolderConjugate q := ⟨by simpa [one_div] using e,hp,hq⟩
  exact ⟨young_inequality_of_nonneg hx hy H,young_inequality_eq_iff_of_nonneg hx hy H⟩
noncomputable abbrev YoungInequalityAndEquality := @exercise_6_10

theorem helper_rpow (H : RSIntegrable f α a b) (hp : 0 < p) :
    RSIntegrable (fun t => f t ^ p) α a b :=
  helper_continuous_transform H (continuous_id.rpow_const (fun _ => Or.inr hp.le))
noncomputable abbrev IntegrableRealPower := @helper_rpow

theorem exercise_6_10_young (H : RSIntegrable f α a b) (K : RSIntegrable g α a b)
    (F : ∀ t ∈ Icc a b, 0 ≤ f t) (G : ∀ t ∈ Icc a b, 0 ≤ g t) (h : p.HolderConjugate q) :
    RSIntegral (fun t => f t*g t) α a b ≤
      p⁻¹*RSIntegral (fun t => f t^p) α a b + q⁻¹*RSIntegral (fun t => g t^q) α a b := by
  have U := theorem_6_12_scale (helper_rpow H h.pos) p⁻¹
  have V := theorem_6_12_scale (helper_rpow K h.symm.pos) q⁻¹
  have A := theorem_6_12 U.1 V.1
  rw [← U.2,← V.2,← A.2]
  apply theorem_6_12_b (theorem_6_13 H K) A.1
  intro t ht
  simpa only [div_eq_inv_mul] using young_inequality_of_nonneg (F t ht) (G t ht) h
noncomputable abbrev IntegratedYoungInequality := @exercise_6_10_young

theorem exercise_6_10_b (H : RSIntegrable f α a b) (K : RSIntegrable g α a b)
    (F : ∀ t ∈ Icc a b, 0 ≤ f t) (G : ∀ t ∈ Icc a b, 0 ≤ g t) (h : p.HolderConjugate q)
    (U : RSIntegral (fun t => f t^p) α a b = 1)
    (V : RSIntegral (fun t => g t^q) α a b = 1) :
    RSIntegral (fun t => f t*g t) α a b ≤ 1 := by
  simpa only [U,V,mul_one,h.inv_add_inv_eq_one] using exercise_6_10_young H K F G h
noncomputable abbrev NormalizedHolderBound := @exercise_6_10_b

theorem helper_normalize (H : RSIntegrable f α a b)
    (F : ∀ t ∈ Icc a b, 0 ≤ f t) (hp : 0 < p) (he : 0 < ε) :
    let u := (RSIntegral (fun t => f t^p) α a b + ε)^p⁻¹
    0 < u ∧ RSIntegrable (fun t => f t/u) α a b ∧
      RSIntegral (fun t => (f t/u)^p) α a b ≤ 1 := by
  let A := RSIntegral (fun t => f t^p) α a b
  have J := helper_rpow H hp
  have P : 0 ≤ A := helper_integral_nonneg J fun t ht => Real.rpow_nonneg (F t ht) _
  intro u
  have U : 0 < u := Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos P he) _
  refine ⟨U,by simpa only [div_eq_inv_mul] using (theorem_6_12_scale H u⁻¹).1,?_⟩
  have K : u ^ p = A+ε := Real.rpow_inv_rpow (by positivity) hp.ne'
  have V : RSIntegrable (fun t => f t/u) α a b := by
    simpa only [div_eq_inv_mul] using (theorem_6_12_scale H u⁻¹).1
  have S := theorem_6_12_scale J (A+ε)⁻¹
  refine le_trans (theorem_6_12_b (helper_rpow V hp) S.1 (fun t ht => ?_)) ?_
  · rw [Real.div_rpow (F t ht) U.le,K,div_eq_inv_mul]
  rw [S.2]
  change (A+ε)⁻¹*A ≤ 1
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith
noncomputable abbrev NormalizeWithPositiveRegularization := @helper_normalize

theorem exercise_6_10_real (H : RSIntegrable f α a b) (K : RSIntegrable g α a b)
    (F : ∀ t ∈ Icc a b, 0 ≤ f t) (G : ∀ t ∈ Icc a b, 0 ≤ g t) (h : p.HolderConjugate q) :
    RSIntegral (fun t => f t*g t) α a b ≤
      RSIntegral (fun t => f t^p) α a b ^ p⁻¹ * RSIntegral (fun t => g t^q) α a b ^ q⁻¹ := by
  let A := RSIntegral (fun t => f t^p) α a b
  let B := RSIntegral (fun t => g t^q) α a b
  have Z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have L := ((Z.const_add A).rpow_const (p := p⁻¹) (Or.inr h.inv_nonneg)).mul
    ((Z.const_add B).rpow_const (p := q⁻¹) (Or.inr h.symm.inv_nonneg))
  rw [add_zero,add_zero] at L
  apply ge_of_tendsto L
  filter_upwards [self_mem_nhdsWithin] with t ht
  let u := (A+t)^p⁻¹
  let v := (B+t)^q⁻¹
  obtain ⟨P,U,D⟩ := helper_normalize H F h.pos (show 0 < t from ht)
  obtain ⟨Q,V,E⟩ := helper_normalize K G h.symm.pos (show 0 < t from ht)
  change 0 < u at P
  change 0 < v at Q
  have J := exercise_6_10_young U V (fun x hx => div_nonneg (F x hx) P.le)
    (fun x hx => div_nonneg (G x hx) Q.le) h
  have T := J.trans (add_le_add (mul_le_mul_of_nonneg_left D h.inv_nonneg)
    (mul_le_mul_of_nonneg_left E h.symm.inv_nonneg))
  rw [mul_one,mul_one,h.inv_add_inv_eq_one] at T
  change RSIntegral (fun x => f x/u*(g x/v)) α a b ≤ 1 at T
  rw [show (fun x => f x/u*(g x/v)) = fun x => (u*v)⁻¹*(f x*g x) by
    funext x; rw [div_mul_div_comm,div_eq_inv_mul],
    (theorem_6_12_scale (theorem_6_13 H K) _).2,inv_mul_eq_div,div_le_iff₀ (by positivity),one_mul] at T
  exact T
noncomputable abbrev HolderIncludingZeroNormCases := @exercise_6_10_real

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
