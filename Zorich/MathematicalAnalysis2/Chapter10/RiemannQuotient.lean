import Zorich.MathematicalAnalysis2.Chapter10.RiemannScalars
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

variable {a b p : ℝ} {K : Type} [RCLike K]

-- PDF 65:27–28. First form the subspace of functions vanishing
-- almost everywhere on the closed segment.
def nullFunctions (K : Type) [RCLike K] (a b : ℝ) : Submodule K (RiemannScalar K a b) where
  carrier := {f | ∀ᵐ t ∂volume.restrict (Icc a b), f.val t = 0}
  zero_mem' := by
    change ∀ᵐ _ ∂volume.restrict (Icc a b), (0 : K) = 0
    exact Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    filter_upwards [hf,hg] with t h k
    change f.val t + g.val t = 0
    rw [h,k,zero_add]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_setOf_eq] at hf ⊢
    filter_upwards [hf] with t h
    change c * f.val t = 0
    rw [h,mul_zero]

abbrev RiemannQuotient (K : Type) [RCLike K] (a b : ℝ) :=
  RiemannScalar K a b ⧸ nullFunctions K a b

theorem sameClass_iff_aeEq (f g : RiemannScalar K a b) :
    (Submodule.Quotient.mk f : RiemannQuotient K a b) = Submodule.Quotient.mk g ↔
      f.val =ᵐ[volume.restrict (Icc a b)] g.val := by
  rw [Submodule.Quotient.eq]
  change (∀ᵐ t ∂volume.restrict (Icc a b), f.val t - g.val t = 0) ↔ _
  simp only [sub_eq_zero, EventuallyEq]

-- Remove a measurable null set covering the discontinuities. On
-- the remaining measurable set, ordinary continuity gives measurability.
theorem riemannMeasurable (f : RiemannScalar K a b) :
    AEStronglyMeasurable f.val (volume.restrict (Icc a b)) := by
  have regular := f.property.2.2
  obtain ⟨exception,cover,measurable,null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp regular)
  have same : Ioc a b \ exception =ᵐ[volume] Icc a b :=
    (sdiff_null_ae_eq_self null).trans Ioc_ae_eq_Icc
  rw [← Measure.restrict_congr_set same]
  have continuous : ContinuousOn f.val (Ioc a b \ exception) := by
    intro t ht
    have atPoint : ContinuousWithinAt f.val (Icc a b) t := by
      by_contra failure
      exact ht.2 (cover (fun h => failure (h ht.1)))
    exact atPoint.mono (sdiff_subset.trans Ioc_subset_Icc_self)
  exact continuous.aestronglyMeasurable (measurableSet_Ioc.diff measurable)

theorem riemannMemLp (q : ℝ≥0∞) (f : RiemannScalar K a b) :
    MemLp f.val q (volume.restrict (Icc a b)) := by
  obtain ⟨C,bound⟩ := f.property.2.1
  apply MemLp.of_bound (riemannMeasurable f) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

-- Integrating a nonnegative power gives zero exactly when the
-- representative vanishes almost everywhere.
theorem riemannNormZero (ab : a < b) (hp : 1 ≤ p) (f : RiemannScalar K a b) :
    riemannNorm p f = 0 ↔ f ∈ nullFunctions K a b := by
  have positive := zero_lt_one.trans_le hp
  have finite : Integrable (fun t => ‖f.val t‖ ^ p) (volume.restrict (Icc a b)) := by
    simpa only [ENNReal.toReal_ofReal positive.le] using
      (riemannMemLp (ENNReal.ofReal p) f).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr positive).ne' ENNReal.ofReal_ne_top
  have nonnegative : 0 ≤ (fun t => ‖f.val t‖ ^ p) :=
    fun _ => Real.rpow_nonneg (norm_nonneg _) _
  unfold riemannNorm
  rw [intervalIntegral.integral_of_le ab.le, restrict_Ioc_eq_restrict_Icc,
    Real.rpow_eq_zero (integral_nonneg nonnegative) (by positivity),
    integral_eq_zero_iff_of_nonneg nonnegative finite]
  change (∀ᵐ t ∂volume.restrict (Icc a b), ‖f.val t‖ ^ p = 0) ↔
    ∀ᵐ t ∂volume.restrict (Icc a b), f.val t = 0
  simp only [Real.rpow_eq_zero (norm_nonneg _) positive.ne', norm_eq_zero]

-- Any linear identification which preserves the given formula
-- as a norm must identify precisely the same pairs.
theorem requiredIdentification {V : Type*} [AddCommGroup V] [Module K V]
    (ab : a < b) (hp : 1 ≤ p) (projection : RiemannScalar K a b →ₗ[K] V)
    {N : V → ℝ} (laws : definition_10_1_1 K N)
    (preserves : ∀ f, N (projection f) = riemannNorm p f) (f g : RiemannScalar K a b) :
    projection f = projection g ↔ f.val =ᵐ[volume.restrict (Icc a b)] g.val := by
  rw [← sub_eq_zero, ← map_sub, ← laws.zero, preserves, riemannNormZero ab hp,
    ← Submodule.Quotient.eq, sameClass_iff_aeEq]

-- The integral is unchanged by replacing a function by any member
-- of the same class. This defines a function on the vector quotient.
def classNorm (ab : a < b) (p : ℝ) : RiemannQuotient K a b → ℝ :=
  Quotient.lift (riemannNorm p) (by
    intro f g h
    have same := (sameClass_iff_aeEq f g).mp (Quotient.sound h)
    unfold riemannNorm
    apply congrArg (fun r : ℝ => r^(1/p))
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ab.le]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self same] with t ht
    simp only [ht])

private theorem riemannTriangle (ab : a < b) (hp : 1 ≤ p) (f g : RiemannScalar K a b) :
    riemannNorm p (f+g) ≤ riemannNorm p f + riemannNorm p g := by
  have positive := zero_lt_one.trans_le hp
  have same (h : RiemannScalar K a b) :
      riemannNorm p h = lpNorm h.val (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
    unfold riemannNorm
    rw [intervalIntegral.integral_of_le ab.le, restrict_Ioc_eq_restrict_Icc,
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr positive).ne'
        ENNReal.ofReal_ne_top (riemannMeasurable h), ENNReal.toReal_ofReal positive.le, one_div]
  rw [same, same, same]
  exact lpNorm_add_le (riemannMemLp _ f) (ENNReal.one_le_ofReal.mpr hp)

private theorem classNormAxioms (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    definition_10_1_1 K (classNorm (K := K) ab p) := by
  have positive := zero_lt_one.trans_le hp
  refine ⟨fun X => ?_, fun c X => ?_, fun X Y => ?_⟩
  · refine Submodule.Quotient.induction_on _ X fun f => ?_
    rw [Submodule.Quotient.mk_eq_zero]
    exact riemannNormZero ab hp f
  · refine Submodule.Quotient.induction_on _ X fun f => ?_
    change riemannNorm p (c • f) = ‖c‖ * riemannNorm p f
    have point (t) : ‖(c • f : RiemannScalar K a b).val t‖ ^ p = ‖c‖^p * ‖f.val t‖ ^ p := by
      change ‖c * f.val t‖ ^ p = _
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    unfold riemannNorm
    simp_rw [point]
    rw [intervalIntegral.integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (intervalIntegral.integral_nonneg ab.le fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div, Real.rpow_rpow_inv (norm_nonneg c) positive.ne']
  exact Submodule.Quotient.induction_on _ X fun f =>
    Submodule.Quotient.induction_on _ Y fun g => riemannTriangle ab hp f g

-- Membership in the same class is exactly equality almost everywhere.
-- On this quotient (10.12) satisfies all three norm axioms.
theorem exercise_10_1_4_c (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    (∀ f g : RiemannScalar K a b,
      (Submodule.Quotient.mk f : RiemannQuotient K a b) = Submodule.Quotient.mk g ↔
        f.val =ᵐ[volume.restrict (Icc a b)] g.val) ∧
    definition_10_1_1 K (classNorm (K := K) ab p) :=
  ⟨sameClass_iff_aeEq, classNormAxioms K ab hp⟩

abbrev QuotientRiemannNorm := @exercise_10_1_4_c

end
end Zorich.MathematicalAnalysis2.Chapter10
