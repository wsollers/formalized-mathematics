import Zorich.MathematicalAnalysis2.Chapter10.NormAxioms
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology MeasureTheory

variable {a b p : ℝ} {K : Type} [RCLike K]

-- Represent functions on the segment by zero extensions. The Riemann
-- criterion requires boundedness and continuity almost everywhere.
def riemannSpace (K : Type) [RCLike K] (a b : ℝ) : Submodule K (ℝ → K) where
  carrier := {f | (∀ t ∉ Icc a b, f t = 0) ∧ (∃ C, ∀ t ∈ Icc a b, ‖f t‖ ≤ C) ∧
    ∀ᵐ t ∂volume, t ∈ Ioc a b → ContinuousWithinAt f (Icc a b) t}
  zero_mem' := ⟨fun _ _ => rfl, ⟨0,by simp⟩, Eventually.of_forall fun _ _ =>
    continuousWithinAt_const⟩
  add_mem' := by
    rintro f g ⟨fzero,⟨C,fc⟩,regF⟩ ⟨gzero,⟨D,gd⟩,regG⟩
    refine ⟨fun t h => by simp [fzero t h, gzero t h],
      ⟨C+D, fun t h => (norm_add_le _ _).trans (add_le_add (fc t h) (gd t h))⟩, ?_⟩
    filter_upwards [regF, regG] with t hf hg ht
    exact (hf ht).add (hg ht)
  smul_mem' := by
    rintro c f ⟨fzero,⟨C,fc⟩,reg⟩
    refine ⟨fun t h => by simp [fzero t h], ⟨‖c‖*C, fun t h => ?_⟩, ?_⟩
    · rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (fc t h) (norm_nonneg c)
    filter_upwards [reg] with t hf ht
    exact continuousWithinAt_const.smul (hf ht)

abbrev RiemannScalar (K : Type) [RCLike K] (a b : ℝ) := ↥(riemannSpace K a b)

-- PDF 65:25–26. Apply the expression (10.12) to a Riemann-integrable
-- function, without first identifying representatives.
def riemannNorm (p : ℝ) (f : RiemannScalar K a b) : ℝ :=
  (∫ t in a..b, ‖f.val t‖^p)^(1/p)

def endpointSpike (K : Type) [RCLike K] (ab : a < b) : RiemannScalar K a b := by
  let spike := fun t : ℝ => if t = a then (1 : K) else 0
  refine ⟨spike, fun t outside => if_neg (fun h : t = a => outside (h.symm ▸ left_mem_Icc.mpr ab.le)),
    ⟨1,fun t _ => by unfold spike; split <;> simp⟩,?_⟩
  refine Eventually.of_forall fun t inside => ?_
  have localZero : spike =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds inside.1] with x hx
    exact if_neg hx.ne'
  exact (continuousAt_const.congr localZero.symm).continuousWithinAt

theorem spike_nonzero (K : Type) [RCLike K] (ab : a < b) : endpointSpike K ab ≠ 0 := by
  intro zero
  have value := congrFun (congrArg Subtype.val zero) a
  simp [endpointSpike] at value

-- A direct check with tagged sums also works. At most the first
-- subinterval can have tag a, so its width bounds the whole sum.
theorem endpointSpikeSum (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p)
    {n : ℕ} (nonempty : 0 < n) (x t : ℕ → ℝ) (first : x 0 = a)
    (later : ∀ i < n, 0 < i → x 0 < x i)
    (tags : ∀ i < n, t i ∈ Icc (x i) (x (i+1))) :
    |∑ i ∈ Finset.range n, ‖(endpointSpike K ab).val (t i)‖^p * (x (i+1) - x i)| ≤
      x 1 - x 0 := by
  have positive := zero_lt_one.trans_le hp
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr nonempty)]
  · have width : 0 ≤ x 1 - x 0 := sub_nonneg.mpr
      ((tags 0 nonempty).1.trans (tags 0 nonempty).2)
    by_cases left : t 0 = a
    · simp [endpointSpike,left,abs_of_nonneg width]
    simp [endpointSpike,left,Real.zero_rpow positive.ne',width]
  intro i hi ne
  have late := Finset.mem_range.mp hi
  have away : t i ≠ a := by
    rw [← first]
    exact ((later i late (Nat.pos_of_ne_zero ne)).trans_le (tags i late).1).ne'
  simp [endpointSpike,away,Real.zero_rpow positive.ne']

theorem spikeNormZero (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    riemannNorm p (endpointSpike K ab) = 0 := by
  have positive := zero_lt_one.trans_le hp
  have zero : (∫ t in a..b, ‖(endpointSpike K ab).val t‖^p) = ∫ _ in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_of_ae (μ := volume) (Measure.ae_ne volume a)] with t ht
    simp [endpointSpike, ht, Real.zero_rpow positive.ne']
  unfold riemannNorm
  rw [zero, intervalIntegral.integral_zero, Real.zero_rpow (by positivity)]

theorem exercise_10_1_4_b (K : Type) [RCLike K] (ab : a < b) (hp : 1 ≤ p) :
    ¬ definition_10_1_1 K (riemannNorm (K := K) (a := a) (b := b) p) := by
  intro laws
  exact spike_nonzero K ab ((laws.zero _).mp (spikeNormZero K ab hp))

abbrev FailureOfRiemannNorm := @exercise_10_1_4_b

end
end Zorich.MathematicalAnalysis2.Chapter10
