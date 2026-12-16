import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory
local notation "μ" => volume.restrict (Ici (0:ℝ))

def helper_sample (δ x : ℝ) := ((⌊x/δ⌋₊:ℝ)+1)*δ
noncomputable abbrev RightSample := @helper_sample

theorem helper_mesh {δ x : ℝ} (p : 0 < δ) (h : 0 ≤ x) :
    x < RightSample δ x ∧ RightSample δ x ≤ x+δ := by
  unfold RightSample helper_sample
  exact ⟨(div_lt_iff₀ p).mp (Nat.lt_floor_add_one _),
    by rw [add_mul,one_mul]; gcongr; exact (le_div_iff₀ p).mp (Nat.floor_le (by positivity))⟩
noncomputable abbrev SampleMeshBounds := @helper_mesh

theorem helper_sinc_majorant {δ x : ℝ} (p : 0 < δ) (h : 0 ≤ x) :
    ‖sinc (RightSample δ x)^2‖ ≤ 2*(1+x^2)⁻¹ := by
  let y := RightSample δ x
  have Y : x < y := (helper_mesh p h).1
  have P := h.trans_lt Y
  have A : sinc y ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_sinc_le_one y)]
  have B : sinc y ^ 2 * y^2 ≤ 1 := by
    rw [← mul_pow,sinc_of_ne_zero P.ne',div_mul_cancel₀ _ P.ne']
    nlinarith [abs_le.mp (abs_sin_le_one y)]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have C := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h Y.le 2) (sq_nonneg (sinc y))
  change sinc y ^ 2 * (1+x^2) ≤ 2
  linarith
noncomputable abbrev SincSquareMajorant := @helper_sinc_majorant

theorem helper_step_integrable {δ : ℝ} (p : 0 < δ) :
    Integrable (fun x => sinc (RightSample δ x)^2) μ := by
  apply (integrable_inv_one_add_sq.integrableOn.const_mul 2).mono'
  · unfold RightSample helper_sample
    have H : Measurable (fun x : ℝ => ⌊x/δ⌋₊) := (measurable_id.div_const δ).nat_floor
    exact (by fun_prop : Measurable (fun x : ℝ => sinc (((⌊x/δ⌋₊:ℝ)+1)*δ)^2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x h using helper_sinc_majorant p h
noncomputable abbrev SincStepsIntegrable := @helper_step_integrable

theorem helper_step_limit :
    Tendsto (fun δ => ∫ x, sinc (RightSample δ x)^2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, sinc x^2 ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 2*(1+x^2)⁻¹) _ _
    (integrable_inv_one_add_sq.integrableOn.const_mul 2)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x h
    have L : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have T : Tendsto (fun δ => RightSample δ x) (𝓝[>] 0) (𝓝 x) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun δ : ℝ => x+δ) (𝓝[>] 0) (𝓝 x) by simpa using L.const_add x)
      · filter_upwards [self_mem_nhdsWithin] with δ p using (helper_mesh p h).1.le
      · filter_upwards [self_mem_nhdsWithin] with δ p using (helper_mesh p h).2
    exact ((continuous_sinc.tendsto x).comp T).pow 2
  · filter_upwards [self_mem_nhdsWithin] with δ p using (helper_step_integrable p).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ p
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x h using helper_sinc_majorant p h
noncomputable abbrev SincStepsLimit := @helper_step_limit

theorem helper_step_sum {δ : ℝ} (p : 0 < δ) :
    HasSum (fun k : ℕ => sin ((k+1)*δ)^2 / ((k+1)^2 * δ))
      (∫ x, sinc (RightSample δ x)^2 ∂μ) := by
  let s := fun k : ℕ => Ico ((k:ℝ)*δ) ((k+1:ℝ)*δ)
  have E (x : ℝ) (k : ℕ) : x ∈ s k ↔ 0 ≤ x ∧ ⌊x/δ⌋₊ = k := by
    by_cases H : 0 ≤ x
    · simp only [s,mem_Ico,H,true_and,Nat.floor_eq_iff (div_nonneg H p.le),
        le_div_iff₀ p,div_lt_iff₀ p]
    · have G : x < k*δ := (lt_of_not_ge H).trans_le (by positivity)
      simp [s,H,G.not_ge]
  have U : (⋃ k, s k) = Ici 0 := by
    ext x
    simp [E]
  have D : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j h
    exact disjoint_left.mpr fun x hx hy => h (((E x i).mp hx).2.symm.trans ((E x j).mp hy).2)
  have I : IntegrableOn (fun x => sinc (RightSample δ x)^2) (⋃ k, s k) := by
    rw [U]; exact helper_step_integrable p
  have T := hasSum_integral_iUnion (fun i => show MeasurableSet (s i) from measurableSet_Ico) D I
  rw [U] at T
  apply T.congr_fun
  intro k
  have B : (k:ℝ)*δ ≤ (k+1:ℝ)*δ := by nlinarith
  rw [setIntegral_congr_fun (show MeasurableSet (s k) from measurableSet_Ico)
    (show EqOn (fun x => sinc (RightSample δ x)^2)
      (fun _ => sinc ((k+1)*δ)^2) (s k) from fun x hx => by
        simp only [RightSample,helper_sample,((E x k).mp hx).2]),
    setIntegral_const,smul_eq_mul,volume_real_Ico_of_le B,sinc_of_ne_zero (by positivity)]
  field_simp
  <;> ring
noncomputable abbrev SincStepIntegralSum := @helper_step_sum

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
