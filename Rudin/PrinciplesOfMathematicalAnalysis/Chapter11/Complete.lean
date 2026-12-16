import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Orthonormal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace
local notation "Q" => definition_11_34

variable {u : ℕ → Lp ℂ 2 μ}

theorem definition_11_41 (u : ℕ → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) :
    (Tendsto u atTop (𝓝 f) ↔ Tendsto (fun n => ‖u n - f‖) atTop (𝓝 0)) ∧
    (CauchySeq u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε) := by
  refine ⟨tendsto_iff_norm_sub_tendsto_zero,?_⟩
  simp only [Metric.cauchySeq_iff,dist_eq_norm]
noncomputable abbrev QuadraticConvergence := @definition_11_41

theorem theorem_11_42 (h : CauchySeq u) : ∃ f, Tendsto u atTop (𝓝 f) :=
  cauchySeq_tendsto_of_complete h
noncomputable abbrev QuadraticComplete := @theorem_11_42

theorem helper_ae_summable (v : ℕ → Lp ℂ 2 μ) (h : Summable fun n => ‖v n‖) :
    ∀ᵐ x ∂μ, Summable fun n => ‖v n x‖ := by
  let w := fun n => (Lp.memLp (v n)).norm.toLp _
  have s : Summable w := by
    apply Summable.of_norm
    simp only [w,Lp.norm_toLp,eLpNorm_norm]
    exact h
  obtain ⟨r,d,t⟩ := (tendstoInMeasure_of_tendsto_Lp s.hasSum.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [t,ae_all_iff.mpr (fun n => Lp.coeFn_finsetSum (Finset.range n) w),
    ae_all_iff.mpr (fun n => (Lp.memLp (v n)).norm.coeFn_toLp)] with x l e z
  apply summable_of_sum_range_le (c := (∑' j, w j) x) (fun _ => norm_nonneg _)
  intro n
  apply ge_of_tendsto l
  filter_upwards [d.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
  rw [e,Finset.sum_apply]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
    (fun j _ _ => norm_nonneg (v j x)))
  exact le_of_eq (Finset.sum_congr rfl fun j _ => (z j).symm)
noncomputable abbrev AbsoluteSeriesAlmostEverywhere := @helper_ae_summable

theorem theorem_11_42_series (h : CauchySeq u) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ n, ‖u (r (n+1)) - u (r n)‖ < (1/2:ℝ)^(n+1)) ∧
      (∀ᵐ x ∂μ, Summable fun n => ‖u (r (n+1)) x - u (r n) x‖) ∧
      ∀ g : Lp ℂ 2 μ, (∑' n, ∫ x, ‖g x‖ * ‖(u (r (n+1)) - u (r n)) x‖ ∂μ) ≤ ‖g‖ := by
  obtain ⟨r,d,p⟩ := Metric.exists_subseq_bounded_of_cauchySeq _ h
    (fun n => (1/2:ℝ)^(n+1)) (by intro; positivity)
  let v := fun n => u (r (n+1)) - u (r n)
  have b (n : ℕ) : ‖v n‖ < (1/2:ℝ)^(n+1) := by
    simpa [v,dist_eq_norm] using p n _ (d.monotone (Nat.le_succ n))
  have geo : HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)) 1 := by
    have g := (hasSum_geometric_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).mul_right (1/2)
    norm_num [pow_succ] at g ⊢
    exact g
  have s := Summable.of_nonneg_of_le (fun n => norm_nonneg (v n)) (fun n => (b n).le) geo.summable
  refine ⟨r,d,b,?_,fun g => ?_⟩
  · filter_upwards [helper_ae_summable v s,
      ae_all_iff.mpr (fun n => Lp.coeFn_sub (u (r (n+1))) (u (r n)))] with x a e
    exact a.congr fun n => congrArg norm (e n)
  · have t (n : ℕ) : (∫ x, ‖g x‖ * ‖v n x‖ ∂μ) ≤ ‖g‖ * (1/2:ℝ)^(n+1) := by
      rw [← helper_inner_norms (Lp.memLp g) (Lp.memLp (v n))]
      apply le_trans (real_inner_le_norm _ _)
      simp only [Lp.norm_toLp,eLpNorm_norm]
      exact mul_le_mul_of_nonneg_left (b n).le (norm_nonneg g)
    have k := geo.mul_left ‖g‖
    rw [mul_one] at k
    exact (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => by positivity)
      t k.summable).tsum_le_tsum t k.summable |>.trans_eq k.tsum_eq
noncomputable abbrev SummableIncrements := @theorem_11_42_series

theorem theorem_11_42_limit (h : CauchySeq u) :
    ∃ f : Lp ℂ 2 μ, Tendsto u atTop (𝓝 f) ∧
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ x ∂μ, Tendsto (fun n => u (r n) x) atTop (𝓝 (f x)) := by
  obtain ⟨f,t⟩ := theorem_11_42 h
  exact ⟨f,t,(tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae⟩
noncomputable abbrev SubsequenceLimit := @theorem_11_42_limit

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
