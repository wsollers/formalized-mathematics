import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Mixed
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Integration

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Chapter06 Chapter07
variable {a b c d s : ℝ} {α : ℝ → ℝ} {f p : ℝ → ℝ → ℝ}

def parameter_slice (f : ℝ → ℝ → ℝ) (s : ℝ) := fun x => f x s
noncomputable abbrev ParameterSlice := @parameter_slice

theorem theorem_9_42_uniform
    (D : ∀ ε > 0, ∀ᶠ t in 𝓝 s, ∀ x ∈ Icc a b,
      HasDerivAt (f x) (p x t) t ∧ dist (p x t) (p x s) < ε) :
    TendstoUniformlyOn (fun h x => h⁻¹ * (f x (s+h) - f x s))
      (parameter_slice p s) (𝓝[≠] 0) (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨r,hr,R⟩ := Metric.mem_nhds_iff.mp (D ε he)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hr)] with h hh hm
  change h ≠ 0 at hh
  have m : |h| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hm
  intro x hx
  have H (y) (hy : y ∈ uIcc s (s+h)) :=
    R (Metric.mem_ball.mpr ((helper_segment_close hy).trans_lt m)) x hx
  obtain ⟨y,hy,e⟩ := helper_segment_mean (a := s) (b := s+h)
    (u := f x) (v := p x) (by simpa [eq_comm] using hh) (fun t ht => (H t ht).1)
  rw [e, add_sub_cancel_left, inv_mul_cancel_left₀ hh, dist_comm]
  exact (H y (uIoo_subset_uIcc_self hy)).2
noncomputable abbrev UniformParameterQuotients := @theorem_9_42_uniform

theorem theorem_9_42 (m : s ∈ Ioo c d)
    (H : ∀ t ∈ Icc c d, RSIntegrable (parameter_slice f t) α a b)
    (D : ∀ ε > 0, ∀ᶠ t in 𝓝 s, ∀ x ∈ Icc a b,
      HasDerivAt (f x) (p x t) t ∧ dist (p x t) (p x s) < ε) :
    RSIntegrable (parameter_slice p s) α a b ∧
    HasDerivAt (fun t => RSIntegral (parameter_slice f t) α a b)
      (RSIntegral (parameter_slice p s) α a b) s := by
  let Q := fun (h x : ℝ) => h⁻¹ * (f x (s+h) - f x s)
  let F := fun t => RSIntegral (parameter_slice f t) α a b
  have T : TendstoUniformlyOn Q (parameter_slice p s) (𝓝[≠] 0) (Icc a b) :=
    theorem_9_42_uniform D
  have L : Tendsto (fun h : ℝ => s+h) (𝓝[≠] 0) (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0))
  have K : ∀ᶠ h in 𝓝[≠] (0:ℝ), RSIntegrable (Q h) α a b ∧
      RSIntegral (Q h) α a b = (F (s+h) - F s) / h := by
    filter_upwards [L.eventually (Ioo_mem_nhds m.1 m.2)] with h hh
    have B := helper_sub_integral (H _ (Ioo_subset_Icc_self hh)) (H _ (Ioo_subset_Icc_self m))
    have J := theorem_6_12_scale B.1 h⁻¹
    rw [B.2, ← div_eq_inv_mul] at J
    exact J
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually K)
  have B := (theorem_7_16_real (u := fun n => Q (u (n+N)))
    (fun n => (hN _ (Nat.le_add_left N n)).1)
    (fun V hv => (hu.comp (tendsto_add_atTop_nat N)).eventually (T V hv))).1
  refine ⟨B, preliminaries_9_10 F _ _ |>.mpr ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,l,z⟩ := helper_budget (α b - α a) he
  filter_upwards [K, Metric.tendstoUniformlyOn_iff.mp T δ l] with h k e
  have J := helper_sub_integral B k.1
  rw [← k.2, dist_comm, Real.dist_eq, ← J.2]
  exact (theorem_6_12_d J.1 (fun x hx => by simpa [Real.dist_eq] using (e x hx).le)).trans_lt z
noncomputable abbrev StieltjesParameterDerivative := @theorem_9_42

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
