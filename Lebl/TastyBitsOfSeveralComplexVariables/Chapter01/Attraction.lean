import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cartan
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Metric Filter Function
open scoped Topology NNReal ENNReal
variable {n : ℕ} {U : Set (Space n)} {F : Space n → Space n} {a : Space n}

private lemma shrinking_power [NeZero n] (D : Space n →L[ℂ] Space n)
    (hs : ∀ (c : ℂ) (v : Space n), v ≠ 0 → D v = c • v → ‖c‖ < 1) :
    ∃ k : ℕ, 0 < k ∧ ‖D ^ k‖₊ < 1 := by
  have hr : spectralRadius ℂ D < 1 := by
    rw [← ENNReal.coe_one]
    apply spectrum.spectralRadius_lt_of_forall_lt
    intro c hc
    rw [ContinuousLinearMap.spectrum_eq] at hc
    obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hc).exists_hasEigenvector
    exact hs c v hv.2 hv.apply_eq_smul
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius D).eventually
      (gt_mem_nhds hr))).exists
  refine ⟨k,hk,?_⟩
  change ‖D ^ k‖ < 1
  by_contra! h
  exact (not_le.mpr he) (by simpa using
    ENNReal.ofReal_le_ofReal (Real.one_le_rpow h (by positivity : (0:ℝ) ≤ 1 / k)))

private lemma full_orbit {k : ℕ} (hk : 0 < k) (he : F a = a) (hc : ContinuousAt F a)
    {x : Space n} (h : Tendsto (fun j => F^[k]^[j] x) atTop (𝓝 a)) :
    Tendsto (fun j => F^[j] x) atTop (𝓝 a) := by
  intro W hW
  have ev : ∀ᶠ j in atTop, ∀ i : Fin k, F^[i.val] (F^[k]^[j] x) ∈ W := by
    apply eventually_all.mpr
    intro i
    have hi : Tendsto (F^[i.val]) (𝓝 a) (𝓝 a) := by
      simpa only [iterate_fixed he] using (hc.iterate he i.val).tendsto
    exact (hi.comp h).eventually hW
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  change ∀ᶠ j in atTop, F^[j] x ∈ W
  filter_upwards [eventually_ge_atTop (k*N)] with j hj
  have h' := hN (j/k) ((Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])) ⟨j%k,Nat.mod_lt j hk⟩
  change F^[j] x ∈ W
  simpa only [← iterate_mul,← iterate_add_apply,Nat.mod_add_div] using h'

theorem exercise_1_5_9 [NeZero n] (ho : IsOpen U) (ha : a ∈ U)
    (hf : definition_1_3_4 U F) (hm : MapsTo F U U) (he : F a = a)
    (hs : ∀ (c : ℂ) (v : Space n), v ≠ 0 → fderiv ℂ F a v = c • v → ‖c‖ < 1) :
    ∃ W ∈ 𝓝 a, W ⊆ U ∧ ∀ x ∈ W, Tendsto (fun j => F^[j] x) atTop (𝓝 a) := by
  obtain ⟨k,hk,hn⟩ := shrinking_power _ hs
  obtain ⟨q,hq,hq'⟩ := exists_between hn
  have hd := (map_iff ho).mp hf
  have hc : ContDiffOn ℂ 1 F U :=
    contDiffOn_pi.mpr fun i => (complex_smooth ho (hf i)).of_le (by simp)
  have hd' := (hd.differentiableAt (ho.mem_nhds ha)).hasFDerivAt
  have hD := ((hc.contDiffAt (ho.mem_nhds ha)).hasStrictFDerivAt' hd' one_ne_zero).iterate he k
  obtain ⟨S,hS,hL⟩ := hD.exists_lipschitzOnWith_of_nnnorm_lt q hq
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (ho.mem_nhds ha))
  refine ⟨ball a r,ball_mem_nhds _ hr,fun _ h => (hsub h).2,fun x hx =>
    full_orbit hk he hd'.continuousAt ?_⟩
  have hq₁ : (q:ℝ) < 1 := hq'
  have bound (j : ℕ) : dist (F^[k]^[j] x) a ≤ (q:ℝ)^j * dist x a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hy : F^[k]^[j] x ∈ ball a r := ih.trans_lt
        ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ q.coe_nonneg hq₁.le)).trans_lt
          (mem_ball.mp hx))
      have h := hL.dist_le_mul _ (hsub hy).1 _ (hsub (mem_ball_self hr)).1
      rw [iterate_fixed he] at h
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih q.coe_nonneg)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) bound (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq₁).mul_const (dist x a))
abbrev AttractingFixedPoint := @exercise_1_5_9

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
