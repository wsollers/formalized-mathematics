import Lebl.BasicAnalysis2.Chapter11.Spectra
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set MeasureTheory AddCircle Complex
open scoped Topology Real
local instance : Fact (0 < Turn) := ⟨by unfold Turn; positivity⟩

private def partialAtZero (N : ℕ) : C(Torus,ℂ) →L[ℂ] ℂ :=
  ∑ n ∈ frequencies N, (innerSL ℂ (fourierLp (T := Turn) 2 n)).comp
    (ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle Turn _) ℂ)

private theorem partialFormula (N : ℕ) (f : C(Torus,ℂ)) :
    partialAtZero N f = ∑ n ∈ frequencies N, fourierCoeff f n := by
  rw [partialAtZero,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [← fourierCoeff_toLp,← fourierBasis_repr,fourierBasis.repr_apply_apply,coe_fourierBasis]
  rfl

private def foldedMode (m : ℤ) : C(Torus,ℂ) :=
  ⟨liftIco Turn (-π) (fun t => Mode m |t|),liftIco_continuous
    (by rw [show -π+Turn = π by unfold Turn; ring,abs_neg])
    (by unfold Mode p192_l17 phase; fun_prop)⟩

private def halfMass (j : ℤ) : ℝ := (1-(-1:ℝ)^j)/j

private theorem halfPositive {j : ℤ} (h : 0 < j) : 0 ≤ halfMass j := by
  rw [halfMass,neg_one_zpow_eq_ite]
  apply div_nonneg _ (by positivity)
  split <;> norm_num

private theorem halfIntegral (j : ℤ) (p : 0 < j) :
    (∫ t in (0:ℝ)..π, Mode j t) = I*halfMass j := by
  have e := modeArea (n := -j) (by omega) 0 π
  rw [(antipodes (-j)).1,neg_neg,show Mode j 0 = 1 by simp [Mode,p192_l17,phase],
    zpow_neg,← inv_zpow,inv_neg,inv_one] at e
  rw [e,halfMass]
  push_cast
  have a : (j:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp [I_ne_zero,a]
  linear_combination ((-1:ℂ)^j-1)*I_sq

private theorem foldedCoefficient {k m : ℤ} (l : -m < k) (r : k < m) :
    Turn * (fourierCoeff (foldedMode m) k).im = halfMass (m+k) + halfMass (m-k) := by
  let f := fun t : ℝ => Mode (-k) t * foldedMode m (t : Torus)
  have e (t : ℝ) (ht : t ∈ Ioo (-π) π) : foldedMode m (t : Torus) = Mode m |t| :=
    liftIco_coe_apply (p := Turn) (a := -π) (x := t) (f := fun s => Mode m |s|) (by rw [show -π+Turn = π by unfold Turn; ring]; exact ⟨ht.1.le,ht.2⟩)
  have a : (∫ t in (-π)..0, f t) = I*halfMass (m+k) := by
    rw [← halfIntegral _ (by omega : 0 < m+k)]
    have w := intervalIntegral.integral_comp_neg (a := -π) (b := 0) (Mode (m+k))
    rw [neg_zero,neg_neg] at w
    rw [← w]
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos])
    intro t ht
    unfold f
    rw [e t ⟨ht.1,ht.2.trans Real.pi_pos⟩,abs_of_neg ht.2]
    unfold Mode p192_l17
    rw [← phaseAdd]; push_cast; congr 1; ring
  have b : (∫ t in (0:ℝ)..π, f t) = I*halfMass (m-k) := by
    rw [← halfIntegral _ (by omega : 0 < m-k)]
    apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
    intro t ht
    unfold f
    rw [e t ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩,abs_of_pos ht.1]
    unfold Mode p192_l17
    rw [← phaseAdd]; push_cast; congr 1; ring
  have c : Continuous f := by unfold f Mode p192_l17 phase; fun_prop
  rw [p200_l05,← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (-π) 0) (c.intervalIntegrable 0 π),a,b]
  simp [Complex.real_smul,Turn,Real.pi_ne_zero]
  <;> field_simp [Real.pi_ne_zero]

private theorem harmonicTest (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / (i+1) : ℝ) ≤
      Turn * ‖partialAtZero N (foldedMode (N+1))‖ := by
  let m : ℤ := N+1
  let r := fun k : ℤ => halfMass (m+k) + halfMass (m-k)
  let j := fun i : ℕ => (N:ℤ)-2*i
  have s : (Finset.range N).image j ⊆ frequencies N := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    simp only [frequencies,Finset.mem_Icc,j,Finset.mem_range] at *
    omega
  have low (i : ℕ) (hi : i ∈ Finset.range N) : 1 / (i+1:ℝ) ≤ r (j i) := by
    rw [Finset.mem_range] at hi
    have l : 0 < m+j i := by unfold m j; omega
    refine le_add_of_nonneg_of_le (halfPositive l) ?_
    have o : ¬ Even (m-j i) := by rintro ⟨z,h⟩; unfold m j at h; omega
    rw [halfMass,neg_one_zpow_eq_ite,if_neg o]
    unfold m j
    push_cast
    rw [show (N:ℝ)+1-(N-2*i) = 2*i+1 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have positive (k) (hk : k ∈ frequencies N) : 0 ≤ r k := by
    simp only [frequencies,Finset.mem_Icc] at hk
    exact add_nonneg (halfPositive (by unfold m; omega)) (halfPositive (by unfold m; omega))
  have h : ∑ i ∈ Finset.range N, (1 / (i+1) : ℝ) ≤ ∑ k ∈ frequencies N, r k := by
    refine (Finset.sum_le_sum low).trans ?_
    rw [← Finset.sum_image (f := r) (show Set.InjOn j ↑(Finset.range N) from
      fun _ _ _ _ e => by unfold j at e; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg s (fun k hk _ => positive k hk)
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (im_le_norm (partialAtZero N (foldedMode m))) (by unfold Turn; positivity)))
  rw [partialFormula,Complex.im_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [frequencies,Finset.mem_Icc] at hk
  exact (foldedCoefficient (by unfold m; omega : -m < k) (by unfold m; omega : k < m)).symm

theorem p195_l63 :
    ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f Turn ∧
      ¬ ∃ z, Tendsto (fun N => truncation f N 0) atTop (𝓝 z) := by
  by_contra! h
  have bounded (f : C(Torus,ℂ)) : ∃ C, ∀ N, ‖partialAtZero N f‖ ≤ C := by
    let g := fun x : ℝ => f (x : Torus)
    obtain ⟨z,t⟩ := h g (by unfold g; fun_prop) (fun x => by unfold g; rw [coe_add_period])
    have e (N) : truncation g N 0 = partialAtZero N f := by
      rw [partialFormula,truncation,SymmetricSum,p194_l15]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [FormalFourierTerm,p193_l77,show Mode n 0 = 1 by simp [Mode,p192_l17,phase],
        mul_one,p194_l25,p200_l05]
    obtain ⟨C,b⟩ := t.norm.isBoundedUnder_le
    obtain ⟨n,hN⟩ := eventually_atTop.1 b
    obtain ⟨B,hB⟩ := ((Finset.range n).finite_toSet.image (fun j => ‖truncation g j 0‖)).bddAbove
    refine ⟨max B C,fun N => ?_⟩
    rw [← e]
    rcases lt_or_ge N n with l|l
    · exact le_max_of_le_left (hB ⟨N,Finset.mem_range.mpr l,rfl⟩)
    exact le_max_of_le_right (hN N l)
  obtain ⟨C,b⟩ := banach_steinhaus bounded
  obtain ⟨N,k⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (Turn*C))).exists
  have u : ‖foldedMode (N+1)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr
    (fun z => (modeNorm ((N:ℤ)+1) |(equivIco Turn (-π) z).val|).le)
  exact k.not_ge ((harmonicTest N).trans (mul_le_mul_of_nonneg_left
    (((partialAtZero N).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans
      (b N))) (by unfold Turn; positivity)))
abbrev ContinuousDivergentSpectrum := p195_l63 -- 195:62-65 Folded modes force harmonic growth of the partial-sum operators, hence some continuous periodic trace diverges at zero.

theorem p203_l66 :
    ∃ f : ℝ → ℂ, Continuous f ∧ f (-π) = f π ∧
      (∀ ε : ℝ, 0 < ε → ∃ s : Finset ℤ, ∃ c : ℤ → ℂ,
        ∀ t ∈ Icc (-π) π, ‖f t-∑ n ∈ s, c n*Mode n t‖ < ε) ∧
      ¬ ∃ z, Tendsto (fun N => truncation f N 0) atTop (𝓝 z) := by
  obtain ⟨f,h,p,k⟩ := p195_l63
  have e : f (-π) = f π := by
    simpa [show -π+Turn = π by unfold Turn; ring] using (p (-π)).symm
  exact ⟨f,h,e,exercise_11_7_8 f h.continuousOn e,k⟩
abbrev ApproximationWithoutFourierConvergence := p203_l66 -- 203:64-68 One continuous trace allows arbitrarily accurate trigonometric approximants but not even convergence of its symmetric projections at zero.

end Lebl.BasicAnalysis2.Chapter11
