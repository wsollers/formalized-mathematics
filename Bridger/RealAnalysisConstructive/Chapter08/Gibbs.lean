import Bridger.RealAnalysisConstructive.Chapter08.Step
import Bridger.RealAnalysisConstructive.Chapter05.Quadrature
import Bridger.RealAnalysisConstructive.Chapter07.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology Finset Chapter02 Chapter03 Chapter04 Chapter05 Chapter07

def sample (n : ℕ) := π/(2*n:ℝ)
def height := 2/π*(∫ t in 0..π, sinc t)
theorem p309_l08 {n : ℕ} (p : 0 < n) :
    pulse n (sample n) = 2/π*RiemannSum sinc (grid 0 π n) (midTags (grid 0 π n)) n := by
  unfold pulse RiemannSum definition_5_1_8 Chapter05.weighted
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; dsimp only
  rw [(p184_l39 pi_pos.le p).2 i,show midTags (grid 0 π n) i = (2*i+1:ℝ)*sample n by
    unfold midTags mid grid sample; push_cast; field_simp; ring,
    sinc_of_ne_zero (by unfold sample; positivity)]
  unfold sample; field_simp; ring

theorem p309_l11 : Tendsto sample atTop (𝓝 0) ∧
    Tendsto (fun n => pulse n (sample n)) atTop (𝓝 height) := by
  have s : Tendsto (fun n : ℕ => π/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · have e : sample = fun n : ℕ => (π/(n:ℝ))/2 := by funext n; unfold sample; ring
    rw [e]; simpa using s.div_const 2
  have r := p183_l78 pi_pos.le (contUC continuous_sinc.continuousOn) (grid 0 π)
    (fun n => midTags (grid 0 π n))
    (by filter_upwards [eventually_gt_atTop 0] with n p
        exact ⟨(p184_l39 pi_pos.le p).1,p187_l57 (p184_l39 pi_pos.le p).1⟩)
    (by intro d p
        filter_upwards [eventually_gt_atTop 0,s.eventually (gt_mem_nhds p)] with n i j
        intro k _; rw [(p184_l39 pi_pos.le i).2 k,sub_zero]; exact j)
  rw [areaEq pi_pos.le continuous_sinc.continuousOn] at r
  exact (r.const_mul (2/π)).congr' ((eventually_gt_atTop 0).mono fun _ p => (p309_l08 p).symm)

def panel (m : ℕ) (x : ℝ) :=
  ∑ k ∈ range (m+1), (-1:ℝ)^k*x^(2*k)/(2*k+1).factorial
lemma panelSin (m : ℕ) (x : ℝ) : panel m x*x = trigPoly 1 m x := by
  unfold panel trigPoly sums pref
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _; dsimp only; unfold trigRow; rw [pow_succ x (2*k)]; ring

lemma panels {x : ℝ} (i : x ∈ Ioo 0 π) : panel 5 x ≤ sinc x ∧ sinc x ≤ panel 4 x := by
  have j := (trigBrackets (d := 1) (n := 4) (ofSum (Real.hasSum_sin x))
    (by norm_num; nlinarith [i.1,i.2,pi_lt_four])).1
  have w : panel 5 x ≤ panel 4 x := by
    change (∑ k ∈ range (5+1), (-1:ℝ)^k*x^(2*k)/(2*k+1).factorial) ≤ _
    rw [sum_range_succ]; apply add_le_of_nonpos_right
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg i.1.le _)) (by positivity)
  rw [sinc_of_ne_zero i.1.ne',le_div_iff₀ i.1,div_le_iff₀ i.1,panelSin,panelSin]
  rw [Set.uIcc_comm,Set.uIcc_of_le (show trigPoly 1 5 x ≤ trigPoly 1 4 x by
    rw [← panelSin,← panelSin]; exact mul_le_mul_of_nonneg_right w i.1.le)] at j
  exact j

lemma panelArea (m : ℕ) : 2/π*(∫ x in 0..π, panel m x) =
    ∑ k ∈ range (m+1), 2*(-1:ℝ)^k*π^(2*k)/((2*k+1).factorial*(2*k+1:ℝ)) := by
  unfold panel
  rw [intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) ..),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,pow_succ π]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero]
  push_cast; field_simp <;> ring

theorem p309_l12 : height-1 ∈ Ioo (178/1000:ℝ) (180/1000) := by
  have c (m : ℕ) : Continuous (panel m) := by unfold panel; fun_prop
  have lo := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) pi_pos.le
    ((c 5).intervalIntegrable ..) (continuous_sinc.intervalIntegrable ..)
    (fun _ i => (panels i).1)) (show 0 ≤ 2/π by positivity)
  have hi := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) pi_pos.le
    (continuous_sinc.intervalIntegrable ..) ((c 4).intervalIntegrable ..)
    (fun _ i => (panels i).2)) (show 0 ≤ 2/π by positivity)
  have L (k : ℕ) : (3.141592:ℝ)^k ≤ π^k := by gcongr; exact pi_gt_d6.le
  have H (k : ℕ) : π^k ≤ (3.141593:ℝ)^k := by gcongr; exact pi_lt_d6.le
  rw [panelArea] at lo hi
  unfold height
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  constructor
  · linarith [H 2,L 4,H 6,L 8,H 10]
  linarith [L 2,H 4,L 6,H 8]

theorem p309_l13 (k : ℤ) : ∀ᶠ n in atTop, 1.178 < |pulse n (sample n+k*π)| ∧
    pulse n (-sample n+k*π) = -pulse n (sample n+k*π) := by
  filter_upwards [p309_l11.2.eventually (lt_mem_nhds (by linarith [p309_l12.1] : 1.178 < height))]
    with n i
  rw [pulseShift,pulseShift,abs_mul,← cos_int_mul_pi,abs_cos_int_mul_pi,one_mul]
  refine ⟨i.trans_le (le_abs_self _),?_⟩
  simp [pulse,mul_neg,Finset.sum_neg_distrib,neg_div]

abbrev HornMesh := @p309_l08
abbrev ShrinkingHorn := @p309_l11
abbrev GibbsBounds := @p309_l12
abbrev PersistentHorns := @p309_l13

end
end Bridger.RealAnalysisConstructive.Chapter08
