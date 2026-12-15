import Bridger.RealAnalysisConstructive.Chapter05.Completion
import Bridger.RealAnalysisConstructive.Chapter03.SequenceOrder
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Filter Topology Chapter04

variable {a b : ℝ} {n : ℕ}

def ratio (a b : ℝ) (n : ℕ) := (b/a)^((n:ℝ)⁻¹)
def geo (a b : ℝ) (n i : ℕ) := a*ratio a b n^i
def right (p : ℕ → ℝ) (i : ℕ) := p (i+1)
def fermat (s : ℤ) (a b : ℝ) (n : ℕ) :=
  RiemannSum (fun x => x^s) (geo a b n) (right (geo a b n)) n

theorem p188_l41_counterexample : (0:ℝ) < 1 ∧ geo 0 1 2 2 ≠ 1 := by
  norm_num [geo]
abbrev ZeroStartFailure := @p188_l41_counterexample

lemma geoStep (a b : ℝ) (n i : ℕ) : geo a b n (i+1) = geo a b n i * ratio a b n := by
  rw [geo,geo,pow_succ,mul_assoc]

theorem p188_l41_corrected (p : 0 < a) (o : a < b) (q : 0 < n) :
    1 < ratio a b n ∧ Partition a b n (geo a b n) ∧ StrictMono (geo a b n) := by
  have v := p.trans o
  have r : 1 < ratio a b n := Real.one_lt_rpow ((one_lt_div p).mpr o) (by positivity)
  have m : StrictMono (geo a b n) := strictMono_nat_of_lt_succ fun i => by
    rw [geoStep]
    have t := zero_lt_one.trans r
    exact lt_mul_of_one_lt_right (by unfold geo; positivity) r
  refine ⟨r,⟨by simp [geo],?_,fun i _ => (m (Nat.lt_succ_self i)).le⟩,m⟩
  rw [geo,ratio,Real.rpow_inv_natCast_pow (by positivity) q.ne',mul_div_cancel₀ _ p.ne']
abbrev FermatPartition := @p188_l41_corrected

theorem exercise_5_1_6_a (p : 0 < a) (o : a < b) :
    Tendsto (ratio a b) atTop (𝓝 1) ∧ ∀ d > 0, ∀ᶠ k in atTop, Short (geo a b k) k d := by
  have t : Tendsto (ratio a b) atTop (𝓝 1) := Chapter03.exercise_3_1_3 (div_pos (p.trans o) p)
  refine ⟨t,fun d q => ?_⟩
  have w : Tendsto (fun k => b*(ratio a b k-1)) atTop (𝓝 0) := by
    simpa using (t.sub_const 1).const_mul b
  filter_upwards [eventually_gt_atTop 0,w.eventually (gt_mem_nhds q)] with k s u
  intro i hi
  obtain ⟨r,P,_⟩ := p188_l41_corrected p o s
  rw [stepSize,geoStep,← mul_sub_one]
  exact (mul_le_mul_of_nonneg_right (node P hi.le).2 (sub_nonneg.mpr r.le)).trans_lt u
abbrev FermatVanishingMesh := @exercise_5_1_6_a

theorem p188_l61 (s : ℤ) (p : 0 < a) (o : a < b) (n : ℕ) :
    fermat s a b n = a^(s+1)*ratio a b n^s*(ratio a b n-1)*
      ∑ i ∈ range n, (ratio a b n^(s+1))^i := by
  have r := (Real.rpow_pos_of_pos (div_pos (p.trans o) p) ((n:ℝ)⁻¹)).ne'
  change ratio a b n ≠ 0 at r
  rw [mul_sum]
  unfold fermat RiemannSum definition_5_1_8 weighted
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [right,stepSize,geoStep,mul_zpow]
  unfold geo
  have t : (ratio a b n^i)^s = (ratio a b n^s)^i := by
    rw [← zpow_natCast (ratio a b n) i,← zpow_natCast (ratio a b n^s) i,
      ← zpow_mul,← zpow_mul,mul_comm (i:ℤ)]
  rw [mul_zpow,t,zpow_add₀ p.ne',zpow_one,zpow_add₀ r,zpow_one,mul_pow]
  ring
abbrev GeometricPowerSum := @p188_l61

def slopeAtOne (s : ℤ) (r : ℝ) := (r^(s+1)-1)/(r-1)

theorem exercise_5_1_6_b (p : 0 < a) (o : a < b) (q : 0 < n) (s : ℤ) :
    fermat s a b n*slopeAtOne s (ratio a b n) = (b^(s+1)-a^(s+1))*ratio a b n^s := by
  obtain ⟨r,P,_⟩ := p188_l41_corrected p o q
  have R := zero_lt_one.trans r
  let x := geo a b n
  let β := ratio a b n
  have t (i : ℕ) : x (i+1)^s*(x (i+1)-x i)*slopeAtOne s β =
      (x (i+1)^(s+1)-x i^(s+1))*β^s := by
    have h : x i ≠ 0 := by unfold x geo; positivity
    have k : β ≠ 0 := R.ne'
    have w : β-1 ≠ 0 := sub_ne_zero.mpr r.ne'
    rw [show x (i+1) = x i*β from geoStep _ _ _ _,mul_zpow,mul_zpow,slopeAtOne,
      zpow_add₀ h,zpow_add₀ k,zpow_one,zpow_one]
    field_simp <;> ring
  change (∑ i ∈ range n, x (i+1)^s*(x (i+1)-x i))*slopeAtOne s β = _
  rw [sum_mul]
  simp_rw [t]
  rw [← sum_mul,sum_range_sub (fun i => x i^(s+1))]
  simp only [x,P.1,P.2.1,β]
abbrev FermatSumEvaluation := @exercise_5_1_6_b

theorem exercise_5_1_6_hint (x y : ℝ) (k : ℕ) :
    x^k-y^k = (x-y)*∑ i ∈ range k, x^i*y^(k-1-i) := by
  rw [mul_comm,geom_sum₂_mul]
abbrev PowerDifference := @exercise_5_1_6_hint

theorem exercise_5_1_6_c (p : 0 < a) (o : a < b) (s : ℤ) (h : s ≠ -1) :
    Tendsto (fermat s a b) atTop (𝓝 ((b^(s+1)-a^(s+1))/((s:ℝ)+1))) := by
  have t := (exercise_5_1_6_a p o).1
  have v : Tendsto (ratio a b) atTop (𝓝[≠] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨t,(eventually_gt_atTop 0).mono fun _ i => (p188_l41_corrected p o i).1.ne'⟩
  have r : Tendsto (fun n => slopeAtOne s (ratio a b n)) atTop (𝓝 ((s:ℝ)+1)) := by
    simpa [slopeAtOne,Function.comp_def,slope_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_zpow (s+1) (1:ℝ) (.inl one_ne_zero))).comp v
  have z : (s:ℝ)+1 ≠ 0 := by exact_mod_cast (by omega : s+1 ≠ 0)
  have u : Tendsto (fun n => ratio a b n^s) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((hasDerivAt_zpow s (1:ℝ) (.inl one_ne_zero)).continuousAt.tendsto.comp t)
  have w := (u.const_mul (b^(s+1)-a^(s+1))).div r z
  rw [mul_one] at w
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop 0,r.eventually_ne z] with n q y
  exact (div_eq_iff y).mpr (exercise_5_1_6_b p o q s).symm
abbrev FermatPowerLimit := @exercise_5_1_6_c

theorem exercise_5_1_6 (p : 0 < a) (o : a < b) (s : ℤ) (h : s ≠ -1) :
    area (fun x => x^s) a b = (b^(s+1)-a^(s+1))/((s:ℝ)+1) := by
  have c : ContinuousOn (fun x => x^s) (Icc a b) :=
    continuousOn_id.zpow₀ s fun _ i => .inl (p.trans_le i.1).ne'
  apply tendsto_nhds_unique _ (exercise_5_1_6_c p o s h)
  apply p183_l78 o.le (p156_l04.mpr (isCompact_Icc.uniformContinuousOn_of_continuous c))
    (geo a b) (fun k => right (geo a b k)) _ (exercise_5_1_6_a p o).2
  filter_upwards [eventually_gt_atTop 0] with k q
  have P := (p188_l41_corrected p o q).2.1
  exact ⟨P,fun i k => ⟨P.2.2 i k,le_rfl⟩⟩
abbrev FermatIntegerIntegral := @exercise_5_1_6

end
end Bridger.RealAnalysisConstructive.Chapter05
