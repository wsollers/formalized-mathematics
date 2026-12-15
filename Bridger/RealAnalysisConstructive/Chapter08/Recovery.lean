import Bridger.RealAnalysisConstructive.Chapter08.Identity
import Bridger.RealAnalysisConstructive.Chapter08.Symmetry

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral Chapter04 Chapter05 Chapter06
variable {f g : ℝ → ℝ} {x : ℝ}
local instance recoveryPeriod : Fact (0 < 2*π) := ⟨by positivity⟩

theorem p305_l34 : Approx (𝓝[<] 1) P := by
  constructor
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r i
    exact ⟨(kernelCont i.1.le i.2).intervalIntegrable ..,lemma_8_3_8_1 i.1.le i.2,
      lemma_8_3_8_2_corrected i.1.le i.2⟩
  intro d i j
  have k (r : ℝ) : (∫ t in -π..-d, P r t) = ∫ t in d..π, P r t := by
    have e := integral_comp_neg (a := d) (b := π) (P r)
    simpa [P,raw,den] using e.symm
  have t := lemma_8_3_8_3_corrected i j
  simpa only [tails,k,zero_add] using t.add t

theorem theorem_8_3_9 (u : UC f D) (p : Function.Periodic f (2*π)) (x : ℝ) :
    p303_l23 (liftR f) x (f x) := by
  apply ((Complex.continuous_ofReal.tendsto _).comp (approximate p305_l34 u p x)).congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r i
  exact (corollary_8_3_7 ((ucCont u).intervalIntegrable_of_Icc orderPi) p i.1.le i.2 x).symm

theorem p306_l13 {F : CF} {z : ℂ} (h : orderedZ (mode F x) z) : p303_l23 F x z :=
  (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt h).comp tendsto_map

theorem p303_l23_prefix (F : CF) (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), mode F x n*(1:ℂ)^n) = definition_8_2_10 F x N := by
  simp [definition_8_2_10]

theorem corollary_8_3_10 (u : UC f D) (p : Function.Periodic f (2*π))
    {z : ℂ} (h : orderedZ (mode (liftR f) x) z) : z = ↑(f x) :=
  tendsto_nhds_unique (p306_l13 h) (theorem_8_3_9 u p x)

theorem corollary_8_3_10_ud (u : UD f g D) (p : Function.Periodic f (2*π)) :
    TendstoUniformlyOn (fun N x => ∑ k ∈ Finset.range N, mode (liftR f) x k) (liftR f) atTop univ := by
  have h := (theorem_8_3_1 u p).2
  have t : (fun x => ∑' n, mode (liftR f) x n) = liftR f :=
    funext fun x => corollary_8_3_10 (contUC (continuousD u)) p (h.tendsto_at (mem_univ x))
  rwa [t] at h

theorem p288_l41 (u : UD f g D) (p : Function.Periodic f (2*π)) :
    Chapter07.U (definition_8_0_2 f) f univ := by
  apply Chapter07.uniform_iff.mpr
  rw [Metric.tendstoUniformlyOn_iff]
  intro e q
  have h := Metric.tendstoUniformlyOn_iff.mp (corollary_8_3_10_ud u p) e q
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n m t i
  have a := m t i
  change dist (liftR f t) (definition_8_2_10 (liftR f) t n) < e at a
  rw [proposition_8_2_11 ((continuousD u).intervalIntegrable_of_Icc orderPi)] at a
  simpa [liftR,dist_eq_norm,← Complex.ofReal_sub] using a

theorem p290_l33_corrected (u : UD f g D) (p : Function.Periodic f (2*π)) :
    ∃ a b, p288_l21 f a b := by
  let a := fun k : ℕ => if k = 0 then A f 0/2 else A f k
  refine ⟨a,B f,fun x => ?_⟩
  apply (Chapter07.point (p288_l41 u p) x trivial).congr'
  filter_upwards with N
  rw [trigPrefix,Finset.sum_range_succ']
  simp [term,a,C,S,definition_8_0_2,add_comm]

theorem p309_l55 (u : UC f D) (v : UC g D) (p : Function.Periodic f (2*π))
    (q : Function.Periodic g (2*π)) (h : coeff (liftR f) = coeff (liftR g)) : f = g := by
  funext x
  have w : mode (liftR f) x = mode (liftR g) x := by funext n; cases n <;> simp [mode,h]
  have a := theorem_8_3_9 u p x
  unfold p303_l23 radial at a
  rw [w] at a
  exact Complex.ofReal_injective (tendsto_nhds_unique a (theorem_8_3_9 v q x))

lemma foldEven {v : ℝ → ℝ} (h : Regular v) (s : Function.Even v) :
    (∫ t in -π..π, v t) = 2*∫ t in 0..π, v t := by
  have i : (0:ℝ) ∈ uIcc (-π) π := by rw [uIcc_of_le orderPi]; exact ⟨by linarith [pi_pos],pi_pos.le⟩
  have a := integral_comp_neg (a := 0) (b := π) v
  simp only [neg_zero,s _] at a
  rw [← integral_add_adjacent_intervals (h.mono_set (uIcc_subset_uIcc_left i))
    (h.mono_set (uIcc_subset_uIcc_right i)),← a]; ring

theorem lemma_8_3_11_1 (h : Regular f) (s : Function.Even f) (k : ℕ) :
    A f k = 2/π*(∫ x in 0..π, f x*C k x) ∧ B f k = 0 := by
  refine ⟨?_,evenB s k⟩
  unfold A moment
  rw [foldEven (h.mul_continuousOn (by unfold C; fun_prop)) (by intro x; simp [s x,C,mul_neg])]
  ring
theorem lemma_8_3_11_2 (h : Regular f) (s : Function.Odd f) (k : ℕ) :
    A f k = 0 ∧ B f k = 2/π*(∫ x in 0..π, f x*S k x) := by
  refine ⟨oddA s k,?_⟩
  unfold B moment
  rw [foldEven (h.mul_continuousOn (by unfold S; fun_prop)) (by intro x; simp [s x,S,mul_neg])]
  ring

lemma halfTest (h : Regular f) {w : ℝ → ℝ} (c : Continuous w) :
    moment f w = ∫ x in 0..π, f (-x)*w (-x)+f x*w x := by
  have i : (0:ℝ) ∈ uIcc (-π) π := by
    rw [uIcc_of_le orderPi]; exact ⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩
  have j := h.mul_continuousOn c.continuousOn
  have l := j.mono_set (uIcc_subset_uIcc_left i)
  have r := j.mono_set (uIcc_subset_uIcc_right i)
  have v := ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp l).symm
  simp only [neg_neg,neg_zero] at v
  rw [integral_add v r,integral_comp_neg (fun x => f x*w x),neg_zero,
    integral_add_adjacent_intervals l r] <;> rfl

theorem p306_l25 (h : Regular f) (k : ℕ) :
    ((∀ t ∈ Icc (0:ℝ) π, f (-t) = f t) →
      A f k = 2/π*(∫ x in 0..π, f x*C k x) ∧ B f k = 0) ∧
    ((∀ t ∈ Icc (0:ℝ) π, f (-t) = -f t) →
      A f k = 0 ∧ B f k = 2/π*(∫ x in 0..π, f x*S k x)) := by
  unfold A B
  rw [halfTest h (show Continuous (C k) by unfold C; fun_prop),
    halfTest h (show Continuous (S k) by unfold S; fun_prop)]
  constructor
  · intro e
    rw [integral_congr (g := fun t => 2*(f t*C k t)) (by
      rw [uIcc_of_le pi_pos.le]; intro t j; simp [C,e t j,mul_neg]; ring),
      integral_congr (g := fun _ => (0:ℝ)) (f := fun t => f (-t)*S k (-t)+f t*S k t) (by
      rw [uIcc_of_le pi_pos.le]; intro t j; simp [S,e t j,mul_neg]),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_zero]
    constructor <;> ring
  intro e
  rw [integral_congr (g := fun _ => (0:ℝ)) (f := fun t => f (-t)*C k (-t)+f t*C k t) (by
    rw [uIcc_of_le pi_pos.le]; intro t j; simp [C,e t j,mul_neg]),
    integral_congr (f := fun t => f (-t)*S k (-t)+f t*S k t) (g := fun t => 2*(f t*S k t)) (by
    rw [uIcc_of_le pi_pos.le]; intro t j; simp [S,e t j,mul_neg]; ring),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_zero]
  constructor <;> ring

def realMode (f : ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => A f 0/2
  | k+1 => term (A f) (B f) (k+1) x

lemma wrappedValue (e : f (-π) = f π) : EqOn (wrap f) f D := by
  intro y i
  rcases i.2.eq_or_lt with rfl|h
  · have t : wrap f π = wrap f (-π) := by
      simpa [show -π+2*π = π by ring] using wrapPeriodic f (-π)
    rw [t,← e]; exact AddCircle.liftIco_coe_apply ⟨le_rfl,by linarith [pi_pos]⟩
  exact AddCircle.liftIco_coe_apply ⟨i.1,by linarith⟩

lemma realRecovery (c : ContinuousOn f D) (e : f (-π) = f π) (i : x ∈ D)
    (h : Summable (realMode f x)) : HasSum (realMode f x) (f x) := by
  have u := wrapCont c e
  have m : coeff (liftR (wrap f)) = coeff (liftR f) := by
    funext k; unfold coeff
    congr 1; apply integral_congr; rw [uIcc_of_le orderPi]
    intro t j; simp [liftR,wrappedValue e j]
  have r : mode (liftR (wrap f)) x = fun n => ↑(realMode f x n) := by
    funext n
    have a : mode (liftR (wrap f)) x n = mode (liftR f) x n := by cases n <;> simp [mode,m]
    rw [a]
    have j := c.intervalIntegrable_of_Icc (μ := volume) orderPi
    cases n with
    | zero => simp [mode,realMode,p297_l44 j]
    | succ n => exact realPair j x n
  have t := corollary_8_3_10 (contUC u.continuousOn) (wrapPeriodic f)
    (x := x) (z := ↑(∑' n, realMode f x n))
    (by rw [r]; exact (Complex.hasSum_ofReal.mpr h.hasSum).tendsto_sum_nat)
  rw [wrappedValue e i] at t
  exact (Complex.ofReal_injective t) ▸ h.hasSum

abbrev PoissonIdentity := @p305_l34
abbrev PoissonRecovery := @theorem_8_3_9
abbrev AbelFromOrdinary := @p306_l13
abbrev OrdinaryRecovery := @corollary_8_3_10
abbrev UniformRecovery := @corollary_8_3_10_ud
abbrev FourierUniqueness := @p309_l55
abbrev EvenCoefficients := @lemma_8_3_11_1
abbrev OddCoefficients := @lemma_8_3_11_2

abbrev RadiusOnePrefix := @p303_l23_prefix
abbrev PeriodicUDExpansion := @p288_l41
abbrev SufficientForRawExpansion := @p290_l33_corrected

abbrev ParityInsidePeriod := @p306_l25

end
end Bridger.RealAnalysisConstructive.Chapter08
