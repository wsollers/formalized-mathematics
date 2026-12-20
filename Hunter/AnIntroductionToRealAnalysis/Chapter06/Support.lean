import Hunter.AnIntroductionToRealAnalysis.Chapter06.Flat
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set
open scoped ContDiff

theorem definition_6_26 (f : ℝ → ℝ) :
    HasCompactSupport f ↔ ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R ≤ |x| → f x = 0 := by
  constructor
  · intro h
    obtain ⟨r, hr, hs⟩ := h.isCompact.isBounded.subset_ball_lt 0 0
    refine ⟨r, hr.le, fun x hx => ?_⟩
    by_contra hn
    have he := hs (subset_tsupport f (show x ∈ Function.support f from hn))
    exact hx.not_gt (by simpa [Metric.mem_ball, Real.dist_eq] using he)
  · rintro ⟨r, _, h⟩
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) ?_
    intro x hx
    exact abs_le.mp (le_of_not_gt fun he => hx (h x he.le))

abbrev CompactnessByVanishing := definition_6_26

def tent (x : ℝ) := max 0 (1 - |x|)

theorem p092_l25 : Continuous tent ∧ HasCompactSupport tent ∧
    ∀ x, tent x = if |x| < 1 then 1 - |x| else 0 := by
  have h (x : ℝ) : tent x = if |x| < 1 then 1 - |x| else 0 := by
    unfold tent
    split
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by linarith)
  refine ⟨by unfold tent; fun_prop, (definition_6_26 _).mpr ⟨1, zero_le_one,
    fun x hx => (h x).trans (if_neg hx.not_gt)⟩, h⟩

abbrev TentWithCompactSupport := p092_l25

def cutPower (k : ℕ) (x : ℝ) := max 0 x ^ (k + 1)

lemma cutPower_step (k : ℕ) (x : ℝ) :
    HasDerivAt (cutPower (k + 1)) (((k : ℝ) + 2) * cutPower k x) x := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ (k + 1 + 1))
      (((k : ℝ) + 2) * y ^ (k + 1)) y := by
    convert! (hasDerivAt_id' y).pow (k + 1 + 1) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
    ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [show cutPower k x = 0 by simp [cutPower, max_eq_left hx.le], mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [cutPower, max_eq_left ht.le]
  · rw [show cutPower k 0 = 0 by simp [cutPower], mul_zero]
    have hl : HasDerivWithinAt (cutPower (k + 1)) 0 (Iic 0) 0 :=
      (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun t ht => by simp [cutPower, max_eq_left (show t ≤ 0 from ht)]) (by simp)
    have he := hd 0
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero] at he
    have hr : HasDerivWithinAt (cutPower (k + 1)) 0 (Ici 0) 0 :=
      he.hasDerivWithinAt.congr_of_mem
        (fun t ht => by simp [cutPower, max_eq_right (show 0 ≤ t from ht)]) (by simp)
    simpa [Iic_union_Ici] using hl.union hr
  · rw [show cutPower k x = x ^ (k + 1) from by simp [cutPower, max_eq_right hx.le]]
    apply (hd x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [cutPower, max_eq_right ht.le]

lemma cutPower_smooth (k : ℕ) : ContDiff ℝ k (cutPower k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, contDiff_zero]; unfold cutPower; fun_prop
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (cutPower_step k x).differentiableAt, by simp, ?_⟩
    rw [show deriv (cutPower (k + 1)) = fun x => ((k : ℝ) + 2) * cutPower k x from
      funext fun x => (cutPower_step k x).deriv]
    exact contDiff_const.mul ih

theorem p092_l33 (k : ℕ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ k f ∧ HasCompactSupport f ∧ f 0 = 1 ∧
      ∀ x, f x = if |x| < 1 then (1 - x ^ 2) ^ (k + 1) else 0 := by
  have h (x : ℝ) : cutPower k (1 - x ^ 2) =
      if |x| < 1 then (1 - x ^ 2) ^ (k + 1) else 0 := by
    unfold cutPower
    split
    · rename_i hx
      rw [max_eq_right (by nlinarith [sq_abs x, abs_nonneg x])]
    · rename_i hx
      rw [max_eq_left (by nlinarith [sq_abs x])]
      simp
  exact ⟨fun x => cutPower k (1 - x ^ 2),
    (cutPower_smooth k).comp (contDiff_const.sub (contDiff_id.pow 2)),
    (definition_6_26 _).mpr ⟨1, zero_le_one, fun x hx => (h x).trans (if_neg hx.not_gt)⟩,
    by simp [cutPower], h⟩

abbrev CompactPiecewisePolynomials := p092_l33

def bump (x : ℝ) := Flat (1 - x ^ 2)

theorem example_6_27 : ContDiff ℝ ∞ bump ∧ HasCompactSupport bump ∧ 0 < bump 0 ∧
    ∀ x, bump x = if |x| < 1 then Real.exp (-1 / (1 - x ^ 2)) else 0 := by
  have h (x : ℝ) : bump x = if |x| < 1 then Real.exp (-1 / (1 - x ^ 2)) else 0 := by
    unfold bump Flat p090_l49 expNegInvGlue
    by_cases hx : |x| < 1
    · have hp : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      simp [hx, hp.not_ge, div_eq_mul_inv]
    · have hp : 1 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x]
      simp [hx, hp]
  exact ⟨proposition_6_23.1.comp (contDiff_const.sub (contDiff_id.pow 2)),
    (definition_6_26 _).mpr ⟨1, zero_le_one, fun x hx => (h x).trans (if_neg hx.not_gt)⟩,
    expNegInvGlue.pos_of_pos (by norm_num), h⟩

abbrev SmoothCompactBump := example_6_27

theorem p092_l47 {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ k, iteratedDeriv k f 0 = 0) ∧ f x = y := by
  let t := |x| / 2
  have ht : 0 < t := half_pos (abs_pos.mpr hx)
  let f := fun z : ℝ => (y / bump 0) * bump ((z - x) / t)
  have he : f =ᶠ[𝓝 0] 0 := by
    have hi : 1 < |((0 : ℝ) - x) / t| := by
      rw [abs_div, abs_of_pos ht, zero_sub, abs_neg, lt_div_iff₀ ht]
      unfold t
      linarith [abs_pos.mpr hx]
    have hc : Continuous (fun z => |(z - x) / t|) := by fun_prop
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds hi)] with z hz
    simp [f, example_6_27.2.2.2, hz.not_gt]
  refine ⟨f, contDiff_const.mul (example_6_27.1.comp (by fun_prop)), fun k => ?_, ?_⟩
  · rw [he.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  · simp [f, div_mul_cancel₀ _ example_6_27.2.2.1.ne']

abbrev SmoothJetLeavesOtherValuesFree := @p092_l47

theorem p093_l05_counterexample :
    AnalyticOnNhd ℝ (0 : ℝ → ℝ) univ ∧ HasCompactSupport (0 : ℝ → ℝ) :=
  ⟨analyticOnNhd_const, (definition_6_26 _).mpr ⟨0, le_rfl, fun _ _ => rfl⟩⟩

abbrev AnalyticCompactZero := p093_l05_counterexample

theorem p093_l05_corrected {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hc : HasCompactSupport f) : f = 0 := by
  obtain ⟨R, _, h⟩ := (definition_6_26 _).mp hc
  exact p093_l06 hf (lt_add_one R) fun x hx => h x (hx.1.le.trans (le_abs_self x))

abbrev OnlyZeroIsAnalyticCompact := @p093_l05_corrected

theorem p093_l07 : ¬ AnalyticOnNhd ℝ bump univ := by
  intro h
  exact example_6_27.2.2.1.ne' (congrFun (p093_l05_corrected h example_6_27.2.1) 0)

abbrev NonanalyticBump := p093_l07

end Hunter.AnIntroductionToRealAnalysis.Chapter06
