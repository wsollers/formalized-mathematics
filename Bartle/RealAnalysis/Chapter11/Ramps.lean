import Bartle.RealAnalysis.Chapter11.FunctionMetrics
import Bartle.RealAnalysis.Chapter11.PlaneLimits

/-! Example 11.4.8(c). Pointwise discontinuity alone cannot rule out an area limit.
On fixed intervals where the tail is constant, such a limit must agree everywhere. -/
namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter03 Chapter07 Chapter08 MeasureTheory

abbrev mid : ℝ := 1/2
abbrev foot (n : ℕ) : ℝ := mid + 1/(n:ℝ)

def ramp (n : ℕ) : UnitCurve :=
  ⟨fun x => max 0 (min 1 (1+(n:ℝ)/2-n*(x:ℝ))),by fun_prop⟩

def jump (x : ℝ) : ℝ := if x ≤ mid then 1 else 0

lemma footBounds {n : ℕ} (h : 3 ≤ n) : mid < foot n ∧ foot n < 1 := by
  have p : (3:ℝ) ≤ n := by exact_mod_cast h
  have q : (0:ℝ) < n := by linarith
  have u : (1:ℝ)/n < 1/2 := (div_lt_iff₀ q).mpr (by linarith)
  exact ⟨lt_add_of_pos_right _ (by positivity),by unfold foot mid; linarith⟩

lemma footAnti {n m : ℕ} (h : 3 ≤ n) (i : n ≤ m) : foot m ≤ foot n :=
  add_le_add le_rfl (one_div_le_one_div_of_le
    (by exact_mod_cast (show 0 < n by omega)) (Nat.cast_le.mpr i))

lemma footLimit : Lim foot mid := by
  simpa only [add_zero] using example_3_1_6_a.const_add mid

lemma rampAt {x : ℝ} (hx : x ∈ seg) (n : ℕ) :
    extendCurve (ramp n) x = max 0 (min 1 (1+(n:ℝ)/2-n*x)) := by
  rw [extendOn _ hx] <;> rfl

lemma rampLeft {x : ℝ} (hx : x ∈ seg) (i : x ≤ mid) (n : ℕ) :
    extendCurve (ramp n) x = 1 := by
  rw [rampAt hx,min_eq_left (by unfold mid at i; nlinarith [Nat.cast_nonneg (α := ℝ) n]),
    max_eq_right zero_le_one]

lemma rampRight {x : ℝ} {n : ℕ} (h : 3 ≤ n) (hx : x ∈ seg) (i : foot n ≤ x) :
    extendCurve (ramp n) x = 0 := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have q := (div_le_iff₀ p).mp (show (1:ℝ)/n ≤ x-1/2 by unfold foot mid at i; linarith)
  rw [rampAt hx,max_eq_left ((min_le_right _ _).trans (by nlinarith))]

theorem figure_11_4_1 {n : ℕ} (h : 3 ≤ n) :
    mid < foot n ∧ foot n < 1 ∧
    (∀ x ∈ Icc 0 mid, extendCurve (ramp n) x = 1) ∧
    (∀ x ∈ Ioc mid (foot n), extendCurve (ramp n) x = 1+(n:ℝ)/2-n*x) ∧
    (∀ x ∈ Ioc (foot n) 1, extendCurve (ramp n) x = 0) ∧
    extendCurve (ramp n) (foot n) = 0 := by
  obtain ⟨l,r⟩ := footBounds h
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have m : 0 < mid := by norm_num [mid]
  refine ⟨l,r,fun x hx => rampLeft ⟨hx.1,hx.2.trans (l.trans r).le⟩ hx.2 n,?_,
    fun x hx => rampRight h ⟨le_of_lt ((m.trans l).trans hx.1),hx.2⟩ hx.1.le,
    rampRight h ⟨(m.trans l).le,r.le⟩ le_rfl⟩
  intro x hx
  have a : 1+(n:ℝ)/2-n*x ≤ 1 := by nlinarith [show 1/2 < x from hx.1]
  have b := (le_div_iff₀ p).mp
    (show x-1/2 ≤ 1/(n:ℝ) by have := hx.2; unfold foot mid at this; linarith)
  rw [rampAt ⟨(m.trans hx.1).le,hx.2.trans r.le⟩,min_eq_right a,max_eq_right (by nlinarith)]

theorem p343_l10 : Pointwise (fun n => extendCurve (ramp n)) jump seg := by
  intro x hx
  change Tendsto (fun n => extendCurve (ramp n) x) atTop (𝓝 (jump x))
  apply tendsto_const_nhds.congr'
  by_cases i : x ≤ mid
  · exact Eventually.of_forall fun n => by dsimp only; rw [rampLeft hx i n]; exact if_pos i
  filter_upwards [eventually_ge_atTop 3,footLimit.eventually (gt_mem_nhds (lt_of_not_ge i))]
    with n hn kn
  simp only [jump,if_neg i,rampRight hn hx (le_of_lt kn)]

lemma footMem {n : ℕ} (h : 3 ≤ n) : foot n ∈ seg :=
  ⟨(show 0 ≤ mid by norm_num [mid]).trans (footBounds h).1.le,(footBounds h).2.le⟩

theorem p343_l11 : ¬ ContinuousOn jump seg := by
  intro h
  have t := (h mid (by norm_num [mid,seg])).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨footLimit,(eventually_ge_atTop 3).mono fun _ i => footMem i⟩)
  have z : Lim (jump ∘ foot) 0 := tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 3).mono fun n i => by change 0 = jump (foot n); exact (if_neg (not_le.mpr (footBounds i).1)).symm
  simpa [jump] using tendsto_nhds_unique t z

lemma restrictZero {f : ℝ → ℝ} {a b : ℝ} (l : a ≤ b) (h : ∀ x ∈ Icc a b, f x = 0) :
    J f a b = 0 := by
  have e : EqOn f (fun _ => 0) (uIcc a b) := by rw [uIcc_of_le l]; exact fun x hx => h x hx
  simpa [J] using (intervalIntegral.integral_congr (μ := volume) e)

lemma rampArea {N n m : ℕ} (l : 3 ≤ N) (i : N ≤ n) (j : N ≤ m) :
    areaDist (ramp n) (ramp m) ≤ 1/(N:ℝ) := by
  let f := deviation (ramp n) (ramp m)
  have I (a b : ℝ) : IntervalIntegrable f volume a b := devInt _ _ a b
  have d : 0 ≤ mid := by norm_num [mid]
  obtain ⟨p,q⟩ := footBounds l
  have z : J f 0 mid = 0 := by
    apply restrictZero d
    intro x hx
    have hx' : x ∈ seg := ⟨hx.1,hx.2.trans (p.trans q).le⟩
    simp [f,deviation,rampLeft hx' hx.2]
  have w : J f (foot N) 1 = 0 := by
    apply restrictZero q.le
    intro x hx
    have hx' : x ∈ seg := ⟨(footMem l).1.trans hx.1,hx.2⟩
    simp [f,deviation,rampRight (l.trans i) hx' ((footAnti l i).trans hx.1),
      rampRight (l.trans j) hx' ((footAnti l j).trans hx.1)]
  have upper (k : ℕ) (x : ℝ) (hx : x ∈ seg) : extendCurve (ramp k) x ∈ Icc (0:ℝ) 1 := by
    rw [rampAt hx]
    exact ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have b : J f mid (foot N) ≤ J (fun _ => 1) mid (foot N) := by
    apply intervalIntegral.integral_mono_on p.le (I ..) intervalIntegrable_const
    intro x hx
    have a : x ∈ seg := ⟨d.trans hx.1,hx.2.trans q.le⟩
    exact abs_le.mpr ⟨by linarith [(upper n x a).1,(upper m x a).2],
      by linarith [(upper n x a).2,(upper m x a).1]⟩
  change J f 0 1 ≤ _
  unfold J at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 (foot N)) (I _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (I 0 mid) (I _ (foot N)),z,w]
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,foot] at b
  linarith

theorem p343_l03 : CauchyIn areaDist ramp := by
  intro e p
  obtain ⟨K,_,r⟩ := definition_3_1_3.mp example_3_1_6_a e p
  refine ⟨max K 3,by omega,fun n i m j => (rampArea (by omega : 3 ≤ max K 3) i j).trans_lt ?_⟩
  have a := r (max K 3) (by omega)
  rw [sub_zero,abs_of_nonneg (by positivity)] at a
  exact a

lemma flatTail {g : UnitCurve} (t : ConvergesIn areaDist ramp g) {a b c : ℝ}
    (l : 0 ≤ a) (p : a < b) (r : b ≤ 1)
    (k : ∀ᶠ n in atTop, ∀ x ∈ Icc a b, extendCurve (ramp n) x = c) :
    ∀ x ∈ Icc a b, extendCurve g x = c := by
  have T := (p341_l43 example_11_4_2_e ramp g).mp t
  let f (x : ℝ) := |c-extendCurve g x|
  have z : J f a b = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds T ?_)
      (intervalIntegral.integral_nonneg p.le fun _ _ => abs_nonneg _)
    filter_upwards [k] with n hn
    have e : EqOn f (deviation (ramp n) g) (uIcc a b) := by
      rw [uIcc_of_le p.le]
      intro x hx; simp only [f,deviation,hn x hx]
    unfold J
    rw [intervalIntegral.integral_congr e]
    exact intervalIntegral.integral_mono_interval l p.le r
      (Eventually.of_forall fun _ => abs_nonneg _) (devInt _ _ _ _)
  have v := exercise_7_2_8 p
    (continuous_const.sub (extendsContinuously g)).abs.continuousOn (fun _ _ => abs_nonneg _) z
  exact fun x hx => (sub_eq_zero.mp (abs_eq_zero.mp (v x hx))).symm

theorem p343_l12 : ¬ ∃ g, ConvergesIn areaDist ramp g := by
  rintro ⟨g,t⟩
  have l : 0 < mid := by norm_num [mid]
  have r : mid < 1 := by norm_num [mid]
  have a : extendCurve g mid = 1 :=
    flatTail t le_rfl l r.le (Eventually.of_forall fun n x hx =>
      rampLeft ⟨hx.1,hx.2.trans r.le⟩ hx.2 n) _ (right_mem_Icc.mpr l.le)
  have b : Lim (extendCurve g ∘ foot) 0 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    have p := (footBounds hn).2
    exact (flatTail t (footMem hn).1 p le_rfl ((eventually_ge_atTop n).mono fun m i x hx =>
      rampRight (hn.trans i) ⟨(footMem hn).1.trans hx.1,hx.2⟩ ((footAnti hn i).trans hx.1))
      _ (left_mem_Icc.mpr p.le)).symm
  have h := tendsto_nhds_unique ((extendsContinuously g).continuousAt.tendsto.comp footLimit) b
  exact one_ne_zero (a.symm.trans h)

theorem example_11_4_8_c : ¬ CompleteIn areaDist := fun h => p343_l12 (h ramp p343_l03)

abbrev RampGraph := @figure_11_4_1
abbrev RampPointwiseJump := @p343_l10
abbrev StepLimitDiscontinuous := @p343_l11
abbrev NarrowStripCauchy := @p343_l03
abbrev NoContinuousAreaLimit := @p343_l12
abbrev AreaMetricIncomplete := @example_11_4_8_c

end
end Bartle.RealAnalysis.Chapter11
