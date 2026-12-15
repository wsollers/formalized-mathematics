import Bartle.RealAnalysis.Chapter10.Multiplier
import Bartle.RealAnalysis.Chapter10.Absolute
import Bartle.RealAnalysis.Chapter08.IntegralLimits

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology
open scoped Classical

/-- Squaring the argument restores differentiability at zero but preserves the lobe heights. -/
def smoothAtZero (x : ℝ) := wave (x^2)
def fastSpeed (x : ℝ) := speed (x^2)*(2*x)

theorem fastD (x : ℝ) : HasDerivAt smoothAtZero (fastSpeed x) x := by
  by_cases i : x = 0
  · subst x; apply HasDerivAt.of_isLittleO; apply Asymptotics.IsLittleO.of_bound
    intro e p; filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with x h
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
    simp [smoothAtZero,wave,fastSpeed,abs_mul,abs_pow]; nlinarith [abs_nonneg x,
      mul_le_mul_of_nonneg_left (abs_cos_le_one (π/x^2)) (sq_nonneg x),mul_le_mul_of_nonneg_right h.le (abs_nonneg x),sq_abs x]
  unfold smoothAtZero; simpa [fastSpeed,Function.comp_def] using (waveD (show x^2 ≠ 0 from pow_ne_zero 2 i)).comp (h := fun t : ℝ => t^2) x (hasDerivAt_pow 2 x)

theorem p286_l40 : (∀ x, HasDerivAt smoothAtZero (fastSpeed x) x) ∧ HasG fastSpeed 0 1 (-1) ∧ ¬ Leb fastSpeed 0 1 := by
  have C : Continuous smoothAtZero := continuous_iff_continuousAt.mpr fun x => (fastD x).continuousAt
  refine ⟨fastD,by simpa [smoothAtZero,wave] using interiorFTC (f := fastSpeed) zero_lt_one C.continuousOn (fun x _ => fastD x),?_⟩
  rintro ⟨_,H⟩
  have O (n : ℕ) : 0 < √(right (n+1)) ∧ √(right (n+1)) < √(left n) ∧ √(left n) < √(right n) ∧ √(right n) ≤ 1 := by
    obtain ⟨a,b,c,d⟩ := bounds n
    exact ⟨sqrt_pos.mpr a,sqrt_lt_sqrt a.le b,sqrt_lt_sqrt (a.trans b).le c,sqrt_le_one.mpr d⟩
  apply harmonicBarrier (u := fun n => √(left n)) (v := fun n => √(right n)) H (fun _ _ => abs_nonneg _) O
  intro n; obtain ⟨a,b,c,d⟩ := O n; obtain ⟨i,j,k,_⟩ := bounds n
  have W := interiorFTC (f := fastSpeed) c C.continuousOn fun x _ => fastD x
  have K := absBound c.le ⟨_,W⟩ (H.subinterval (a.trans b).le c.le d) (fun _ _ => le_rfl)
  simpa [W.val c.le,smoothAtZero,sq_sqrt (i.trans j).le,sq_sqrt ((i.trans j).trans k).le,
    (hint_10_1_19_b n).1,(hint_10_1_19_b n).2,abs_mul,abs_pow,abs_of_pos ((i.trans j).trans k)] using K

theorem p286_l24 : (∀ x, HasDerivAt smoothAtZero (fastSpeed x) x) ∧ ¬ R fastSpeed 0 1 :=
  ⟨fastD,fun h => p286_l40.2.2 (exercise_10_2_8 zero_lt_one h)⟩

theorem p286_l30 : ∃ u : ℕ → ℝ → ℝ, (∀ n, HasR (u n) 0 1 0) ∧
    Chapter08.Pointwise u dirichlet (Icc 0 1) ∧ ¬ R dirichlet 0 1 := by
  obtain ⟨q,H⟩ := (countable_range (fun t : ℚ => (t:ℝ))).exists_eq_range (by exact ⟨0,0,by simp⟩)
  let r n := q (n-1)
  have E (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : (∃ k ≥ 1, r k = x) ↔ ¬ Irrational x := by
    rw [show (¬ Irrational x) ↔ x ∈ range (fun t : ℚ => (t:ℝ)) from not_not,H]
    exact ⟨fun ⟨k,_,w⟩ => ⟨k-1,w⟩,fun ⟨n,i⟩ => ⟨n+1,by omega,by simpa [r] using i⟩⟩
  obtain ⟨A,_,T,W⟩ := Chapter08.exercise_8_2_16 r E
  exact ⟨fun n => elementary (r '' Icc 1 (n+1)),fun n => A _ (by omega),
    fun x i => (T x i).comp (tendsto_add_atTop_nat 1),W⟩

/-- With k starting at one, twice the radius times the denominator costs e / 2^k.
Even if there are two panels, both together fit inside that same window. -/
theorem hint_10_1_10 (e : ℝ) (p : 0 < e) (q : ℚ) (h : q ≠ 0) (k : ℕ) (u v : ℝ)
    (i : (q:ℝ)-e/(q.den*2^(k+2)) ≤ u) (j : v ≤ (q:ℝ)+e/(q.den*2^(k+2))) :
    denominators q*(v-u) ≤ e/2^(k+1) := by
  have K : (0:ℝ)<q.den := by exact_mod_cast q.den_pos
  rw [denominators,if_neg (by exact_mod_cast h),denCast]
  have T := mul_le_mul_of_nonneg_left (sub_le_sub j i) K.le
  convert! T using 1 <;> field_simp <;> ring

theorem hint_10_1_22 {x : ℝ} (p : 0 < x) : soft x = 2*x*|cos (π/x)| + π*sin (π/x)*sign (cos (π/x)) := by
  rw [soft,cusp,wave,speed,if_neg p.ne',abs_mul,abs_of_pos p,sign_mul_pos_left p]
  rcases lt_trichotomy (cos (π/x)) 0 with h|h|h
  · rw [abs_of_neg h,sign_of_neg h]; field_simp; ring
  · simp [h]
  rw [abs_of_pos h,sign_of_pos h]; field_simp; ring

abbrev DerivativeOutsideOrdinary := @p286_l24
abbrev OrdinaryLimitsEscape := @p286_l30
abbrev DerivativeOutsideAbsolute := @p286_l40
abbrev DenominatorWindowCharge := @hint_10_1_10
abbrev SoftenedCuspFormula := @hint_10_1_22

end
end Bartle.RealAnalysis.Chapter10
