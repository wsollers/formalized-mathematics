import Bartle.RealAnalysis.Chapter04.Radii
import Bartle.RealAnalysis.Chapter04.Oscillation
import Mathlib.Order.Interval.Set.OrdConnected

/-! §4.1 exercises. Rational functions exclude actual poles even when the pole is remote. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Chapter03
variable {A : Set ℝ} {a c x L : ℝ} {f : ℝ → ℝ}

theorem exercise_4_1_3 (_hc : Accum A c) :
    Has A c f L ↔ Has A c (fun x => |f x-L|) 0 := by
  simp only [radius,sub_zero,abs_abs]

theorem exercise_4_1_4 : Has univ c f L ↔ Has univ 0 (fun x => f (x+c)) L := by
  rw [radius,radius]
  constructor
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    exact ⟨δ,hd,fun x _ hn e => H (x+c) (mem_univ _) (by simpa using hn) (by simpa using e)⟩
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    exact ⟨δ,hd,fun x _ hn e => by
      simpa using H (x-c) (mem_univ _) (sub_ne_zero.mpr hn) (by simpa using e)⟩

theorem hint_4_1_9_a (h : |x-2| < 1/2) :
    |1/(1-x)+1| = |(x-2)/(x-1)| ∧ |1/(1-x)+1| ≤ 2*|x-2| := by
  have p : 1/2 < x-1 := by linarith [(abs_lt.mp h).1]
  have q : 0 < x-1 := by linarith
  have E : 1/(1-x)+1 = (x-2)/(x-1) := by
    rw [show 1-x = -(x-1) by ring]
    field_simp
    ring
  rw [E,abs_div,abs_of_pos q]
  exact ⟨rfl,(div_le_iff₀ q).mpr (by nlinarith [abs_nonneg (x-2)])⟩

theorem exercise_4_1_9_a : Has {1}ᶜ 2 (fun x => 1/(1-x)) (-1) := by
  apply localBound (by norm_num : (0:ℝ) < 1/2) (K := 2) (by norm_num)
  intro x _ _ h
  simpa using (hint_4_1_9_a h).2

theorem offPoint {b : ℝ} (h : c ≠ b) : Accum {b}ᶜ c := by
  apply definition_4_1_1.mpr
  intro δ hd
  have d := abs_pos.mpr (sub_ne_zero.mpr h.symm)
  obtain ⟨x,_,hn,hx⟩ := definition_4_1_1.mp (fullAccum c) _ (lt_min hd d)
  refine ⟨x,?_,hn,(lt_min_iff.mp hx).1⟩
  change x ≠ b
  rintro rfl
  exact (lt_irrefl _) (lt_min_iff.mp hx).2

theorem exercise_4_1_9_b : Has {(-1)}ᶜ 1 (fun x => x/(1+x)) (1/2) := by
  apply (theorem_4_1_8 (offPoint (by norm_num : (1:ℝ) ≠ -1))).mpr
  intro u hu
  simpa [Lim,Function.comp_def,Pi.div_def,one_add_one_eq_two] using hu.1.div (hu.1.const_add 1) (by norm_num)

theorem hint_4_1_9_c (h : x ≠ 0) : |x^2/|x|-0| = |x| := by
  have e := abs_pos.mpr h
  rw [sub_zero,← sq_abs x,sq,mul_div_cancel_right₀ _ e.ne',abs_abs]

theorem exercise_4_1_9_c : Has {0}ᶜ 0 (fun x => x^2/|x|) 0 := by
  refine radius.mpr fun ε he => ⟨ε,he,fun x _ hn e => ?_⟩
  rwa [hint_4_1_9_c hn,← sub_zero x]

theorem exercise_4_1_9_d : Has {(-1)}ᶜ 1 (fun x => (x^2-x+1)/(x+1)) (1/2) := by
  apply (theorem_4_1_8 (offPoint (by norm_num : (1:ℝ) ≠ -1))).mpr
  intro u hu
  simpa [Lim,Function.comp_def,Pi.div_def,one_add_one_eq_two] using
    (((hu.1.pow 2).sub hu.1).add_const 1).div (hu.1.add_const 1) (by norm_num)

theorem hint_4_1_10_a_counterexample :
    |(2:ℝ)-2| < 1 ∧ ¬ |(2:ℝ)^2+4*2-12| < 9*|2-2| := by norm_num

theorem hint_4_1_10_a_corrected (h : |x-2| < 1) :
    |x^2+4*x-12| = |x+6| * |x-2| ∧ |x^2+4*x-12| ≤ 9*|x-2| := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  rw [show x^2+4*x-12 = (x+6)*(x-2) by ring,abs_mul]
  exact ⟨rfl,mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)⟩

theorem exercise_4_1_10_a : Has univ 2 (fun x => x^2+4*x) 12 :=
  localBound zero_lt_one (K := 9) (by norm_num) fun _ _ _ h => (hint_4_1_10_a_corrected h).2

theorem hint_4_1_10_b_counterexample : let x : ℝ := -1;
    |x+1| < 1/4 ∧ |(x+5)/(3*x+2)-4| ≠ 7*|x+1|/|2*x+3| ∧
    ¬ 7*|x+1|/|2*x+3| < 14*|x+1| := by norm_num

theorem hint_4_1_10_b_corrected (h : |x+1| < 1/4) :
    |(x+5)/(2*x+3)-4| = 7*|x+1|/|2*x+3| ∧ |(x+5)/(2*x+3)-4| ≤ 14*|x+1| := by
  have p : 1/2 < 2*x+3 := by linarith [(abs_lt.mp h).1]
  have q : 0 < 2*x+3 := by linarith
  have e : (x+5)/(2*x+3)-4 = -7*(x+1)/(2*x+3) := by rw [eq_div_iff q.ne',sub_mul,div_mul_cancel₀ _ q.ne']; ring
  rw [e,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 7),abs_of_pos q]
  exact ⟨rfl,(div_le_iff₀ q).mpr (by nlinarith [abs_nonneg (x+1)])⟩

theorem exercise_4_1_10_b : Has {x | 2*x+3 ≠ 0} (-1) (fun x => (x+5)/(2*x+3)) 4 := by
  apply localBound (by norm_num : (0:ℝ) < 1/4) (K := 14) (by norm_num)
  intro x _ _ h
  rw [sub_neg_eq_add] at h ⊢
  exact (hint_4_1_10_b_corrected h).2

theorem exercise_4_1_12 (h : Has univ 0 f L) (ha : 0 < a) :
    Has univ 0 (fun x => f (a*x)) L := by
  apply radius.mpr
  intro ε he
  obtain ⟨δ,hd,H⟩ := radius.mp h ε he
  refine ⟨δ/a,div_pos hd ha,fun x _ hn e => H _ (mem_univ _) (mul_ne_zero ha.ne' hn) ?_⟩
  rw [sub_zero,abs_mul,abs_of_pos ha,mul_comm]
  rw [sub_zero] at e
  exact (lt_div_iff₀ ha).mp e

theorem exercise_4_1_13_a (h : Has univ c (fun x => (f x)^2) 0) : Has univ c f 0 := by
  apply (exercise_4_1_3 (fullAccum c)).mpr
  simpa [Real.sqrt_sq_eq_abs] using h.sqrt

theorem hint_4_1_13_b : Has univ 0 (fun x => (Real.sign x)^2) 1 := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [inputs univ 0] with x hx
  rcases hx.2.lt_or_gt with l|r
  · rw [Real.sign_of_neg l]; norm_num
  · rw [Real.sign_of_pos r]; norm_num

theorem exercise_4_1_13_b : ∃ (f : ℝ → ℝ) (c L : ℝ), L ≠ 0 ∧
    Has univ c (fun x => (f x)^2) L ∧ NoLimit univ c f :=
  ⟨Real.sign,0,1,one_ne_zero,hint_4_1_13_b,example_4_1_10_b⟩

open scoped Classical in
def rationalPart (x : ℝ) := if Irrational x then (0:ℝ) else x

theorem hint_4_1_14_a (x : ℝ) : |rationalPart x-0| ≤ |x| := by
  unfold rationalPart
  split <;> simp

theorem exercise_4_1_14_a : Has univ 0 rationalPart 0 :=
  radius.mpr fun ε he => ⟨ε,he,fun x _ _ h => (hint_4_1_14_a x).trans_lt (by simpa using h)⟩

theorem hint_4_1_14_b (c : ℝ) : ∃ u v, PathTo univ c u ∧ PathTo univ c v ∧
    (∀ n ≥ 1, ¬ Irrational (u n) ∧ Irrational (v n)) ∧
    Lim (rationalPart ∘ u) c ∧ Lim (rationalPart ∘ v) 0 := by
  obtain ⟨u,hu,p⟩ := choosePath (A := univ) (c := c) (P := fun x => ¬ Irrational x) (by
    intro δ hd
    obtain ⟨q,hq,hq'⟩ := Chapter02.theorem_2_4_8 c (c+δ) (by linarith)
    exact ⟨q,mem_univ _,hq.ne',abs_lt.mpr ⟨by linarith,by linarith⟩,
      fun h => h ⟨q,rfl⟩⟩)
  obtain ⟨v,hv,q⟩ := choosePath (A := univ) (c := c) (P := Irrational) (by
    intro δ hd
    obtain ⟨x,hx,l,r⟩ := Chapter02.corollary_2_4_9 c (c+δ) (by linarith)
    exact ⟨x,mem_univ _,l.ne',abs_lt.mpr ⟨by linarith,by linarith⟩,hx⟩)
  refine ⟨u,v,hu,hv,fun n hn => ⟨(p n hn).2,(q n hn).2⟩,hu.1.congr' ?_,constImage ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp [rationalPart,(p n hn).2]
  · intro n hn
    simp [rationalPart,(q n hn).2]

theorem exercise_4_1_14_b (h : c ≠ 0) : NoLimit univ c rationalPart := by
  obtain ⟨u,v,hu,hv,_,p,q⟩ := hint_4_1_14_b c
  exact p115_l24 hu hv p q h

theorem p377_l33 (h : c ≠ 0) :
    (¬ Irrational c → rationalPart c = c ∧ rationalPart c ≠ 0) ∧
    (Irrational c → rationalPart c = 0 ∧ rationalPart c ≠ c) := by
  constructor <;> intro e <;> simp [rationalPart,e,h,Ne.symm h]

theorem localApproach (h : A ∈ 𝓝 c) : approach A c = 𝓝[≠] c :=
  nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds h)

theorem exercise_4_1_15 (_i : OrdConnected A) (o : IsOpen A) (h : c ∈ A) :
    Has A c f L ↔ Has univ c f L := by
  simp only [Has,p110_l46,localApproach (o.mem_nhds h),localApproach (A := univ) univ_mem]

theorem exercise_4_1_16 (_i : OrdConnected A) (_s : IsClosed A) (_h : c ∈ A)
    (t : Has univ c f L) : Has A c f L :=
  t.mono_left (narrow (subset_univ A))

theorem hint_4_1_16 : Has (Icc 0 1) 0 Real.sign 1 := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [inputs (Icc 0 1) 0] with x hx
  exact Real.sign_of_pos (lt_of_le_of_ne hx.1.1 hx.2.symm)

theorem exercise_4_1_16_converse :
    Accum (Icc 0 1) 0 ∧ Has (Icc 0 1) 0 Real.sign 1 ∧ NoLimit univ 0 Real.sign :=
  ⟨accumMono (example_4_1_3_a.1 0 (by simp)) Ioo_subset_Icc_self,hint_4_1_16,example_4_1_10_b⟩

abbrev AbsoluteErrorTest := @exercise_4_1_3
abbrev TranslateToZero := @exercise_4_1_4
abbrev PoleAtOneEstimate := @hint_4_1_9_a
abbrev PoleAtOneLimit := @exercise_4_1_9_a
abbrev FirstHalfLimit := @exercise_4_1_9_b
abbrev CancelAbsoluteValue := @hint_4_1_9_c
abbrev AbsoluteDenominatorLimit := @exercise_4_1_9_c
abbrev QuadraticHalfLimit := @exercise_4_1_9_d
abbrev StrictBoundAtTwoFails := @hint_4_1_10_a_counterexample
abbrev QuadraticNineBound := @hint_4_1_10_a_corrected
abbrev QuadraticAtTwo := @exercise_4_1_10_a
abbrev SwappedCoefficientsFail := @hint_4_1_10_b_counterexample
abbrev QuotientFourteenBound := @hint_4_1_10_b_corrected
abbrev QuotientAtNegativeOne := @exercise_4_1_10_b
abbrev PositiveRescaling := @exercise_4_1_12
abbrev SquareVanishing := @exercise_4_1_13_a
abbrev SignSquareLimit := @hint_4_1_13_b
abbrev SquareConvergesSignDoesNot := @exercise_4_1_13_b
abbrev RationalPartBound := @hint_4_1_14_a
abbrev RationalPartAtZero := @exercise_4_1_14_a
abbrev OppositeDensityPaths := @hint_4_1_14_b
abbrev CenterAndOppositeTrace := @p377_l33
abbrev RationalPartOffZero := @exercise_4_1_14_b
abbrev OpenIntervalRestriction := @exercise_4_1_15
abbrev ClosedIntervalRestriction := @exercise_4_1_16
abbrev RestrictedSign := @hint_4_1_16
abbrev EndpointCounterexample := @exercise_4_1_16_converse

end
end Bartle.RealAnalysis.Chapter04
