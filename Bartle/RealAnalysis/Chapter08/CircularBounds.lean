import Bartle.RealAnalysis.Chapter08.Oscillators
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Real Set Chapter07
variable {x : ℝ}

lemma integralCircle (x : ℝ) : J cos 0 x = sin x ∧ J sin 0 x = 1-cos x := by
  constructor
  · rw [primitive hasDerivAt_sin continuous_cos,sin_zero,sub_zero]
  have d (t) : HasDerivAt (fun u => -cos u) (sin t) t := by simpa [Pi.neg_def] using (hasDerivAt_cos t).neg
  rw [primitive d continuous_sin,cos_zero]; ring

theorem theorem_8_4_8_vii (h : 0 ≤ x) : -x ≤ sin x ∧ sin x ≤ x :=
  abs_le.mp (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg h))
abbrev SineBetweenLines := @theorem_8_4_8_vii

theorem p262_l30 (h : 0 ≤ x) : Oriented cos 0 x ∧ Oriented sin 0 x ∧
    J cos 0 x ∈ Icc (-x) x ∧ J sin 0 x = 1-cos x ∧ J sin 0 x ∈ Icc (-(x^2/2)) (x^2/2) := by
  refine ⟨orientedC continuous_cos _ _,orientedC continuous_sin _ _,by
    rw [(integralCircle x).1]; exact theorem_8_4_8_vii h,(integralCircle x).2,?_⟩
  have F : J id 0 x = x^2/2 := by
    have d (t : ℝ) : HasDerivAt (fun y => y^2/2) (id t) t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1 <;> first | rfl | (norm_num [id] <;> ring)
    rw [primitive d continuous_id]; norm_num
  have a := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h (continuous_id.neg.intervalIntegrable 0 x)
    (continuous_sin.intervalIntegrable 0 x) (fun t i => (theorem_8_4_8_vii i.1).1)
  have b := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h (continuous_sin.intervalIntegrable 0 x)
    (continuous_id.intervalIntegrable 0 x) (fun t i => (theorem_8_4_8_vii i.1).2)
  rw [← F]
  refine ⟨?_,b⟩
  change (∫ t in (0:ℝ)..x, -t) ≤ _ at a
  rw [intervalIntegral.integral_neg] at a
  exact a
abbrev CircularIntegralBounds := @p262_l30

theorem theorem_8_4_8_viii (h : 0 ≤ x) : 1-x^2/2 ≤ cos x ∧ cos x ≤ 1 := by
  obtain ⟨_,_,_,e,_,t⟩ := p262_l30 h
  exact ⟨by linarith,cos_le_one _⟩
abbrev CosineQuadraticBound := @theorem_8_4_8_viii

-- Integrate a cosine enclosure twice. The second integration reverses its orientation.
abbrev Upper (n : ℕ) := ∀ x : ℝ, 0 ≤ x → cos x ≤ Cn n x
abbrev Lower (n : ℕ) := ∀ x : ℝ, 0 ≤ x → Cn n x ≤ cos x

lemma upperStep {n : ℕ} (p : 1 ≤ n) (H : Upper n) :
    (∀ x : ℝ, 0 ≤ x → sin x ≤ Sn n x) ∧ Lower (n+1) := by
  have w (t : ℝ) (q : 0 ≤ t) : sin t ≤ Sn n t := by
    rw [← (integralCircle t).1,(p259_l15 p t).2.2.1]
    exact intervalIntegral.integral_mono_on q (continuous_cos.intervalIntegrable _ _)
      ((evenC (-1) n).intervalIntegrable _ _) (fun y i => H y i.1)
  refine ⟨w,fun t q => ?_⟩
  have a : J sin 0 t ≤ J (Sn n) 0 t := intervalIntegral.integral_mono_on q
    (continuous_sin.intervalIntegrable _ _) ((oddC (-1) n).intervalIntegrable _ _)
    (fun y i => w y i.1)
  rw [(p259_l15 p t).2.2.2]; linarith [(integralCircle t).2]

lemma lowerStep {n : ℕ} (p : 1 ≤ n) (H : Lower n) :
    (∀ x : ℝ, 0 ≤ x → Sn n x ≤ sin x) ∧ Upper (n+1) := by
  have w (t : ℝ) (q : 0 ≤ t) : Sn n t ≤ sin t := by
    rw [← (integralCircle t).1,(p259_l15 p t).2.2.1]
    exact intervalIntegral.integral_mono_on q ((evenC (-1) n).intervalIntegrable _ _)
      (continuous_cos.intervalIntegrable _ _) (fun y i => H y i.1)
  refine ⟨w,fun t q => ?_⟩
  have a : J (Sn n) 0 t ≤ J sin 0 t := intervalIntegral.integral_mono_on q
    ((oddC (-1) n).intervalIntegrable _ _) (continuous_sin.intervalIntegrable _ _)
    (fun y i => w y i.1)
  rw [(p259_l15 p t).2.2.2]; linarith [(integralCircle t).2]

lemma upperOdd (n : ℕ) : Upper (2*n+1) := by
  induction n with
  | zero =>
    intro t _
    change cos t ≤ Cn 1 t
    rw [(p259_l15 (n := 1) le_rfl t).1]; exact cos_le_one _
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    exact (lowerStep (by omega) (upperStep (by omega) ih).2).2

lemma lowerEven (n : ℕ) : Lower (2*n+2) := (upperStep (by omega) (upperOdd n)).2

theorem theorem_8_4_8_ix (h : 0 ≤ x) : x-x^3/6 ≤ sin x ∧ sin x ≤ x := by
  refine ⟨?_,(theorem_8_4_8_vii h).2⟩
  have v := (lowerStep (by decide) (lowerEven 0)).1 x h
  norm_num [Sn,OddSection,p259_l39,Finset.sum_range_succ,mon,Nat.factorial] at v
  linarith
abbrev SineCubicBound := @theorem_8_4_8_ix

theorem theorem_8_4_8_x (h : 0 ≤ x) : 1-x^2/2 ≤ cos x ∧ cos x ≤ 1-x^2/2+x^4/24 := by
  refine ⟨(theorem_8_4_8_viii h).1,?_⟩
  have v := upperOdd 1 x h
  norm_num [Cn,EvenSection,p259_l30,Finset.sum_range_succ,mon,Nat.factorial] at v
  linarith
abbrev CosineQuarticBound := @theorem_8_4_8_x

abbrev gammaRoot : ℝ := π/2
theorem p262_l51 : IsLeast {x : ℝ | 0 < x ∧ x^2-2 = 0} (√2) ∧
    IsLeast {x : ℝ | 0 < x ∧ x^4-12*x^2+24 = 0} (√(6-2*√3)) ∧
    √2 < gammaRoot ∧ gammaRoot < √(6-2*√3) ∧ √(6-2*√3) < √3 := by
  have a : (1.7:ℝ) < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : √3 < 1.74 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have c : 0 < 6-2*√3 := by linarith
  have d := sq_sqrt c.le
  have e := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨⟨⟨by positivity,by rw [sq_sqrt (by norm_num),sub_self]⟩,?_⟩,
    ⟨⟨by positivity,?_⟩,?_⟩,?_,?_,sqrt_lt_sqrt c.le (by linarith)⟩
  · rintro t ⟨p,h⟩; exact (sqrt_le_iff.mpr ⟨p.le,by linarith⟩)
  · nlinarith [sq_sqrt (show 0 ≤ (3:ℝ) by norm_num),congrArg (fun t : ℝ => t^2) d]
  · rintro t ⟨p,h⟩
    apply sqrt_le_iff.mpr
    refine ⟨p.le,?_⟩
    by_contra! u
    nlinarith [mul_pos (show 0 < 6-t^2-2*√3 by linarith)
      (show 0 < 6-t^2+2*√3 by linarith)]
  · exact (sqrt_lt' (show 0 < gammaRoot by unfold gammaRoot; positivity)).mpr
      (by unfold gammaRoot; nlinarith [pi_gt_three])
  exact (lt_sqrt (show 0 ≤ gammaRoot by unfold gammaRoot; positivity)).mpr
    (by unfold gammaRoot; nlinarith [pi_lt_d2,pi_pos])
abbrev FirstQuadraticAndQuarticRoots := @p262_l51

theorem lemma_8_4_9 : ∃ γ : ℝ, γ ∈ Ioo (√2) (√3) ∧
    IsLeast {x : ℝ | 0 < x ∧ cos x = 0} γ ∧ (∀ x ∈ Ico 0 γ, 0 < cos x) ∧
    IsLeast {x : ℝ | 0 < x ∧ sin x = 0} (2*γ) := by
  obtain ⟨_,_,a,b,c⟩ := p262_l51
  have h (t : ℝ) (i : t ∈ Ico 0 (π/2)) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,i.1],i.2⟩
  refine ⟨π/2,⟨a,b.trans c⟩,⟨⟨by positivity,cos_pi_div_two⟩,?_⟩,h,?_⟩
  · rintro t ⟨p,e⟩
    exact le_of_not_gt fun u => (h t ⟨p.le,u⟩).ne e.symm
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨⟨pi_pos,sin_pi⟩,fun t i => le_of_not_gt fun u =>
    (sin_pos_of_pos_of_lt_pi i.1 u).ne i.2.symm⟩
abbrev FirstCircularZeros := @lemma_8_4_9

theorem p263_l03 (x : ℝ) : sin (2*x) = 2*sin x*cos x ∧
    (IsLeast {t : ℝ | 0 < t ∧ sin t = 0} (2*x) → cos x = 0 ∧ x = gammaRoot) := by
  refine ⟨sin_two_mul _,fun l => ?_⟩
  have k : IsLeast {t : ℝ | 0 < t ∧ sin t = 0} π :=
    ⟨⟨pi_pos,sin_pi⟩,fun t i => le_of_not_gt fun u => (sin_pos_of_pos_of_lt_pi i.1 u).ne i.2.symm⟩
  have e : x = π/2 := by linarith [l.unique k]
  exact ⟨e.symm ▸ cos_pi_div_two,e⟩
abbrev DoubleAngleFirstZero := @p263_l03

abbrev definition_8_4_10 := Real.pi
abbrev CircularHalfPeriod := @definition_8_4_10

theorem p263_l08 (x : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ sin t = 0} x ↔ x = CircularHalfPeriod := by
  have l : IsLeast {t : ℝ | 0 < t ∧ sin t = 0} CircularHalfPeriod :=
    ⟨⟨pi_pos,sin_pi⟩,fun t i => le_of_not_gt fun u => (sin_pos_of_pos_of_lt_pi i.1 u).ne i.2.symm⟩
  exact ⟨fun h => h.unique l,by rintro rfl; exact l⟩
abbrev PiByLeastSineZero := @p263_l08

theorem p263_l10 : CircularHalfPeriod = 2*gammaRoot ∧ 2.828 < π ∧ π < 3.185 := by
  exact ⟨by unfold CircularHalfPeriod definition_8_4_10 gammaRoot; ring,
    by linarith [pi_gt_three],by linarith [pi_lt_d2]⟩
abbrev CoarsePiBounds := @p263_l10

theorem theorem_8_4_11_xi (x : ℝ) : cos (x+2*π) = cos x ∧ sin (x+2*π) = sin x :=
  ⟨cos_add_two_pi _,sin_add_two_pi _⟩
abbrev CircularFullPeriod := @theorem_8_4_11_xi
theorem theorem_8_4_11_xii (x : ℝ) : sin x = cos (π/2-x) ∧ sin x = -cos (x+π/2) ∧
    cos x = sin (π/2-x) ∧ cos x = sin (x+π/2) :=
  ⟨(cos_pi_div_two_sub _).symm,by rw [cos_add_pi_div_two,neg_neg],
    (sin_pi_div_two_sub _).symm,(sin_add_pi_div_two _).symm⟩
abbrev CircularQuarterShifts := @theorem_8_4_11_xii

theorem p263_l21 (x : ℝ) : cos (2*x) = cos x^2-sin x^2 ∧
    sin (2*π) = 0 ∧ cos (2*π) = 1 ∧ cos (π/2) = 0 ∧ sin (π/2) = 1 :=
  ⟨cos_two_mul' _,sin_two_pi,cos_two_pi,cos_pi_div_two,sin_pi_div_two⟩
abbrev AxialCircleValues := @p263_l21

end
end Bartle.RealAnalysis.Chapter08
