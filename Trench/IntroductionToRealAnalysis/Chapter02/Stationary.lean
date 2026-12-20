import Trench.IntroductionToRealAnalysis.Chapter02.ExtremalJets
import Trench.IntroductionToRealAnalysis.Chapter02.Expansions

/-! §§2.3, 2.5. Relative extrema, stationary phases and a cubic family. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology

def terrace (x : ℝ) :=
  if x ≤ -1/2 then 1 else if x ≤ 1/2 then |x| else sin (π*x/2)/√2

-- @90:3-25 RelativeExtremaOfTerrace
theorem example_2_3_5 :
    let D := Ioc (-1:ℝ) 4
    IsLocalMinOn terrace D 0 ∧ IsLocalMinOn terrace D 3 ∧
    IsLocalMaxOn terrace D 1 ∧ IsLocalMaxOn terrace D 4 ∧
    (∀ x ∈ Ioo (-1:ℝ) (-1/2), IsLocalMinOn terrace D x) ∧
    ∀ x ∈ Ioc (-1:ℝ) (-1/2), IsLocalMaxOn terrace D x := by
  intro D
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-1:ℝ)/2 < 0) (by norm_num : (0:ℝ) < 1/2))] with x hx
    norm_num [terrace,not_le.mpr (show -(1/2) < x by linarith [hx.1]),hx.2.le,abs_nonneg]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 3))]
      with x (hx : 1/2 < x)
    norm_num [terrace,not_le.mpr hx,not_le.mpr (show -(1/2) < x by linarith),
      show π*3/2 = π/2+π by ring,sin_add_pi]
    exact div_le_div_of_nonneg_right (neg_one_le_sin _) (by positivity)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
      with x (hx : 1/2 < x)
    norm_num [terrace,not_le.mpr hx,not_le.mpr (show -(1/2) < x by linarith)]
    simpa using div_le_div_of_nonneg_right (sin_le_one (π*x/2)) (sqrt_nonneg 2)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (3:ℝ) < 4))] with x hx (hy : 3 < x)
    have z := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
    have t := mul_lt_mul_of_pos_left hy pi_pos
    have l := sin_nonpos_of_nonpos_of_neg_pi_le
      (show π*x/2-2*π ≤ 0 by linarith) (by linarith [pi_pos])
    rw [sin_sub_two_pi] at l
    have q := div_nonpos_of_nonpos_of_nonneg l (sqrt_nonneg 2)
    norm_num [terrace,not_le.mpr (show -(1/2) < x by linarith),
      not_le.mpr (show 1/2 < x by linarith),show π*4/2 = 2*π by ring] at q ⊢
    exact q
  · intro x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y (hy : y < -1/2)
    simp [terrace,hx.2.le,hy.le]
  · intro x hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show x < 1/2 by linarith [hx.2]))] with y hy (hz : y < 1/2)
    simp only [terrace,hx.2,if_true,hz.le]
    split
    · exact le_rfl
    · exact abs_le.mpr ⟨hy.1.le,by linarith⟩

-- @112:16-20 CubicExponentialHigherSlopes
theorem p112_l16 (x : ℝ) :
    HasDerivAt (fun y => 3*y^2*exp (y^3)) ((6*x+9*x^4)*exp (x^3)) x ∧
    HasDerivAt (fun y => (6*y+9*y^4)*exp (y^3)) ((6+54*x^3+27*x^6)*exp (x^3)) x := by
  have t := example_2_5_4.1 x
  exact ⟨(((hasDerivAt_pow 2 x).const_mul 3).fun_mul t).congr_deriv (by norm_num; ring),
    ((((hasDerivAt_id' x).const_mul 6).fun_add
      ((hasDerivAt_pow 4 x).const_mul 9)).fun_mul t).congr_deriv (by norm_num; ring)⟩

-- @112:21-38 StationaryQuadraticPhase
theorem example_2_5_5 :
    let f := fun x : ℝ => sin (x^2)
    (∀ x, HasDerivAt f (2*x*cos (x^2)) x ∧
      HasDerivAt (deriv f) (2*cos (x^2)-4*x^2*sin (x^2)) x) ∧
    (∀ x, p090_l47 f x ↔ x = 0 ∨ ∃ k : ℕ, x^2 = π/2+k*π) ∧
    IsLocalMin f 0 ∧ ∀ (k : ℕ) (x : ℝ), x^2 = π/2+k*π →
      iteratedDeriv 2 f x = (-1:ℝ)^(k+1)*(4*k+2)*π ∧
      (Even k → IsLocalMax f x) ∧ (Odd k → IsLocalMin f x) := by
  intro f
  have u (x : ℝ) : HasDerivAt f (2*x*cos (x^2)) x :=
    (hasDerivAt_pow 2 x).sin.congr_deriv (by norm_num; ring)
  have v (x : ℝ) : HasDerivAt (deriv f) (2*cos (x^2)-4*x^2*sin (x^2)) x := by
    rw [show deriv f = fun y => 2*y*cos (y^2) from funext fun y => (u y).deriv]
    exact (((hasDerivAt_id' x).const_mul 2).fun_mul (hasDerivAt_pow 2 x).cos).congr_deriv
      (by norm_num; ring)
  refine ⟨fun x => ⟨u x,v x⟩,fun x => ?_,?_,fun k x hx => ?_⟩
  · have iff : p090_l47 f x ↔ 2*x*cos (x^2) = 0 :=
      ⟨(u x).unique,fun h => by have d := u x; rw [h] at d; exact d⟩
    rw [iff,mul_eq_zero,mul_eq_zero,cos_eq_zero_iff]
    simp only [OfNat.ofNat_ne_zero,false_or]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨k,h⟩
      have p : 0 ≤ k := by
        by_contra! t
        have m : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right m pi_pos.le,pi_pos,sq_nonneg x]
      exact ⟨k.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg p]; linarith⟩
    · rintro ⟨k,h⟩; exact ⟨k,by push_cast; linarith⟩
  · have c : ContinuousAt (fun y : ℝ => y^2) 0 := by fun_prop
    filter_upwards [c.eventually (gt_mem_nhds (show (0:ℝ)^2 < π by simpa using pi_pos))] with y hy
    simpa [f] using sin_nonneg_of_nonneg_of_le_pi (sq_nonneg y) hy.le
  · have r : f x = (-1:ℝ)^k := by simp [f,hx,sin_add_nat_mul_pi]
    refine ⟨?_,fun e => ?_,fun e => ?_⟩
    · rw [iteratedDeriv_succ,iteratedDeriv_one,(v x).deriv,hx,cos_add_nat_mul_pi,
        sin_add_nat_mul_pi,cos_pi_div_two,sin_pi_div_two,pow_succ]; ring
    · rw [e.neg_one_pow] at r
      exact Eventually.of_forall fun y => (sin_le_one (y^2)).trans_eq r.symm
    · rw [e.neg_one_pow] at r
      exact Eventually.of_forall fun y => r.le.trans (neg_one_le_sin (y^2))

def cubicFamily (b c d x : ℝ) := x^3/3+b*x^2/2+c*x+d

-- @120:3-9 CubicCriticalPointClassification
theorem exercise_2_5_15 (b c d : ℝ) :
    let f := cubicFamily b c d
    let D := b^2-4*c
    let l := (-b-√D)/2
    let r := (-b+√D)/2
    (∀ x, p090_l47 f x ↔ 0 ≤ D ∧ (x = l ∨ x = r)) ∧
    (0 < D → IsLocalMax f l ∧ IsLocalMin f r) ∧ (D = 0 → ¬ IsLocalExtr f (-b/2)) := by
  intro f D l r
  have diff (x : ℝ) : HasDerivAt f (x^2+b*x+c) x := by
    have h := (((((hasDerivAt_pow 3 x).div_const 3).fun_add
      (((hasDerivAt_pow 2 x).const_mul b).div_const 2)).fun_add
      ((hasDerivAt_id' x).const_mul c)).add_const d)
    exact h.congr_deriv (by norm_num; ring)
  have crit (x : ℝ) : p090_l47 f x ↔ (2*x+b)^2 = D := by
    have eq : p090_l47 f x ↔ x^2+b*x+c = 0 :=
      ⟨(diff x).unique,fun h => (diff x).congr_deriv h⟩
    rw [eq]; unfold D; constructor <;> intro <;> linarith
  have eq (x : ℝ) : p090_l47 f x ↔ 0 ≤ D ∧ (x = l ∨ x = r) := by
    rw [crit]
    by_cases h : 0 ≤ D
    · rw [and_iff_right h,← sq_sqrt h,sq_eq_sq_iff_eq_or_eq_neg]
      simp only [sqrt_sq (sqrt_nonneg _),l,r]
      constructor <;> rintro (p|p)
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
    · exact iff_of_false (fun p => h (p ▸ sq_nonneg _)) (fun t => h t.1)
  have fact (x : ℝ) (h : p090_l47 f x) (y : ℝ) :
      f y-f x = ((2*x+b)/2+(y-x)/3)*(y-x)^2 := by
    have q := (diff x).unique h
    unfold f cubicFamily
    linear_combination (y-x)*q
  refine ⟨eq,fun h => ?_,fun h => ?_⟩
  · have m := sqrt_pos.mpr h
    have t (x : ℝ) : ContinuousAt (fun y => (2*x+b)/2+(y-x)/3) x := by fun_prop
    constructor
    · filter_upwards [(t l).eventually (gt_mem_nhds
        (show (2*l+b)/2+(l-l)/3 < 0 by unfold l; linarith))] with y hy
      rw [← sub_nonpos,fact l ((eq l).mpr ⟨h.le,.inl rfl⟩)]
      exact mul_nonpos_of_nonpos_of_nonneg hy.le (sq_nonneg _)
    · filter_upwards [(t r).eventually (lt_mem_nhds
        (show 0 < (2*r+b)/2+(r-r)/3 by unfold r; linarith))] with y hy
      rw [← sub_nonneg,fact r ((eq r).mpr ⟨h.le,.inr rfl⟩)]
      exact mul_nonneg hy.le (sq_nonneg _)
  · apply crossOdd (n := 2) (u := fun _ => 1/3) (by decide) continuousAt_const (by norm_num)
    intro x
    rw [fact _ ((crit _).mpr (by rw [h]; ring))]
    ring

abbrev RelativeExtremaOfTerrace := @example_2_3_5
abbrev CubicExponentialHigherSlopes := @p112_l16
abbrev StationaryQuadraticPhase := @example_2_5_5
abbrev CubicCriticalPointClassification := @exercise_2_5_15

end
end Trench.IntroductionToRealAnalysis.Chapter02
