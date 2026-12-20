import Trench.IntroductionToRealAnalysis.Chapter05.Tables
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real Asymptotics
open scoped Topology RealInnerProductSpace
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {n : ℕ}

theorem quadError {x : E n} {f : E n → ℝ} (m : Fin n → ℝ) (C : ℝ) (p : 0 < C)
    (b : ∀ v, |f (x+v)-f x-p335_l10 m v| ≤ C*‖v‖^2) :
    HasFDerivAt f (p335_l10 m) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε e
  filter_upwards [ball_mem_nhds (0:E n) (div_pos e p)] with v hv
  rw [mem_ball,dist_zero_right,lt_div_iff₀ p] at hv
  rw [Real.norm_eq_abs]
  exact (b v).trans (by nlinarith [mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)])

private theorem entry (v : E n) (i : Fin n) : v i^2 ≤ ‖v‖^2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (boundCoord v i) 2

def model (x : E 2) := x 0^2+2*x 0*x 1

theorem example_5_3_5 (x : E 2) :
    HasFDerivAt model (p335_l10 ![2*(x 0+x 1),2*x 0]) x := by
  apply quadError _ 2 (by norm_num)
  intro v; simp [model,Fin.sum_univ_succ,sq2]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 0+v 1),sq_nonneg (v 0-v 1)]

theorem example_5_3_6 : HasFDerivAt model (p335_l10 ![6,2]) !₂[1,2] ∧
    Tendsto (fun y : E 2 => (model y-5-6*(y 0-1)-2*(y 1-2))/‖y-!₂[1,2]‖)
      (𝓝[≠] !₂[1,2]) (𝓝 0) := by
  have h : HasFDerivAt model (p335_l10 ![6,2]) !₂[1,2] := by
    norm_num at *; convert! example_5_3_5 !₂[1,2] using 1; norm_num
  refine ⟨h,((errorTest.mp h).mono_left nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun y => ?_)⟩
  simp [Fin.sum_univ_succ,model]; ring

theorem example_5_3_7 :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => 3*t^2+5*t^3) (6*x+15*x^2) x) ∧
    Tendsto (fun t : ℝ => (3*t^2+5*t^3+2-9*(t+1))/(t+1)) (𝓝[≠] (-1)) (𝓝 0) := by
  constructor
  · intro x; have d := hasDerivAt_id' x
    convert! ((d.pow 2).const_mul 3).add ((d.pow 3).const_mul 5) using 1 <;> (try funext t) <;> norm_num <;> ring
  · have k : Tendsto (fun t : ℝ => (t+1)*(5*t-7)) (𝓝[≠] (-1)) (𝓝 0) := by
      simpa using ((show Continuous (fun t : ℝ => (t+1)*(5*t-7)) by fun_prop).tendsto (-1)).mono_left
        (nhdsWithin_le_nhds (s := {(-1:ℝ)}ᶜ))
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e : t+1 ≠ 0 := by intro e; exact ht (by change t = -1; linarith)
    field_simp; ring

theorem exercise_5_3_16_a :
    HasFDerivAt (fun x : E 2 => 2*x 0^2+3*x 0*x 1+x 1^2) (p335_l10 ![10,7]) !₂[1,2] := by
  apply quadError _ 4 (by norm_num)
  intro v; simp [Fin.sum_univ_succ,sq2]; rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v 0+v 1),sq_nonneg (v 0-v 1)]

theorem exercise_5_3_16_b :
    HasFDerivAt (fun x : E 3 => 2*x 0^2+3*x 0+4*x 1*x 2)
      (p335_l10 ![7,4,4]) !₂[1,1,1] := by
  apply quadError _ 2 (by norm_num)
  intro v; simp [Fin.sum_univ_succ,sq3]; rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v 1+v 2),sq_nonneg (v 1-v 2)]

theorem exercise_5_3_16_c (x : E n) :
    HasFDerivAt (fun y => ‖y‖^2) (p335_l10 (fun i => 2*x i)) x := by
  apply quadError _ 1 zero_lt_one
  intro v
  have e : ‖x+v‖^2-‖x‖^2-p335_l10 (fun i => 2*x i) v = ‖v‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq,form_eval,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; simp; ring
  rw [e,abs_of_nonneg (sq_nonneg _),one_mul]

def first18 (x : E 2) := x 0^3+4*x 0*x 1^2+2*x 0*x 1*sin (x 0)

theorem exercise_5_3_18_a :
    (∀ x, jet first18 x (fun v => (3*x 0^2+4*x 1^2+2*x 1*sin (x 0)+
      2*x 0*x 1*cos (x 0))*v 0+(8*x 0*x 1+2*x 0*sin (x 0))*v 1)) ∧
    (∀ v, fderiv ℝ first18 !₂[0,-2] v = 16*v 0) ∧
    ∀ y, fderiv ℝ first18 !₂[0,-2] (y-!₂[0,-2]) = 16*y 0 := by
  have h (x) : jet first18 x (fun v => (3*x 0^2+4*x 1^2+2*x 1*sin (x 0)+
      2*x 0*x 1*cos (x 0))*v 0+(8*x 0*x 1+2*x 0*sin (x 0))*v 1) := by
    apply jetOf (by unfold first18; fun_prop)
    intro v; have d := ray x v
    unfold HasLineDerivAt first18
    convert! (((d 0).pow 3).add (((d 0).const_mul 4).mul ((d 1).pow 2))).add
      ((((d 0).const_mul 2).mul (d 1)).mul (d 0).sin) using 1 <;> (try funext t) <;> norm_num <;> ring
  exact ⟨h,fun v => by rw [(h _).2]; norm_num,fun y => by rw [(h _).2]; norm_num⟩

def decay3 (x : E 3) := exp (-(x 0+x 1+x 2))

theorem exercise_5_3_18_b :
    (∀ x, jet decay3 x (fun v => -decay3 x*(v 0+v 1+v 2))) ∧
    (∀ v, fderiv ℝ decay3 0 v = -(v 0+v 1+v 2)) ∧
    ∀ y, fderiv ℝ decay3 0 (y-0) = -(y 0+y 1+y 2) := by
  have h (x) : jet decay3 x (fun v => -decay3 x*(v 0+v 1+v 2)) := by
    apply jetOf (by unfold decay3; fun_prop)
    intro v; have d := ray x v
    unfold HasLineDerivAt decay3
    convert! (((d 0).add (d 1)).add (d 2)).neg.exp using 1 <;> (try funext t) <;> simp <;> ring
  exact ⟨h,fun v => by rw [(h _).2]; simp [decay3],fun y => by rw [(h _).2]; simp [decay3]⟩

def indexSum (n : ℕ) := p335_l10 (fun i : Fin n => (i.val:ℝ)+1)
def graded (x : E n) := log (1+indexSum n x)

theorem exercise_5_3_18_c :
    (∀ x : E n, 0 < 1+indexSum n x → jet graded x (fun v => indexSum n v/(1+indexSum n x))) ∧
    (∀ v, fderiv ℝ graded (0:E n) v = indexSum n v) ∧
    ∀ y, fderiv ℝ graded (0:E n) (y-0) = ∑ i, ((i.val:ℝ)+1)*y i := by
  have h (x : E n) (p : 0 < 1+indexSum n x) :
      jet graded x (fun v => indexSum n v/(1+indexSum n x)) := by
    apply jetOf (by unfold graded; fun_prop (disch := exact p.ne'))
    intro v; have d := (indexSum n).hasFDerivAt.hasLineDerivAt (x := x) v
    unfold HasLineDerivAt at *
    simpa [graded] using (d.const_add 1).log (by simpa using p.ne')
  have a := h 0 (by simp)
  exact ⟨h,fun v => by simp [a.2],fun v => by rw [a.2]; simp [indexSum]⟩

theorem exercise_5_3_18_d [NeZero n] (r : ℝ) :
    let f := fun x : E n => (‖x‖^2)^r
    (∀ x, x ≠ 0 → jet f x (fun v => 2*r*(‖x‖^2)^(r-1)*∑ i, x i*v i)) ∧
    (∀ v, fderiv ℝ f (ones n) v = 2*r*(n:ℝ)^(r-1)*∑ i, v i) ∧
    ∀ y, fderiv ℝ f (ones n) (y-ones n) = 2*r*(n:ℝ)^(r-1)*∑ i, (y i-1) := by
  intro f
  have h (x : E n) (p : x ≠ 0) : jet f x (fun v => 2*r*(‖x‖^2)^(r-1)*∑ i, x i*v i) := by
    have q := pow_ne_zero 2 (norm_ne_zero_iff.mpr p)
    apply jetOf (((exercise_5_3_16_c x).differentiableAt).rpow_const (Or.inl q))
    intro v; unfold HasLineDerivAt
    convert! (radialD x v).rpow_const (p := r) (Or.inl (by simpa using q)) using 1 <;> (try funext t) <;> simp <;> ring
  have e : ‖ones n‖^2 = (n:ℝ) := by simp [EuclideanSpace.real_norm_sq_eq,ones]
  have k := h (ones n) (by intro a; rw [a] at e; simp at e; exact (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0) e.symm)
  refine ⟨h,fun v => ?_,fun y => ?_⟩ <;> rw [k.2,e] <;> simp [ones]

theorem answer_5_3_18_d [NeZero n] (r : ℝ) :
    let f := fun x : E n => (‖x‖^2)^r
    (DifferentiableAt ℝ f 0 ↔ r = 0 ∨ 1 < 2*r) ∧
    (DifferentiableAt ℝ f 0 → HasFDerivAt (𝕜 := ℝ) f 0 0) := by
  intro f
  by_cases e : r = 0
  · have h : HasFDerivAt (𝕜 := ℝ) f 0 0 := by
      simpa [f,e] using (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) (0:E n))
    exact ⟨⟨fun _ => Or.inl e,fun _ => h.differentiableAt⟩,fun _ => h⟩
  have z : f 0 = 0 := by simp [f,Real.zero_rpow e]
  have m : IsLocalMin f 0 := Eventually.of_forall fun x => by rw [z]; unfold f; positivity
  have d (h : DifferentiableAt ℝ f 0) : HasFDerivAt (𝕜 := ℝ) f 0 0 := by
    simpa only [m.fderiv_eq_zero] using h.hasFDerivAt
  have eq (x : E n) (hx : x ≠ 0) :
      f x/‖x‖ = ‖x‖ ^ (2*r-1) := by
    rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr hx)]
    simpa [f] using congrArg (fun t : ℝ => t/‖x‖)
      (Real.rpow_natCast_mul (norm_nonneg x) 2 r).symm
  refine ⟨⟨fun h => Or.inr ?_,fun h => ?_⟩,d⟩
  · have t : Tendsto (fun x : E n => ‖x‖^(2*r-1)) (𝓝[≠] 0) (𝓝 0) := by
      apply ((errorTest.mp (d h)).mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa [z] using eq x hx
    by_contra! a
    obtain ⟨x,hx,l,u⟩ := (eventually_mem_nhdsWithin.and
      (((normRight (n := n)).mono_right nhdsWithin_le_nhds |>.eventually
        (gt_mem_nhds zero_lt_one)).and (t.eventually (gt_mem_nhds zero_lt_one)))).exists
    exact u.not_ge (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (norm_pos_iff.mpr hx) l.le (sub_nonpos.mpr a))
  · have p := sub_pos.mpr (h.resolve_left e)
    suffices HasFDerivAt (𝕜 := ℝ) f 0 0 from this.differentiableAt
    rw [errorTest]
    have t : Tendsto (fun x : E n => ‖x‖^(2*r-1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow p.ne'] using
        ((continuous_norm.rpow_const (fun _ => Or.inr p.le)).tendsto (0:E n))
    refine t.congr' (Eventually.of_forall fun x => ?_)
    by_cases q : x = 0
    · simp [q,Real.zero_rpow p.ne']
    · simpa [z] using (eq x q).symm

abbrev p344_l17 := @IsLocalExtrOn

theorem theorem_5_3_11 {f : E n → ℝ} {x : E n} (h : IsLocalExtr f x)
    (d : ∀ i, HasPartial f (part f x i) x i) : ∀ i, part f x i = 0 :=
  fun i => h.hasLineDerivAt_eq_zero (d i)

def p345_l09 (f : E n → ℝ) (x : E n) := ∀ i, HasPartial f 0 x i

theorem p345_l06 : let f := fun x : E 2 => x 0^3+x 1^3
    p345_l09 f 0 ∧ ¬IsLocalExtr f 0 := by
  intro f
  constructor
  · intro i
    have d := ray 0 (axis i)
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    simpa [f,Pi.add_def,Pi.pow_def] using! ((d 0).pow 3).add ((d 1).pow 3)
  · rintro (h|h) <;> obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp h
    · have k := u (show (-r/2) • axis (0:Fin 2) ∈ ball 0 r by
        simp [mem_ball,norm_smul,axis,abs_of_pos p]; linarith)
      change f 0 ≤ f _ at k; norm_num [f,axis,EuclideanSpace.single_apply] at k
      linarith [pow_pos p 3]
    · have k := u (show (r/2) • axis (0:Fin 2) ∈ ball 0 r by
        simp [mem_ball,norm_smul,axis,abs_of_pos p]; linarith)
      change f _ ≤ f 0 at k; norm_num [f,axis,EuclideanSpace.single_apply] at k
      linarith [pow_pos p 3]

abbrev ExplicitQuadraticLinearization := @example_5_3_5 -- 333:60-334:33
abbrev ExplicitBasePlaneAndLimit := @example_5_3_6 -- 336:31-337:9
abbrev ScalarDifferentialAndSignedError := @example_5_3_7 -- 337:10-30
abbrev DirectBinaryQuadraticError := @exercise_5_3_16_a -- 347:21-23
abbrev DirectTernaryQuadraticError := @exercise_5_3_16_b -- 347:24-26
abbrev ExactSquaredNormRemainder := @exercise_5_3_16_c -- 347:27-29
abbrev OscillatoryPolynomialDifferentials := @exercise_5_3_18_a -- 347:35-37
abbrev NegativeSumDifferentials := @exercise_5_3_18_b -- 347:38-40
abbrev WeightedLogDifferentials := @exercise_5_3_18_c -- 347:41-43
abbrev RealRadialPowerDifferentials := @exercise_5_3_18_d -- 347:44-46
abbrev RadialPowerAtTheExceptionalBase := @answer_5_3_18_d -- 569:12-16
abbrev RelativeLocalExtremaInSeveralVariables := @p344_l17 -- 344:17-27
abbrev NecessaryStationarityWithOnlyPartials := @theorem_5_3_11 -- 344:28-345:5
abbrev VanishingCoordinateDerivatives := @p345_l09 -- 345:9-11
abbrev StationaryCubicNotExtremal := @p345_l06 -- 345:6-11

end Trench.IntroductionToRealAnalysis.Chapter05
