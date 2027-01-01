import Trench.IntroductionToRealAnalysis.Chapter05.Chain
import Trench.IntroductionToRealAnalysis.Chapter02.Differentiation
import Trench.IntroductionToRealAnalysis.Chapter02.Taylor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Partials (axis part HasPartial)
variable {n : ℕ}

def jumpTable : Fin 2 → Fin 2 → ℝ := ![![0,-1],![1,0]]

theorem axesTable {f : E 2 → ℝ} {s : ℝ → ℝ} (d : HasDerivAt s 1 0)
    (h : ∀ t : ℝ, rowAt f (t • axis 0) ![0,s t])
    (k : ∀ t : ℝ, rowAt f (t • axis 1) ![-s t,0]) :
    tableAt f 0 jumpTable := by
  intro i j
  change HasDerivAt (fun t : ℝ => part f (0+t • axis j) i) _ 0
  have a (t : ℝ) : part f (t • axis 0) i = ![0,s t] i := (h t i).lineDeriv
  have b (t : ℝ) : part f (t • axis 1) i = ![-s t,0] i := (k t i).lineDeriv
  fin_cases j
  · simp only [zero_add]; change HasDerivAt (fun t : ℝ => part f (t • axis 0) i) _ 0; simp_rw [a]; fin_cases i
    · exact hasDerivAt_const _ _
    · exact d
  · simp only [zero_add]; change HasDerivAt (fun t : ℝ => part f (t • axis 1) i) _ 0; simp_rw [b]; fin_cases i
    · exact d.neg
    · exact hasDerivAt_const _ _

def twist (x : E 2) := (x 0^2*x 1+x 0*x 1^2)*sin (x 0-x 1)/(x 0^2+x 1^2)

theorem example_5_3_4 : tableAt twist 0 jumpTable := by
  have g (x : E 2) (i : Fin 2) (a : x 0^2+x 1^2 ≠ 0) := by
    have d := ray x (axis i)
    exact (((((d 0).pow 2).mul (d 1)).add ((d 0).mul ((d 1).pow 2))).mul
      ((d 0).sub (d 1)).sin).div (((d 0).pow 2).add ((d 1).pow 2)) (by simpa using a)
  apply axesTable (s := sin) (by simpa using hasDerivAt_sin 0)
  all_goals
    intro t i
    by_cases h : t = 0
    · subst t
      change HasDerivAt (fun u : ℝ => twist (_+u • axis i)) _ 0
      fin_cases i <;> simpa [twist,axis,EuclideanSpace.single_apply] using
        (hasDerivAt_const (0:ℝ) (0:ℝ))
  · unfold HasPartial HasLineDerivAt
    convert! g (t • axis 0) i (by simp [axis,EuclideanSpace.single_apply,h]) using 1
    all_goals fin_cases i <;> simp [axis,PiLp.single_apply,twist,Pi.pow_def,Pi.div_def,Pi.add_def,Pi.sub_def,Pi.mul_def] <;> (try field_simp) <;> ring
  · unfold HasPartial HasLineDerivAt
    convert! g (t • axis 1) i (by simp [axis,EuclideanSpace.single_apply,h]) using 1
    all_goals fin_cases i <;> simp [axis,PiLp.single_apply,twist,Pi.pow_def,Pi.div_def,Pi.add_def,Pi.sub_def,Pi.mul_def] <;> (try field_simp) <;> ring

def saddle (z : E 2) := z 0*z 1*(z 0^2-z 1^2)/(z 0^2+z 1^2)

theorem exercise_5_3_7_a : tableAt saddle 0 jumpTable := by
  have g (a : ℝ) : HasDerivAt (fun t : ℝ => a*t*(a^2-t^2)/(a^2+t^2)) a 0 := by
    by_cases h : a = 0
    · simpa [h] using hasDerivAt_const (0:ℝ) (0:ℝ)
    have i := hasDerivAt_id' (0:ℝ)
    have d := ((i.const_mul a).mul ((i.pow 2).const_sub (a^2))).div
      ((i.pow 2).const_add (a^2)) (by simpa using h)
    convert! d using 1; simp; field_simp
  have k (a : ℝ) : HasDerivAt (fun t : ℝ => t*a*(t^2-a^2)/(t^2+a^2)) (-a) 0 :=
    (g a).neg.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [Pi.neg_apply]; rw [add_comm (a^2)]; ring)
  apply axesTable (s := id) (hasDerivAt_id _)
  all_goals
    intro t i
    unfold HasPartial HasLineDerivAt
    fin_cases i <;> simp [saddle,axis,EuclideanSpace.single_apply]
  · exact hasDerivAt_const _ _
  · exact g t
  · exact k t
  · exact hasDerivAt_const _ _

def angleJump (x : E 2) := x 0^2*arctan (x 1/x 0)-x 1^2*arctan (x 0/x 1)

theorem tinyAngle (a : ℝ) :
    HasDerivAt (fun t : ℝ => t^2*arctan (a/t)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto (fun t : ℝ => |t| * (π/2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => |t| * (π/2)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have a0 : t ≠ 0 := ht
  rw [slope_def_field,Real.norm_eq_abs,show (t^2*arctan (a/t)-0^2*arctan (a/0))/(t-0) =
    t*arctan (a/t) by field_simp <;> ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_lt.mpr ⟨by linarith [neg_pi_div_two_lt_arctan (a/t)],
    arctan_lt_pi_div_two _⟩).le (abs_nonneg _)

theorem exercise_5_3_7_b : tableAt angleJump 0 jumpTable := by
  have g (a : ℝ) : HasDerivAt (fun t : ℝ => a^2*arctan (t/a)) a 0 := by
    have d := ((hasDerivAt_id' (0:ℝ)).div_const a).arctan.const_mul (a^2)
    convert! d using 1; by_cases h : a = 0
    · simp [h]
    · simp; field_simp
  apply axesTable (s := id) (hasDerivAt_id _)
  all_goals
    intro t i
    unfold HasPartial HasLineDerivAt
    fin_cases i <;> simp [angleJump,axis,EuclideanSpace.single_apply]
  · exact hasDerivAt_const _ _
  · simpa [Pi.sub_def] using! (g t).sub (tinyAngle t)
  · simpa [Pi.sub_def] using! (tinyAngle t).sub (g t)
  · exact hasDerivAt_const _ _

def thin (x : E 2) := x 0^2*x 1/(x 0^6+2*x 1^2)

theorem exercise_5_3_14 :
    rates thin 0 (fun v => if v 1 = 0 then 0 else v 0^2/(2*v 1)) ∧
    ¬ContinuousAt thin 0 := by
  constructor
  · intro v
    unfold HasLineDerivAt
    by_cases e : v 1 = 0
    · simpa [thin,e] using (hasDerivAt_const (0:ℝ) (0:ℝ))
    dsimp only; rw [if_neg e]
    have d := hasDerivAt_id' (0:ℝ)
    have a := (d.mul_const (v 0^2*v 1)).div
      ((((d.pow 4).mul_const (v 0^6))).add_const (2*v 1^2)) (by simp [e])
    apply (a.congr_deriv (by simp; field_simp <;> ring)).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    by_cases h : t = 0
    · simp [thin,h]
    simp only [Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.add_def,thin,zero_add,PiLp.smul_apply,smul_eq_mul]
    have p : 0 < t^4*v 0^6+2*v 1^2 := by positivity
    have q : 0 < (t*v 0)^6+2*(t*v 1)^2 := by positivity
    field_simp <;> ring
  · intro c
    let u := fun t : ℝ => !₂[t,t^2]
    have a : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
      simpa only [show u 0 = 0 by ext i; fin_cases i <;> simp [u]] using ((show Continuous u by
        rw [continuous_piLp]; intro i; fin_cases i <;> simp [u] <;> fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    have b : Tendsto (thin ∘ u) (𝓝[≠] 0) (𝓝 (1/2)) := by
      have w := (show Continuous (fun t : ℝ => 1/(t^2+2)) by
        apply Continuous.div <;> first | fun_prop | intro x; positivity).tendsto 0
      norm_num at w
      apply (w.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have e : t ≠ 0 := ht
      simp [thin,u]; field_simp <;> ring
    have eq := tendsto_nhds_unique (c.tendsto.comp a) b; norm_num [thin] at eq

def flicker (t : ℝ) := t^2*sin (1/t)

theorem flickerD (t : ℝ) :
    HasDerivAt flicker (if t = 0 then 0 else 2*t*sin (1/t)-cos (1/t)) t := by
  by_cases e : t = 0
  · subst t
    rw [if_pos rfl,hasDerivAt_iff_tendsto_slope]
    apply Chapter02.example_2_1_6.1.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h : y ≠ 0 := hy
    simp [slope_def_field,flicker]; field_simp
  · rw [if_neg e]
    convert! (hasDerivAt_pow 2 t).fun_mul (Chapter02.example_2_3_3 e) using 1
    norm_num; field_simp <;> ring

theorem flickerJump : ¬ContinuousAt (deriv flicker) 0 := by
  intro c
  apply Chapter02.p089_l03
  refine ⟨_,(c.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [(flickerD t).deriv,(Chapter02.example_2_3_4 t).deriv,if_neg ht.not_gt]

theorem exercise_5_4_18 : Differentiable ℝ flicker ∧ ¬ContinuousAt (deriv flicker) 0 ∧
    Tendsto (fun t => (flicker t-Chapter02.p108_l19 flicker 1 0 t)/t) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun t => (flickerD t).differentiableAt,flickerJump,?_⟩
  simpa using (Chapter02.p107_l49 (flickerD 0).differentiableAt).2

theorem example_5_3_9 :
    let f := fun x : E 2 => flicker (x 0-x 1)
    Differentiable ℝ f ∧ (∀ x, rowAt f x ![deriv flicker (x 0-x 1), -deriv flicker (x 0-x 1)]) ∧
      ∀ x, x 0 = x 1 → ∀ i, ¬ ContinuousAt (fun z => part f z i) x := by
  intro f
  have r (x) : rowAt f x ![deriv flicker (x 0-x 1), -deriv flicker (x 0-x 1)] := by
    intro i
    have d := ray x (axis i)
    have w := (exercise_5_4_18.1 _).hasDerivAt.comp 0 ((d 0).sub (d 1))
    fin_cases i <;> simpa [HasPartial,
      HasLineDerivAt,f,Function.comp_def,axis,EuclideanSpace.single_apply] using w
  refine ⟨exercise_5_4_18.1.comp (show Differentiable ℝ (fun z : E 2 => z 0-z 1) by fun_prop),r,?_⟩
  intro x e i c
  have d : ContinuousAt (fun t : ℝ => part f (x+t • axis 0) i) 0 :=
    ContinuousAt.comp (g := fun z => part f z i) (x := 0) (f := fun t : ℝ => x+t • axis 0) (by simpa using c) (by fun_prop)
  have a (z) : part f z i = ![deriv flicker (z 0-z 1), -deriv flicker (z 0-z 1)] i := (r z i).lineDeriv
  simp_rw [a] at d
  fin_cases i
  · apply flickerJump; simpa [a,e,axis,EuclideanSpace.single_apply,Pi.neg_def] using! d
  · apply flickerJump; simpa [a,e,axis,EuclideanSpace.single_apply,Pi.neg_def] using! d.neg

theorem exercise_5_3_20 :
    let f := fun x : E n => ∑ i, flicker (x i)
    DifferentiableAt ℝ f 0 ∧ ∀ i, ¬ContinuousAt (fun y => part f y i) 0 := by
  intro f
  refine ⟨DifferentiableAt.fun_sum fun i _ => (exercise_5_4_18.1 _).comp _ (by fun_prop),?_⟩
  intro i c
  have q (x : E n) : part f x i = deriv flicker (x i) := by
    have d (j) := (exercise_5_4_18.1 _).hasDerivAt.comp 0 (ray x (axis i) j)
    apply HasLineDerivAt.lineDeriv
    simpa [HasLineDerivAt,f,Function.comp_def,axis,EuclideanSpace.single_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => d j)
  have d : ContinuousAt (fun t : ℝ => part f (t • axis i) i) 0 :=
    ContinuousAt.comp (g := fun z => part f z i) (x := 0) (f := fun t : ℝ => t • axis i) (by simpa using c) (by fun_prop)
  apply flickerJump; simpa [q,axis] using d

abbrev OscillatingCrossPartials := @example_5_3_4 -- 329:51-330:78
abbrev RationalCrossPartials := @exercise_5_3_7_a -- 346:5-15
abbrev ArctangentCrossPartials := @exercise_5_3_7_b -- 346:16-28
abbrev EveryLineDerivativeButNoContinuity := @exercise_5_3_14 -- 347:3-15
abbrev PointwiseDerivativeNeedNotBeContinuous := @exercise_5_4_18 -- 369:3-4
abbrev OscillationAcrossTheDiagonal := @example_5_3_9 -- 339:62-340:74
abbrev IndependentOscillationsInEveryCoordinate := @exercise_5_3_20 -- 347:61-73

end Trench.IntroductionToRealAnalysis.Chapter05
