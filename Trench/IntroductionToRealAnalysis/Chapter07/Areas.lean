import Trench.IntroductionToRealAnalysis.Chapter07.Primitives

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open MeasureTheory Set Real Lebl.BasicAnalysis2.Chapter10
open Lebl.BasicAnalysis1.Chapter05 (Has RI area lemma_5_2_7 p188_l43)
open scoped Classical

lemma quadratic {a b : ℝ} (p : a ≤ b) (A B C : ℝ) :
    Has (fun x => A*x^2+B*x+C) a b
      (A*(b^3-a^3)/3+B*(b^2-a^2)/2+C*(b-a)) := by
  refine calcArea (fun x => A*x^3/3+B*x^2/2+C*x) p (by fun_prop) ?_ (by ring)
  intro x _
  have z := hasDerivAt_id' x
  convert! (((((z.pow 3).const_mul A).div_const 3).add (((z.pow 2).const_mul B).div_const 2)).add
    (z.const_mul C)) using 1 <;> norm_num [Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def] <;> ring

lemma mixedPowers {a b : ℝ} (p : a ≤ b) (A B : ℝ) (m n : ℕ) :
    Has (fun x => A*x^m+B*x^n) a b
      (A*(b^(m+1)-a^(m+1))/(m+1)+B*(b^(n+1)-a^(n+1))/(n+1)) := by
  obtain ⟨u,e⟩ := power p A m
  obtain ⟨v,w⟩ := power p B n
  rw [← e,← w]
  exact Lebl.BasicAnalysis1.Chapter05.exercise_5_2_2 u v

theorem example_7_2_6 :
    double 0 1 (fun y => y^2) id (fun y x => x*y) (1/24) ∧
    double 0 1 id sqrt (fun x y => x*y) (1/24) := by
  constructor
  · apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
    refine rows (fun y => 1/2*y^3+(-1/2)*y^5) ?_ ?_
    · intro y hy
      have l : y^2 ≤ id y := by simp; nlinarith [hy.1,hy.2]
      convert! affine l y 0 using 1 <;> try funext t
      all_goals simp <;> ring
    convert! mixedPowers zero_le_one (1/2) (-1/2) 3 5 using 1; norm_num
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => 1/2*x^2+(-1/2)*x^3) ?_ ?_
  · intro x hx
    have l : id x ≤ √x := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt hx.1]; simp; nlinarith [hx.1,hx.2]
    convert! affine l x 0 using 1 <;> simp [sq_sqrt hx.1] <;> ring
  convert! mixedPowers zero_le_one (1/2) (-1/2) 2 3 using 1; norm_num

theorem example_7_1_11 {f : X (Fin 1 ⊕ Fin 1) → ℝ}
    (r : OnRegion (region 0 1 (fun _ => 0) (fun x => 1+x)) f)
    (q : OnRegion (region (-1) 0 (fun _ => 0) (fun x => 1-x)) f) :
    OnRegion (region (-1) 1 (fun _ => 0) (fun x => 1+|x|)) f ∧
    RegionInt (region (-1) 1 (fun _ => 0) (fun x => 1+|x|)) f =
      RegionInt (region 0 1 (fun _ => 0) (fun x => 1+x)) f +
      RegionInt (region (-1) 0 (fun _ => 0) (fun x => 1-x)) f := by
  let S := region 0 1 (fun _ => 0) (fun x => 1+x)
  let T := region (-1) 0 (fun _ => 0) (fun x => 1-x)
  have z : Small (S ∩ T) := by
    refine small_iff.mpr ⟨(regionBound r).subset inter_subset_left,?_⟩
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ => volume) (.inl 0) 0)
    apply closure_minimal _ (isClosed_eq (continuous_apply _) continuous_const)
    intro x hx
    exact le_antisymm (segmentMem.mp hx.2.1).2 (segmentMem.mp hx.1.1).1
  have e : region (-1) 1 (fun _ => 0) (fun x => 1+|x|) = S ∪ T := by
    ext x
    simp only [S,T,region,column,mem_setOf_eq,mem_union,segmentMem,mem_Icc,Pi.le_def,Fin.forall_fin_one]
    rcases le_total 0 (base x 0) with l|l
    · rw [abs_of_nonneg l]; grind
    rw [abs_of_nonpos l]; grind
  rw [e]
  exact corollary_7_1_31 r q z

theorem example_7_2_7 :
    OnRegion (region (-1) 1 (fun _ => 0) (fun x => 1+|x|)) (onPair (· + ·)) ∧
    RegionInt (region (-1) 1 (fun _ => 0) (fun x => 1+|x|)) (onPair (· + ·)) = 7/3 := by
  have right : double 0 1 (fun _ => 0) (fun x => 1+x) (· + ·) 2 := by
    apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
    refine rows (fun x => 3/2*x^2+2*x+1/2) ?_ ?_
    · intro x hx
      convert! affine (show 0 ≤ 1+x by linarith [hx.1]) 1 x using 1 <;> try funext y
      all_goals ring
    convert! quadratic zero_le_one (3/2) 2 (1/2) using 1; norm_num
  have left : double (-1) 0 (fun _ => 0) (fun x => 1-x) (· + ·) (1/3) := by
    apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
    refine rows (fun x => -1/2*x^2+0*x+1/2) ?_ ?_
    · intro x hx
      convert! affine (show 0 ≤ 1-x by linarith [hx.2]) 1 x using 1 <;> try funext y
      all_goals ring
    convert! quadratic (show (-1:ℝ) ≤ 0 by norm_num) (-1/2) 0 (1/2) using 1; norm_num
  obtain ⟨r,v⟩ := example_7_1_11 right.2.1 left.2.1
  exact ⟨r,by rw [v,right.2.2,left.2.2]; norm_num⟩

theorem example_7_2_8 :
    double (-2) 2 (fun x => x^2+1) (fun x => 9-x^2) (fun _ _ => 1) (64/3) := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => -2*x^2+0*x+8) ?_ ?_
  · intro x hx
    convert! constant (show x^2+1 ≤ 9-x^2 by nlinarith [hx.1,hx.2]) 1 using 1; ring
  convert! quadratic (show (-2:ℝ) ≤ 2 by norm_num) (-2) 0 8 using 1; norm_num

theorem exercise_7_2_12_a :
    double (-3) 3 (fun _ => 0) (fun y => 9-y^2) (fun y x => 2*x+y^2) 324 := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun y => -9*y^2+0*y+81) ?_ ?_
  · intro y hy
    convert! affine (show 0 ≤ 9-y^2 by nlinarith [hy.1,hy.2]) 2 (y^2) using 1; ring
  convert! quadratic (show (-3:ℝ) ≤ 3 by norm_num) (-9) 0 81 using 1; norm_num

theorem exercise_7_2_12_b :
    double 0 1 (fun x => x^2) sqrt (fun x y => 2*x*y) (1/6) := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => 1*x^2+(-1)*x^5) ?_ ?_
  · intro x hx
    have e : x^2 ≤ x := by nlinarith [hx.1,hx.2]
    have l : x^2 ≤ √x := e.trans (le_of_sq_le_sq (by rwa [sq_sqrt hx.1]) (sqrt_nonneg _))
    convert! affine l (2*x) 0 using 1 <;> simp [sq_sqrt hx.1] <;> ring
  convert! mixedPowers zero_le_one 1 (-1) 2 5 using 1; norm_num

theorem exercise_7_2_12_c :
    double (π/2) π log (fun y => log (2*y)) (fun y x => exp x*sin y/y) 1 := by
  have p (y : ℝ) (hy : y ∈ Icc (π/2) π) : 0 < y := by linarith [hy.1,pi_pos]
  apply doubleOfRows (continuousOn_id.log fun x hx => (p x hx).ne')
    (ContinuousOn.log (by fun_prop) fun x hx => (mul_pos (by norm_num) (p x hx)).ne')
  · unfold onPair
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      (p _ (segmentMem.mp hx.1)).ne'
  refine rows sin ?_ ?_
  · intro y hy
    have v := p y hy
    refine calcArea (fun x => exp x*sin y/y) (log_le_log v (by simp only [id_eq]; linarith)) (by fun_prop) ?_ ?_
    · intro x _
      exact ((hasDerivAt_exp x).mul_const (sin y)).div_const y
    rw [id_eq,exp_log v,exp_log (by positivity : 0 < 2*y)]
    field_simp; ring
  refine calcArea (fun y => -cos y) (by linarith [pi_pos]) (by fun_prop) ?_ ?_
  · intro y _; simpa [Pi.neg_def] using! (hasDerivAt_cos y).neg
  simp

theorem exercise_7_2_13 :
    double 0 2 (fun x => x^2) (fun x => 2*x) (· + ·) (52/15) ∧
    double 0 4 (fun y => y/2) sqrt (fun y x => x+y) (52/15) := by
  constructor
  · apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
    refine rows (fun x => 4*x^2-x^3-x^4/2) ?_ ?_
    · intro x hx
      convert! affine (show x^2 ≤ 2*x by nlinarith [hx.1,hx.2]) 1 x using 1 <;> try funext y
      all_goals ring
    refine calcArea (fun x => 4*x^3/3-x^4/4-x^5/10) (by norm_num) (by fun_prop) ?_ (by norm_num)
    intro x _
    have t := hasDerivAt_id' x
    convert! (((((t.pow 3).const_mul 4).div_const 3).sub ((t.pow 4).div_const 4)).sub
      ((t.pow 5).div_const 10)) using 1 <;> norm_num [Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def] <;> ring
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun y => y*√y+y/2-5*y^2/8) ?_ ?_
  · intro y hy
    have l : y/2 ≤ √y := le_of_sq_le_sq (by
      rw [sq_sqrt hy.1]; nlinarith [hy.1,hy.2]) (sqrt_nonneg _)
    convert! affine l 1 y using 1 <;> simp [sq_sqrt hy.1] <;> ring
  refine calcArea (fun y => 2*y^2*√y/5+y^2/4-5*y^3/24) (by norm_num) (by fun_prop) ?_ ?_
  · intro y hy
    have t := hasDerivAt_id' y
    have w := sqrt_pos.mpr hy.1
    convert! ((((((t.pow 2).const_mul 2).mul (hasDerivAt_sqrt hy.1.ne')).div_const 5).add
      ((t.pow 2).div_const 4)).sub (((t.pow 3).const_mul 5).div_const 24)) using 1
    norm_num; (try field_simp); nlinarith [congrArg (fun z => z*y) (sq_sqrt hy.1.le)]
  rw [show √(4:ℝ) = 2 by norm_num]; norm_num

theorem exercise_7_2_14_a :
    double (-1) 1 (fun x => x^2-9) (fun x => x^2+9) (fun _ _ => 1) 36 := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun _ => 18) ?_ ?_
  · intro x _; convert! constant (show x^2-9 ≤ x^2+9 by linarith) 1 using 1; ring
  convert! constant (show (-1:ℝ) ≤ 1 by norm_num) 18 using 1; norm_num

theorem exercise_7_2_14_b :
    double 0 1 (fun x => x+2) (fun x => 4-x) (fun _ _ => 1) 1 := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => -2*x+2) ?_ ?_
  · intro x hx; convert! constant (show x+2 ≤ 4-x by linarith [hx.2]) 1 using 1; ring
  convert! affine zero_le_one (-2) 2 using 1; norm_num

theorem exercise_7_2_14_c :
    double (-2) 2 (fun y => y^2-4) (fun y => 4-y^2) (fun _ _ => 1) (64/3) := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun y => -2*y^2+0*y+8) ?_ ?_
  · intro y hy
    convert! constant (show y^2-4 ≤ 4-y^2 by nlinarith [hy.1,hy.2]) 1 using 1; ring
  convert! quadratic (show (-2:ℝ) ≤ 2 by norm_num) (-2) 0 8 using 1; norm_num

theorem exercise_7_2_14_d :
    ∃ r ∈ Ioo (-1:ℝ) 0, exp (2*r) = -2*r ∧
      double r 3 (fun x => -2*x) (fun x => exp (2*x)) (fun _ _ => 1)
        ((exp 6+18)/2+r-r^2) ∧ (exp 6+17)/2 < (exp 6+18)/2+r-r^2 := by
  let F := fun x => exp (2*x)+2*x
  have s : StrictMono F := by
    intro x y h; exact add_lt_add (exp_lt_exp.mpr (by linarith)) (by linarith)
  have a : F (-3/10) < 0 := by
    unfold F
    have k := add_one_le_exp (3/10)
    rw [show 2*(-3/10:ℝ) = -(3/10+3/10) by ring,exp_neg,exp_add]
    have q : 1 / (exp (3/10)*exp (3/10)) < 3/5 := (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith)
    rw [← one_div]; linarith
  have b : 0 < F 0 := by simp [F]
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (show (-3/10:ℝ) ≤ 0 by norm_num)
    (show ContinuousOn F _ by unfold F; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨a.le,b.le⟩)
  have er : exp (2*r) = -2*r := by unfold F at e; linarith
  refine ⟨r,⟨by linarith [hr.1],s.lt_iff_lt.mp (by linarith)⟩,er,?_,
    by nlinarith [hr.1,hr.2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1) hr.2]⟩
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows F ?_ ?_
  · intro x hx
    have l := s.monotone hx.1
    unfold F at l e ⊢
    convert! constant (show -2*x ≤ exp (2*x) by linarith) 1 using 1; ring
  refine calcArea (fun x => exp (2*x)/2+x^2) (by linarith [hr.2]) (by unfold F; fun_prop) ?_ ?_
  · intro x _
    unfold F
    convert! (((hasDerivAt_id' x).const_mul 2).exp.div_const 2).add ((hasDerivAt_id' x).pow 2)
      using 1 <;> norm_num [Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def] <;> ring
  rw [er,show 2*(3:ℝ) = 6 by norm_num]; ring

abbrev BothOrdersForParabolicLens := @example_7_2_6 -- 482:35-483:78
abbrev TwoTrapezoidsShareAnEdge := @example_7_1_11 -- 468:21-469:12
abbrev SplitTrapezoidIntegral := @example_7_2_7 -- 483:79-485:11
abbrev AreaBetweenOpposedParabolas := @example_7_2_8 -- 485:12-54
abbrev ParabolicCapMoment := @exercise_7_2_12_a -- 493:8-18
abbrev SymmetricLensProduct := @exercise_7_2_12_b -- 493:19-23
abbrev LogarithmicStrip := @exercise_7_2_12_c -- 493:24-31
abbrev LineAndParabolaBothOrders := @exercise_7_2_13 -- 493:32-35
abbrev ParallelParabolaArea := @exercise_7_2_14_a -- 493:36-39
abbrev TriangularArea := @exercise_7_2_14_b -- 493:40-41
abbrev HorizontalParabolaArea := @exercise_7_2_14_c -- 493:42-43
abbrev AreaFromNegativeExponentialIntersection := @exercise_7_2_14_d -- 493:44-45
end Trench.IntroductionToRealAnalysis.Chapter07
