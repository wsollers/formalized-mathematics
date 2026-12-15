import Bridger.RealAnalysisConstructive.Chapter06.Uniform
import Bridger.RealAnalysisConstructive.Chapter04.Roots

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Chapter04 Chapter05 Real
variable {S : Set ℝ} {f g : ℝ → ℝ} {a b c x y e : ℝ}

lemma secondOrder (p : 0 < c) (h : ∀ x ∈ S, ∀ y ∈ S, y ≠ x →
    |dq f x y-g x| * c ≤ |y-x|) : UD f g S :=
  fun _ t => ⟨_,mul_pos t p,fun x i y j n z =>
    le_of_mul_le_mul_right ((h x i y j n).trans z.le) p⟩

theorem example_6_1_5 : UD (fun x => x^2) (fun x => 2*x) univ := by
  apply secondOrder one_pos
  intro x _ y _ n
  have : dq (fun t => t^2) x y-2*x = y-x := by
    have := sub_ne_zero.mpr n
    unfold dq definition_6_1_1; field_simp; ring
  simp [this]

def powerFactor (n : ℕ) (x y : ℝ) := ∑ i ∈ Finset.range n, y^i*x^(n-1-i)

theorem p204_l16 (n : ℕ) (x y : ℝ) :
    y^n-x^n = (∑ i ∈ Finset.range n, (y^i*x^(n-1-i)-x^(n-1)))*(y-x)+
      n*x^(n-1)*(y-x) := by
  rw [Chapter02.lemma_2_2_5,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem p204_l37 (F : ℝ → ℝ → ℝ) (h : Continuous (fun z : ℝ × ℝ => F z.1 z.2)) :
    Small (fun x y => F x y-F x x) (Icc a b) := by
  intro e p
  obtain ⟨d,q,k⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h.continuousOn :
      UniformContinuousOn _ (Icc a b ×ˢ Icc a b)) e p
  refine ⟨d,q,fun x i y j _ t => ?_⟩
  simpa [Real.dist_eq] using (@k (x,y) ⟨i,j⟩ (x,x) ⟨i,i⟩
    (by simp [Prod.dist_eq,Real.dist_eq,q,t])).le

theorem example_6_1_6 (n : ℕ) : UD (fun x => x^n) (fun x => n*x^(n-1)) (Icc a b) := by
  apply remark_6_1_8.mpr
  exact ⟨powerFactor n,fun x _ => Chapter02.slopeSum x n,fun x _ y _ =>
    Chapter02.lemma_2_2_5 x y n,p204_l37 _ (by unfold powerFactor; fun_prop)⟩

theorem p204_l45 (p : 0 < x) (q : 0 < y) (n : y ≠ x) :
    dq sqrt x y-1/(2*√x) = (x-y)/((√y+√x)^2*(2*√x)) := by
  have := sub_ne_zero.mpr n
  have r : dq sqrt x y = 1/(√y+√x) := by
    unfold dq definition_6_1_1
    field_simp
    nlinarith [sq_sqrt p.le,sq_sqrt q.le]
  rw [r]; field_simp
  nlinarith [sq_sqrt p.le,sq_sqrt q.le]

theorem example_6_1_7 (p : 0 < c) : UD sqrt (fun x => 1/(2*√x)) (Ici c) := by
  apply secondOrder (show 0 < (√c+√c)^2*(2*√c) by positivity)
  intro x i y j n
  have X := p.trans_le (mem_Ici.mp i)
  have Y := p.trans_le (mem_Ici.mp j)
  have A := sqrt_le_sqrt (mem_Ici.mp i)
  have B := sqrt_le_sqrt (mem_Ici.mp j)
  rw [p204_l45 X Y n,abs_div,abs_of_pos (show 0 < (√y+√x)^2*(2*√x) by positivity),abs_sub_comm x]
  calc
    _ ≤ |y-x| / ((√y+√x)^2*(2*√x)) * ((√y+√x)^2*(2*√x)) := by gcongr
    _ = _ := div_mul_cancel₀ _ (by positivity)

theorem p206_l11 (x y : ℝ) :
    exp x*(y-x) ≤ exp y-exp x ∧ exp y-exp x ≤ exp y*(y-x) := by
  have aux (x y : ℝ) : exp x*(y-x) ≤ exp y-exp x := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add,show x+(y-x) = y by ring] at h
    linarith
  exact ⟨aux x y,by linarith [aux y x]⟩

theorem p206_l15 (i : x ≤ c) (j : y ≤ c) (n : y ≠ x) :
    |dq exp x y-exp x| ≤ |exp y-exp x| ∧ |exp y-exp x| ≤ exp c*|y-x| := by
  obtain ⟨l,r⟩ := p206_l11 x y
  constructor
  · apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr n))
    rw [← abs_mul,← abs_mul,show (dq exp x y-exp x)*(y-x) = exp y-exp x-exp x*(y-x) by
      linarith [p202_l42 exp exp x y],abs_of_nonneg (sub_nonneg.mpr l)]
    exact le_trans (by linarith : exp y-exp x-exp x*(y-x) ≤ (exp y-exp x)*(y-x)) (le_abs_self _)
  · rcases le_total x y with o|o
    · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr o)),abs_of_nonneg (sub_nonneg.mpr o)]
      exact r.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr j) (sub_nonneg.mpr o))
    · rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr o)),
        abs_of_nonneg (sub_nonneg.mpr o)]
      exact (p206_l11 y x).2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr i) (sub_nonneg.mpr o))

theorem proposition_6_1_14 (c : ℝ) : UD exp exp (Iic c) := by
  intro e p
  refine ⟨_,div_pos p (exp_pos c),fun x i y j n t => ?_⟩
  obtain ⟨l,r⟩ := p206_l15 (mem_Iic.mp i) (mem_Iic.mp j) n
  rw [lt_div_iff₀ (exp_pos c),mul_comm] at t
  exact l.trans (r.trans t.le)

theorem p206_l26 (p : 0 < x) (q : 0 < y) :
    (y-x)/y ≤ log y-log x ∧ log y-log x ≤ (y-x)/x := by
  have h := p206_l11 (log x) (log y)
  rw [exp_log p,exp_log q] at h
  rw [div_le_iff₀ q,le_div_iff₀ p]
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem p206_l31_corrected (p : 0 < x) (o : x < y) :
    1/y ≤ dq log x y ∧ dq log x y ≤ 1/x := by
  obtain ⟨l,r⟩ := p206_l26 p (p.trans o)
  unfold dq definition_6_1_1
  rw [le_div_iff₀ (sub_pos.mpr o),div_le_iff₀ (sub_pos.mpr o)]
  constructor <;> field_simp at * <;> linarith

theorem p206_l31_counterexample : ¬ (1/(1:ℝ) ≤ dq log 2 1 ∧ dq log 2 1 ≤ 1/2) := by
  rintro ⟨h,k⟩; linarith

theorem p206_l42_counterexample :
    |(1/4:ℝ)-1/8|/|(1/4:ℝ)*(1/8)| > max (1/(1/4:ℝ)) (1/(1/8:ℝ))*|1/4-1/8| ∧
    |dq log (1/8) (1/4)-1/(1/8)| > 1/(1/8:ℝ)*|1/4-1/8| := by
  have h := log_le_sub_one_of_pos (show 0 < (3/2:ℝ) by norm_num)
  have k : log 2 < 7/8 := by
    have l := log_le_sub_one_of_pos (show 0 < (4/3:ℝ) by norm_num)
    rw [show (2:ℝ) = 3/2*(4/3) by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith
  have t : log (1/4)-log (1/8) = log 2 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  unfold dq definition_6_1_1
  rw [t]; norm_num [max_def]
  linarith [neg_le_abs ((log 2)/(1/8)-8)]

theorem p206_l42_corrected (p : 0 < c) (i : c ≤ x) (j : c ≤ y) (n : y ≠ x) :
    |dq log x y-1/x| * (c*c) ≤ |y-x| := by
  have X := p.trans_le i
  have Y := p.trans_le j
  have h : |dq log x y-1/x| ≤ |1/y-1/x| := by
    rcases lt_or_gt_of_ne n with o|o
    · rw [p205_l38]
      obtain ⟨l,r⟩ := p206_l31_corrected Y o
      rw [abs_of_nonneg (sub_nonneg.mpr l)]
      linarith [le_abs_self (1/y-1/x)]
    · obtain ⟨l,r⟩ := p206_l31_corrected X o
      rw [abs_of_nonpos (sub_nonpos.mpr r)]
      exact le_trans (by linarith : -(dq log x y-1/x) ≤ -(1/y-1/x)) (neg_le_abs _)
  calc
    _ ≤ |1/y-1/x| * (y*x) := by gcongr
    _ = _ := by
      rw [← abs_of_pos (mul_pos Y X),← abs_mul,abs_sub_comm y]
      congr 1 <;> field_simp <;> ring

theorem proposition_6_1_15 (p : 0 < c) : UD log (fun x => 1/x) (Ici c) :=
  secondOrder (mul_pos p p) (fun _ i _ j => p206_l42_corrected p i j)

theorem exercise_6_1_1_a (a : ℝ) : UD (fun _ => a) (fun _ => 0) univ :=
  fun _ p => ⟨1,one_pos,by simp [dq,definition_6_1_1,p.le]⟩

theorem exercise_6_1_1_b (a : ℝ) : UD (fun x => a*x) (fun _ => a) univ := by
  intro e p
  refine ⟨1,one_pos,fun x _ y _ n _ => ?_⟩
  simp [dq,definition_6_1_1,← mul_sub,mul_div_cancel_right₀ _ (sub_ne_zero.mpr n),p.le]

theorem exercise_6_1_1_c (p : 0 < a) : UD (fun x => x^3) (fun x => 3*x^2) (Icc (-a) a) := by
  intro e q
  refine ⟨_,div_pos q (show 0 < 3*a by positivity),fun x i y j n t => ?_⟩
  have z : dq (fun u => u^3) x y-3*x^2 = (y-x)*(y+2*x) := by
    have := sub_ne_zero.mpr n
    unfold dq definition_6_1_1; field_simp; ring
  rw [z,abs_mul]
  exact (mul_le_mul_of_nonneg_left (show |y+2*x| ≤ 3*a from abs_le.mpr
    ⟨by linarith [i.1,j.1],by linarith [i.2,j.2]⟩) (abs_nonneg _)).trans
      ((lt_div_iff₀ (by positivity)).mp t).le

theorem exercise_6_1_1_d (p : 0 < c) :
    UD (fun x => 1/x) (fun x => -1/x^2) {x | c ≤ |x|} := by
  apply secondOrder (show 0 < c*c^2 by positivity)
  intro x i y j n
  change c ≤ |x| at i
  change c ≤ |y| at j
  have X := abs_pos.mp (p.trans_le i)
  have Y := abs_pos.mp (p.trans_le j)
  have N := sub_ne_zero.mpr n
  calc
    _ ≤ |dq (fun t => 1/t) x y- -1/x^2| * (|y| * |x|^2) := by gcongr
    _ = _ := by
      rw [← abs_pow,← abs_mul,← abs_mul]
      congr 1; unfold dq definition_6_1_1; field_simp; ring

abbrev exercise_6_1_1_e := @example_6_1_7

abbrev exercise_6_1_3 := @proposition_6_1_3

abbrev QuadraticError := @example_6_1_5
abbrev PowerResidual := @p204_l16
abbrev CompactDiagonalError := @p204_l37
abbrev PowerOnBoundedInterval := @example_6_1_6
abbrev RootSlopeError := @p204_l45
abbrev RootOnPositiveRay := @example_6_1_7
abbrev ExponentialTangents := @p206_l11
abbrev ExponentialResidual := @p206_l15
abbrev ExponentialOnLeftRay := @proposition_6_1_14
abbrev LogTangentBounds := @p206_l26
abbrev LogSecantOrder := @p206_l31_corrected
abbrev ReversedLogSecant := @p206_l31_counterexample
abbrev SmallLogInputs := @p206_l42_counterexample
abbrev LogProductBound := @p206_l42_corrected
abbrev LogOnRightRay := @proposition_6_1_15
abbrev ConstantDirect := @exercise_6_1_1_a
abbrev LinearDirect := @exercise_6_1_1_b
abbrev CubicDirect := @exercise_6_1_1_c
abbrev ReciprocalDirect := @exercise_6_1_1_d
abbrev RootDirect := @exercise_6_1_1_e
abbrev ThreeTestsExercise := @exercise_6_1_3

end
end Bridger.RealAnalysisConstructive.Chapter06
