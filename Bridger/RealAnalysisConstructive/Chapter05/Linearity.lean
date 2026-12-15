import Bridger.RealAnalysisConstructive.Chapter05.Order
import Bridger.RealAnalysisConstructive.Chapter05.Fermat
import Bridger.RealAnalysisConstructive.Chapter05.Mercer
import Bridger.RealAnalysisConstructive.Chapter04.Amalgamation

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Filter Topology Chapter04

variable {a b c d e L U : ℝ} {f g h : ℝ → ℝ}

def lin (r s : ℝ) (f g : ℝ → ℝ) (x : ℝ) := r*f x+s*g x

theorem p192_l16 (u : UC f (Icc a b)) (v : UC g (Icc a b)) (r s : ℝ) :
    UC (lin r s f g) (Icc a b) :=
  proposition_4_1_11_1 (proposition_4_1_11_2 u r) (proposition_4_1_11_2 v s)
abbrev UniformLinearCombination := @p192_l16

theorem p192_l20 (p x : ℕ → ℝ) (n : ℕ) (r s : ℝ) (f g : ℝ → ℝ) :
    RiemannSum (lin r s f g) p x n = r*RiemannSum f p x n+s*RiemannSum g p x n := by
  simp only [RiemannSum,definition_5_1_8,weighted,lin,add_mul,mul_assoc,sum_add_distrib,mul_sum]
abbrev LinearTaggedSum := @p192_l20

theorem p192_l17 (o : a ≤ b) (u : UC f (Icc a b)) (v : UC g (Icc a b))
    (r s : ℝ) (q : 0 < e) :
    ∃ n : ℕ, 0 < n ∧ ∀ F ∈ ({f,g,lin r s f g} : Set (ℝ → ℝ)),
      |area F a b-RiemannSum F (grid a b n) (right (grid a b n)) n| ≤ e*(b-a) := by
  have w := p192_l16 u v r s
  obtain ⟨x,X⟩ := u e q
  obtain ⟨y,Y⟩ := v e q
  obtain ⟨z,Z⟩ := w e q
  obtain ⟨n,t,m,_⟩ := p161_l26 o (lt_min X.1 (lt_min Y.1 Z.1))
  obtain ⟨P,D⟩ := p184_l39 o t
  have T : Tags (grid a b n) (right (grid a b n)) n := fun i k => ⟨P.2.2 i k,le_rfl⟩
  refine ⟨n,t,?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  obtain ⟨i,j⟩ := lt_min_iff.mp m
  obtain ⟨k,l⟩ := lt_min_iff.mp j
  rintro F (rfl|rfl|rfl)
  · exact summary_5_1_13_3 u P T X (fun i' _ => by rw [D]; exact i)
  · exact summary_5_1_13_3 v P T Y (fun i' _ => by rw [D]; exact k)
  · exact summary_5_1_13_3 w P T Z (fun i' _ => by rw [D]; exact l)
abbrev SharedRightMesh := @p192_l17

theorem p192_l29_counterexample : UC (fun _ => 1) (Icc 0 0) ∧
    Partition 0 0 1 (grid 0 0 1) ∧ Short (grid 0 0 1) 1 1 ∧
    Radius (fun _ => 1) (Icc 0 0) 1 1 ∧
    ¬ |area (fun _ => 1) 0 0-RiemannSum (fun _ => 1) (grid 0 0 1)
      (right (grid 0 0 1)) 1| < 1*(0-0) := by
  refine ⟨constantUC _ _,(p184_l39 le_rfl one_pos).1,?_,?_,?_⟩
  · simp [Short,stepSize,grid]
  · simp [Radius]
  · simpa only [sub_self,mul_zero,not_lt] using
      abs_nonneg (area (fun _ => 1) 0 0-RiemannSum (fun _ => 1) (grid 0 0 1)
        (right (grid 0 0 1)) 1)
abbrev StrictSampleFailure := @p192_l29_counterexample

theorem p192_l30 (o : a ≤ b) (u : UC f (Icc a b)) (v : UC g (Icc a b))
    (r s : ℝ) (q : 0 < e) :
    |area (lin r s f g) a b-(r*area f a b+s*area g a b)| ≤ e*(b-a)*(1+|r|+|s|) := by
  obtain ⟨n,_,t⟩ := p192_l17 o u v r s q
  let A (F : ℝ → ℝ) := RiemannSum F (grid a b n) (right (grid a b n)) n
  have k : |area (lin r s f g) a b-(r*A f+s*A g)| ≤ e*(b-a) := by
    simpa only [A,p192_l20] using t (lin r s f g) (by simp)
  have bound (F : ℝ → ℝ) (m : F ∈ ({f,g,lin r s f g} : Set (ℝ → ℝ))) (z : ℝ) :
      |z*(area F a b-A F)| ≤ |z| * (e*(b-a)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (t F m) (abs_nonneg _)
  obtain ⟨l,h⟩ := abs_le.mp k
  obtain ⟨i,j⟩ := abs_le.mp (bound f (by simp) r)
  obtain ⟨m,w⟩ := abs_le.mp (bound g (by simp) s)
  apply abs_le.mpr; constructor <;> linarith
abbrev LinearErrorBudget := @p192_l30

theorem p192_l77_counterexample :
    ¬ ∃ e > (0:ℝ), e < 1/((0-0)*(1+|(1:ℝ)|+|1|)) := by simpa using fun (x : ℝ) (h : 0 < x) => h.le
abbrev ZeroLengthBudgetFailure := @p192_l77_counterexample

theorem p192_l77_corrected (o : a ≤ b) (r s : ℝ) (q : 0 < e) :
    ∃ d > 0, d*(b-a)*(1+|r|+|s|) < e := by
  let D := (b-a)*(1+|r|+|s|)+1
  have z := sub_nonneg.mpr o
  have h : 0 < D := by unfold D; positivity
  have t := div_pos q h
  refine ⟨e/D,t,?_⟩
  have k := div_mul_cancel₀ e h.ne'
  unfold D at *; linarith
abbrev PositiveLinearBudget := @p192_l77_corrected

theorem proposition_5_2_10 (o : a ≤ b) (u : ContinuousOn f (Icc a b))
    (v : ContinuousOn g (Icc a b)) (r s : ℝ) :
    area (lin r s f g) a b = r*area f a b+s*area g a b := by
  by_contra h
  obtain ⟨d,q,t⟩ := p192_l77_corrected o r s (abs_pos.mpr (sub_ne_zero.mpr h))
  exact t.not_ge (p192_l30 o (contUC u) (contUC v) r s q)
abbrev IntegralLinearity := @proposition_5_2_10

theorem exercise_5_2_1 (o : a ≤ b) (p : b ≤ c) (u : UC f (Icc a b)) (v : UC g (Icc b c))
    (i : EqOn h f (Icc a b)) (j : EqOn h g (Icc b c)) :
    area h a c = area f a b+area g b c := by
  have k : f b = g b := (i ⟨o,le_rfl⟩).symm.trans (j ⟨le_rfl,p⟩)
  have w := proposition_4_2_21_1 o p u v
  have z : EqOn (splice f g b) h (Icc a c) := by
    intro x t
    rcases le_total x b with q|q
    · exact ((proposition_4_2_21_2 k).trans i.symm) ⟨t.1,q⟩
    · exact ((proposition_4_2_21_3 k).trans j.symm) ⟨q,t.2⟩
  rw [← p186_l103 (show b ∈ Icc a c from ⟨o,p⟩) (replaceUC w z),
    ← areaCongr o (ucCont u) i.symm,← areaCongr p (ucCont v) j.symm]
abbrev IntegralAmalgamation := @exercise_5_2_1

theorem exercise_5_2_2 (k : UC f (uIcc a b)) (m : ∀ x ∈ uIcc a b, 0 ≤ f x) :
    |area f a b| = area f (min a b) (max a b) :=
  lemma_5_2_8 (p156_l04.mp k).continuousOn m
abbrev AbsoluteOrientationExercise := @exercise_5_2_2

theorem exercise_5_2_3 (o : a ≤ b) (k : UC f (Icc a b)) :
    |area f a b| ≤ area (fun x => |f x|) a b := areaAbs o (ucCont k)
abbrev IntegralTriangle := @exercise_5_2_3

theorem exercise_5_2_4 (o : a ≤ b) (u : UC g (Icc a b)) (v : UC f (Icc a b))
    (w : UC h (Icc a b)) (r : ∀ x ∈ Icc a b, f x ∈ Icc (g x) (h x)) :
    area f a b ∈ Icc (area g a b) (area h a b) :=
  corollary_5_2_6 o (ucCont u) (ucCont v) (ucCont w) r
abbrev IntegralOrderExercise := @exercise_5_2_4

def p193_l14 (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  (∑ i ∈ range n, f (grid a b n (i+1)))/(n:ℝ)
abbrev RightAverage := p193_l14

theorem exercise_5_2_5_hint (o : a ≤ b) (f : ℝ → ℝ) {n : ℕ} (p : 0 < n) :
    RiemannSum f (grid a b n) (right (grid a b n)) n = RightAverage f a b n*(b-a) := by
  simp only [RightAverage,p193_l14,RiemannSum,definition_5_1_8,weighted,right,
    (p184_l39 o p).2,← sum_mul]; ring
abbrev AverageTimesLength := @exercise_5_2_5_hint

theorem p193_l19_counterexample : RightAverage (fun _ => 1) 0 2 1 = 1 ∧
    ∀ p x, Partition 0 2 1 p → RiemannSum (fun _ => 1) p x 1 = 2 := by
  refine ⟨by simp [RightAverage,p193_l14],fun p x h => ?_⟩
  simp [RiemannSum,definition_5_1_8,weighted,stepSize,h.1,h.2.1]
abbrev AverageNotTagged := @p193_l19_counterexample

def average (f : ℝ → ℝ) (a b : ℝ) := if a = b then f a else MeanValue f a b

theorem exercise_5_2_5_a (o : a ≤ b) (k : UC f (Icc a b)) :
    Tendsto (RightAverage f a b) atTop (𝓝 (average f a b)) := by
  rcases o.eq_or_lt with rfl|r
  · simp only [average,if_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n q
    simp [RightAverage,p193_l14,grid,nsmul_eq_mul,mul_div_cancel_left₀,
      show (n:ℝ) ≠ 0 by positivity]
  have t : Tendsto (fun n : ℕ => (b-a)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := p183_l78 r.le k (grid a b) (fun n => right (grid a b n))
    ((eventually_gt_atTop 0).mono fun n q => by
      have P := (p184_l39 r.le q).1
      exact ⟨P,fun i j => ⟨P.2.2 i j,le_rfl⟩⟩)
    (fun d q => by
      filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds q)] with n p j
      intro i _; rw [(p184_l39 r.le p).2]; exact j)
  rw [average,if_neg r.ne]
  apply (v.div_const (b-a)).congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [exercise_5_2_5_hint r.le f p,mul_div_cancel_right₀ _ (sub_pos.mpr r).ne']
abbrev LimitOfRightAverages := @exercise_5_2_5_a

theorem exercise_5_2_5_b (o : a ≤ b) (k : UC f (Icc a b)) (B : BetweenBounds f a b L U) :
    average f a b ∈ Icc L U := by
  rcases o.eq_or_lt with rfl|r
  · simpa [average] using B a ⟨le_rfl,le_rfl⟩
  rw [average,if_neg r.ne]
  have h := summary_5_1_13_1 r.le k B
  exact ⟨(le_div_iff₀ (sub_pos.mpr r)).mpr h.1,(div_le_iff₀ (sub_pos.mpr r)).mpr h.2⟩
abbrev AverageBetweenBounds := @exercise_5_2_5_b

end
end Bridger.RealAnalysisConstructive.Chapter05
