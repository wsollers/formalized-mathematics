import Bridger.RealAnalysisConstructive.Chapter05.Comparison

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Chapter04

variable {a b m M n N : ℝ} {f g : ℝ → ℝ}

theorem exercise_5_1_7_a_hint (o : a ≤ b) (u : UC f (Icc a b)) (v : UC g (Icc a b))
    (z : area g a b = 0) (m M : ℝ) :
    area (fun x => f x*g x) a b =
      1/2*area (fun x => (2*f x-M-m)*g x) a b := by
  have t : ContinuousOn (fun x => f x*g x) (Icc a b) := (ucCont u).mul (ucCont v)
  rw [show (fun x => (2*f x-M-m)*g x) = fun x => 2*(f x*g x)-(M+m)*g x by funext; ring,
    areaSub o (f := fun x => 2*(f x*g x)) (g := fun x => (M+m)*g x) (continuousOn_const.mul t) (continuousOn_const.mul (ucCont v)),
    areaScale o t,areaScale o (ucCont v),z]; ring
abbrev CenteredMercerIdentity := @exercise_5_1_7_a_hint

theorem exercise_5_1_7_a (o : a ≤ b) (u : UC f (Icc a b)) (v : UC g (Icc a b))
    (i : BetweenBounds f a b m M) (z : area g a b = 0) :
    |area (fun x => f x*g x) a b| ≤ 1/2*(M-m)*area (fun x => |g x|) a b := by
  have c := ucCont u
  have d := ucCont v
  have h : ContinuousOn (fun x => (2*f x-M-m)*g x) (Icc a b) := by fun_prop
  rw [exercise_5_1_7_a_hint o u v z m M,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    mul_assoc,← areaScale o d.abs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (areaAbs o h).trans
  apply areaMono o h.abs (continuousOn_const.mul d.abs)
  intro x j
  rw [abs_mul]
  obtain ⟨l,r⟩ := i x j
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
abbrev MercerLemma := @exercise_5_1_7_a

def p189_l28 (f : ℝ → ℝ) (a b : ℝ) := area f a b/(b-a)
abbrev MeanValue := p189_l28

theorem exercise_5_1_7_b_hint (o : a < b) (v : UC g (Icc a b)) :
    UC (fun x => g x-MeanValue g a b) (Icc a b) ∧
      area (fun x => g x-MeanValue g a b) a b = 0 := by
  refine ⟨exercise_4_1_2_difference v (constantUC _ _),?_⟩
  rw [areaSub o.le (ucCont v) continuousOn_const,areaConst,MeanValue,p189_l28,
    div_mul_cancel₀ _ (sub_ne_zero.mpr o.ne'),sub_self]
abbrev CenteredMeanZero := @exercise_5_1_7_b_hint

lemma mercerOne (o : a < b) (u : UC f (Icc a b)) (v : UC g (Icc a b))
    (i : BetweenBounds f a b m M) :
    |MeanValue (fun x => f x*g x) a b-MeanValue f a b*MeanValue g a b| ≤
      1/2*((M-m)*area (fun x => |g x-MeanValue g a b|) a b)/(b-a) := by
  obtain ⟨t,z⟩ := exercise_5_1_7_b_hint o v
  have w := exercise_5_1_7_a o.le u t i z
  rw [show (fun x => f x*(g x-MeanValue g a b)) =
      fun x => f x*g x-MeanValue g a b*f x by funext; ring,
    areaSub o.le (f := fun x => f x*g x) (g := fun x => MeanValue g a b*f x) ((ucCont u).mul (ucCont v)) (continuousOn_const.mul (ucCont u)),
    areaScale o.le (ucCont u),mul_assoc] at w
  rw [show MeanValue (fun x => f x*g x) a b-MeanValue f a b*MeanValue g a b =
      (area (fun x => f x*g x) a b-MeanValue g a b*area f a b)/(b-a) by
        unfold MeanValue p189_l28; ring,
    abs_div,abs_of_pos (sub_pos.mpr o)]
  exact div_le_div_of_nonneg_right w (sub_nonneg.mpr o.le)

theorem exercise_5_1_7_b_corrected (o : a < b) (u : UC f (Icc a b)) (v : UC g (Icc a b))
    (i : BetweenBounds f a b m M) (j : BetweenBounds g a b n N) :
    |MeanValue (fun x => f x*g x) a b-MeanValue f a b*MeanValue g a b| ≤
    1/2*min ((M-m)*area (fun x => |g x-MeanValue g a b|) a b)
      ((N-n)*area (fun x => |f x-MeanValue f a b|) a b)/(b-a) := by
  have t := mercerOne o u v i
  have w := mercerOne o v u j
  rw [show (fun x => g x*f x) = fun x => f x*g x by funext; ring,
    mul_comm (MeanValue g a b)] at w
  rcases le_total ((M-m)*area (fun x => |g x-MeanValue g a b|) a b)
      ((N-n)*area (fun x => |f x-MeanValue f a b|) a b) with r|r
  · rw [min_eq_left r]; exact t
  · rw [min_eq_right r]; exact w
abbrev NormalizedMercerBound := @exercise_5_1_7_b_corrected

theorem exercise_5_1_7_b_counterexample :
    UC (fun x => x) (Icc 0 (1/4)) ∧ BetweenBounds (fun x => x) 0 (1/4) 0 (1/4) ∧
    |MeanValue (fun x => x*x) 0 (1/4)-MeanValue (fun x => x) 0 (1/4)^2| >
    1/2*((1/4-0)*area (fun x => |x-MeanValue (fun x => x) 0 (1/4)|) 0 (1/4)) := by
  have t : MeanValue (fun x => x) 0 (1/4) = 1/8 := by
    norm_num [MeanValue,p189_l28,exercise_5_1_4_id]
  have r := summary_5_1_13_1 (by norm_num : (0:ℝ) ≤ 1/4)
    (f := fun x => |x-1/8|) (contUC (by fun_prop)) (L := 0) (U := 1/8)
    (fun x j => ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [j.1],by linarith [j.2]⟩⟩)
  refine ⟨contUC continuousOn_id,fun _ j => j,?_⟩
  rw [t,show (fun x : ℝ => x*x) = fun x => x^2 by funext; ring]
  norm_num [MeanValue,p189_l28,exercise_5_1_4_sq]
  linarith [r.2]
abbrev ShortIntervalMercerFailure := @exercise_5_1_7_b_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter05
