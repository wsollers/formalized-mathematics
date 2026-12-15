import Bridger.RealAnalysisConstructive.Chapter02.Logarithms
import Bridger.RealAnalysisConstructive.Chapter03.Sequences
import Mathlib.Topology.Instances.RealVectorSpace

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter02

variable {S T : Set ℝ} {f g : ℝ → ℝ} {a b c d e K L : ℝ}

def Radius (f : ℝ → ℝ) (S : Set ℝ) (e d : ℝ) :=
  0 < d ∧ ∀ x ∈ S, ∀ y ∈ S, |x-y| < d → |f x-f y| ≤ e

def definition_4_1_3 (f : ℝ → ℝ) (S : Set ℝ) :=
  ∀ e > 0, ∃ d, Radius f S e d
abbrev UC := definition_4_1_3

theorem p156_l04 : UC f S ↔ UniformContinuousOn f S := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h e p
    obtain ⟨d,q,k⟩ := h _ (half_pos p)
    exact ⟨d,q,fun x i y j t => (k x i y j t).trans_lt (half_lt_self p)⟩
  · intro h e p
    obtain ⟨d,q,k⟩ := h e p
    exact ⟨d,q,fun x i y j t => (k x i y j t).le⟩

lemma restrictUC (h : UC f T) (sub : S ⊆ T) : UC f S :=
  p156_l04.mpr ((p156_l04.mp h).mono sub)

lemma constantUC (c : ℝ) (S : Set ℝ) : UC (fun _ => c) S :=
  restrictUC (p156_l04.mpr (uniformContinuousOn_univ.mpr uniformContinuous_const)) (subset_univ _)

lemma replaceUC (h : UC f S) (k : EqOn f g S) : UC g S := by
  intro e p
  obtain ⟨d,q,r⟩ := h e p
  refine ⟨d,q,fun x i y j t => ?_⟩
  rw [← k i,← k j]; exact r x i y j t

theorem remark_4_1_4 (h : Radius f S e d) : Radius f S e (d/2) ∧ d/2 ≠ d :=
  ⟨⟨half_pos h.1,fun x i y j t => h.2 x i y j (t.trans (half_lt_self h.1))⟩,
    (half_lt_self h.1).ne⟩

theorem remark_4_1_5 (h : UC f S) (p : 0 < e) :
    ∃ d > 0, ∀ x ∈ S, ∀ y ∈ S, |x-y| < d → |f x-f y| < e := by
  obtain ⟨d,q,r⟩ := h _ (half_pos p)
  exact ⟨d,q,fun x i y j t => (r x i y j t).trans_lt (half_lt_self p)⟩

def Lip (f : ℝ → ℝ) (S : Set ℝ) (K : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K*|x-y|

theorem exercise_4_1_4 (k : 0 < K) (h : Lip f S K) : UC f S := by
  intro e p
  refine ⟨e/K,div_pos p k,fun x i y j t => (h x i y j).trans ?_⟩
  rw [mul_comm]; exact ((lt_div_iff₀ k).mp t).le

theorem proposition_4_1_6 (k : 0 < K)
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| < K*|x-y|) : UC f S :=
  exercise_4_1_4 k fun x i y j => (h x i y j).le

theorem p157_l09 (x : ℝ) : ¬ |f x-f x| < K*|x-x| := by simp

theorem p157_l10 (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
    L*(y-x) ≤ f y-f x ∧ f y-f x ≤ K*(y-x)) : Lip f S (max |L| |K|) := by
  have aux (x) (i : x ∈ S) (y) (j : y ∈ S) (o : x ≤ y) :
      |f y-f x| ≤ max |L| |K| * |y-x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr o)]
    obtain ⟨u,v⟩ := h x i y j o
    apply abs_le.mpr
    constructor
    · rw [← neg_mul]; exact le_trans (mul_le_mul_of_nonneg_right
        (by linarith [neg_le_abs L,le_max_left |L| |K|]) (sub_nonneg.mpr o)) u
    · exact v.trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_max_right _ _)) (sub_nonneg.mpr o))
  intro x i y j
  rcases le_total x y with o|o
  · rw [abs_sub_comm,abs_sub_comm x]; exact aux x i y j o
  · exact aux y j x i o

theorem p157_l12_counterexample :
    (-2:ℝ)*(1-0) ≤ -2 ∧ (-2:ℝ) ≤ 1*(1-0) ∧ ¬ |(-2:ℝ)| ≤ 1*|1-0| := by norm_num

theorem exercise_4_1_5 (l : 0 < L) (k : 0 < K)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      L*(y-x) ≤ f y-f x ∧ f y-f x ≤ K*(y-x)) : UC f S :=
  exercise_4_1_4 (lt_max_of_lt_left (abs_pos.mpr l.ne')) (p157_l10 h)

theorem example_4_1_7 (u : 2*|a| ≤ K) (v : 2*|b| ≤ K) (k : 0 < K)
    (p : 0 < e) (q : 0 < d) (r : d ≤ e/K) :
    Radius (fun x => x^2) (Icc a b) e d := by
  have aux (x) (i : x ∈ Icc a b) : |x| ≤ K/2 :=
    abs_le.mpr ⟨by linarith [i.1,neg_le_abs a],by linarith [i.2,le_abs_self b]⟩
  refine ⟨q,fun x i y j t => ?_⟩
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le x y).trans
    (show |x|+|y| ≤ K by linarith [aux x i,aux y j])) (abs_nonneg _)).trans
      ((lt_div_iff₀ k).mp (t.trans_le r)).le

theorem p157_l17_counterexample :
    ¬ |(1:ℝ)^2-1^2| < 2*|1-1| := by norm_num

theorem p157_l18 (a b : ℝ) : UC (fun x => x^2) (Icc a b) := by
  let K := 2*(|a|+|b|)+1
  have k : 0 < K := by unfold K; positivity
  intro e p
  exact ⟨_,example_4_1_7 (by unfold K; linarith [abs_nonneg b])
    (by unfold K; linarith [abs_nonneg a]) k p (div_pos p k) le_rfl⟩
abbrev squareUC := @p157_l18

theorem proposition_4_1_8_1 (p : 0 < a) (b c : ℝ) : UC (fun x => a^x) (Icc b c) := by
  have h : Lip (fun x : ℝ => a^x) (Icc b c) (max |lowerExp a b| |upperExp a c|) :=
    p157_l10 fun _ i _ j o => proposition_2_3_19 p i.1 o j.2
  apply exercise_4_1_4 (show 0 < max |lowerExp a b| |upperExp a c| + 1 by positivity)
  exact fun x i y j => (h x i y j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

theorem example_4_1_10_id (S : Set ℝ) : UC (fun x => x) S :=
  fun e p => ⟨e,p,fun _ _ _ _ t => t.le⟩

theorem p157_l38 (x y : ℝ) : |y^2-x^2| = |y+x| * |y-x| := by
  rw [← abs_mul]; congr 1; ring

theorem p158_l06 (x : ℝ) (q : 0 < d) :
    1 < (x+d/2)^2-x^2 ↔ 2/(2*d)-d/4 < x := by
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity : 0 < 2*d)]
  constructor <;> intro h <;> nlinarith

theorem example_4_1_10 : ¬ UC (fun x => x^2) univ := by
  intro h
  obtain ⟨d,q,r⟩ := h 1 one_pos
  let x := 2/(2*d)-d/4+1
  have t := r (x+d/2) trivial x trivial (by
    rw [add_sub_cancel_left,abs_of_pos (half_pos q)]; exact half_lt_self q)
  exact (not_lt_of_ge (abs_le.mp t).2) ((p158_l06 x q).mpr (lt_add_one _))

abbrev UniformContinuity := @definition_4_1_3
abbrev MetricUniformity := @p156_l04
abbrev SmallerRadius := @remark_4_1_4
abbrev PointIndependentStrictRadius := @remark_4_1_5
abbrev LipschitzRadius := @exercise_4_1_4
abbrev StrictLipschitzImpliesUniform := @proposition_4_1_6
abbrev DiagonalStrictness := @p157_l09
abbrev SignedSlopeBound := @p157_l10
abbrev NegativeSlopeObstruction := @p157_l12_counterexample
abbrev PositiveSlopesUniform := @exercise_4_1_5
abbrev SquareRadius := @example_4_1_7
abbrev StrictSquareObstruction := @p157_l17_counterexample
abbrev FiniteSquareUniform := @p157_l18
abbrev ExponentialUniform := @proposition_4_1_8_1
abbrev IdentityUniform := @example_4_1_10_id
abbrev SquareFactorization := @p157_l38
abbrev SquareEscapeThreshold := @p158_l06
abbrev SquareNotUniform := @example_4_1_10
end
end Bridger.RealAnalysisConstructive.Chapter04
