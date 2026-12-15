import Bridger.RealAnalysisConstructive.Chapter00.Introduction
import Bridger.RealAnalysisConstructive.Chapter05.Primitives
import Bridger.RealAnalysisConstructive.Chapter04.Extension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Filter Topology Chapter04 Chapter05

variable {S T : Set ℝ} {f g k : ℝ → ℝ} {a b x y e d M : ℝ}

theorem p202_l04 : HasDerivAt f b a ↔
    Tendsto (fun h => (f (a+h)-f a)/h) (𝓝[≠] 0) (𝓝 b) := by
  simp only [hasDerivAt_iff_tendsto_slope_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

def definition_6_1_1 (f : ℝ → ℝ) (x y : ℝ) := (f y-f x)/(y-x)
abbrev dq := definition_6_1_1

theorem p202_l25 (f : ℝ → ℝ) (x h : ℝ) : dq f x (x+h) = (f (x+h)-f x)/h := by
  simp [dq,definition_6_1_1]

theorem p202_l42 (f g : ℝ → ℝ) (x y : ℝ) :
    f y-f x = g x*(y-x)+(dq f x y-g x)*(y-x) := by
  by_cases h : y = x
  · simp [h]
  have := sub_ne_zero.mpr h
  unfold dq definition_6_1_1
  field_simp; ring

def definition_6_1_2 (r : ℝ → ℝ → ℝ) (S : Set ℝ) :=
  ∀ e > 0, ∃ d > 0, ∀ x ∈ S, ∀ y ∈ S, y ≠ x → |y-x| < d → |r x y| ≤ e
abbrev Small := definition_6_1_2

def proposition_6_1_3_1 (f g : ℝ → ℝ) (S : Set ℝ) :=
  ∀ e > 0, ∃ d > 0, ∀ x ∈ S, ∀ h, x+h ∈ S → h ≠ 0 → |h| < d →
    |(f (x+h)-f x)/h-g x| ≤ e

def definition_6_1_9 (f g : ℝ → ℝ) (S : Set ℝ) (e d : ℝ) :=
  0 < d ∧ ∀ x ∈ S, ∀ y ∈ S, y ≠ x → |y-x| < d → |dq f x y-g x| ≤ e
abbrev DR := definition_6_1_9

def proposition_6_1_3_2 (f g : ℝ → ℝ) (S : Set ℝ) :=
  ∀ e > 0, ∃ d, DR f g S e d

abbrev definition_6_1_4 := proposition_6_1_3_2
abbrev UD := definition_6_1_4

def proposition_6_1_3_3 (f g : ℝ → ℝ) (S : Set ℝ) :=
  ∃ r, Small r S ∧ ∀ x ∈ S, ∀ y ∈ S, y ≠ x →
    f y-f x = g x*(y-x)+r x y*(y-x)

theorem proposition_6_1_3 :
    (proposition_6_1_3_1 f g S ↔ UD f g S) ∧ (UD f g S ↔ proposition_6_1_3_3 f g S) := by
  refine ⟨⟨?_,?_⟩,⟨fun h => ⟨_,h,fun x _ y _ _ => p202_l42 f g x y⟩,?_⟩⟩
  · intro h e p
    obtain ⟨d,q,r⟩ := h e p
    refine ⟨d,q,fun x i y j n t => ?_⟩
    simpa [dq,definition_6_1_1] using r x i (y-x) (by simpa) (sub_ne_zero.mpr n) t
  · intro h e p
    obtain ⟨d,q,r⟩ := h e p
    refine ⟨d,q,fun x i u j n t => ?_⟩
    rw [← p202_l25]; exact r x i _ j (by simp [n]) (by simpa)
  · rintro ⟨r,h,w⟩ e p
    obtain ⟨d,q,k⟩ := h e p
    refine ⟨d,q,fun x i y j n t => ?_⟩
    have z : dq f x y-g x = r x y := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr n)
      linarith [w x i y j n,p202_l42 f g x y]
    rw [z]; exact k x i y j n t

theorem remark_6_1_8 : UD f g S ↔ ∃ F : ℝ → ℝ → ℝ,
    (∀ x ∈ S, F x x = g x) ∧ (∀ x ∈ S, ∀ y ∈ S, f y-f x = F x y*(y-x)) ∧
    Small (fun x y => F x y-F x x) S := by
  constructor
  · intro h
    refine ⟨fun x y => if y = x then g x else dq f x y,by simp,?_,?_⟩
    · intro x _ y _
      dsimp only
      split
      · next n => simp [n]
      · linarith [p202_l42 f g x y]
    · intro e p
      obtain ⟨d,q,r⟩ := h e p
      exact ⟨d,q,fun x i y j n t => by simpa [n] using r x i y j n t⟩
  · rintro ⟨F,u,v,w⟩
    apply proposition_6_1_3.2.mpr
    refine ⟨_,w,fun x i y j _ => ?_⟩
    rw [v x i y j,u x i]; ring

theorem p204_l77 (h : DR f g S e d) (p : 0 < a) (t : a ≤ d) : DR f g S e a :=
  ⟨p,fun x i y j n z => h.2 x i y j n (z.trans_le t)⟩

theorem p205_l03 (p : 0 < e) (d : ℝ) :
    ∃ r > d, DR (fun _ => 0) (fun _ => 0) S e r :=
  ⟨|d|+1,by linarith [le_abs_self d],by positivity,by simp [dq,definition_6_1_1,p.le]⟩

lemma restrictD (h : UD f g S) (t : T ⊆ S) : UD f g T := by
  intro e p
  obtain ⟨d,q,k⟩ := h e p
  exact ⟨d,q,fun x i y j => k x (t i) y (t j)⟩

lemma replaceD {F G : ℝ → ℝ} (h : UD f g S) (u : EqOn f F S) (v : EqOn g G S) :
    UD F G S := by
  intro e p
  obtain ⟨d,q,k⟩ := h e p
  refine ⟨d,q,fun x i y j n t => ?_⟩
  simpa only [dq,definition_6_1_1,u i,u j,v i] using k x i y j n t

theorem p205_l05 (f g k : ℝ → ℝ) (x y : ℝ) :
    |g x-k x| ≤ |dq f x y-g x|+|dq f x y-k x| := by
  rw [abs_sub_comm (dq f x y) (g x)]
  exact abs_sub_le _ _ _

def Crowded (S : Set ℝ) :=
  ∀ x ∈ S, ∀ d > 0, ∃ y ∈ S, y ≠ x ∧ |y-x| < d

theorem proposition_6_1_10 (s : Crowded S) (u : UD f g S) (v : UD f k S) : EqOn g k S := by
  intro x i
  by_contra n
  have p := abs_pos.mpr (sub_ne_zero.mpr n)
  obtain ⟨d,q,r⟩ := u _ (show 0 < |g x-k x|/3 by positivity)
  obtain ⟨b,t,w⟩ := v _ (show 0 < |g x-k x|/3 by positivity)
  obtain ⟨y,j,h,l⟩ := s x i _ (lt_min q t)
  linarith [p205_l05 f g k x y,r x i y j h (lt_min_iff.mp l).1,w x i y j h (lt_min_iff.mp l).2]

theorem p205_l38 (f : ℝ → ℝ) (x y : ℝ) : dq f x y = dq f y x := by
  unfold dq definition_6_1_1
  rw [← neg_sub (f x) (f y),← neg_sub x y,neg_div_neg_eq]

theorem exercise_6_1_10_reverse (p : 0 < e) (h : DR f g S (e/2) d) : Radius g S e d := by
  refine ⟨h.1,fun x i y j t => ?_⟩
  by_cases n : x = y
  · simp [n,p.le]
  have k := h.2 y j x i n t
  rw [p205_l38 f y x] at k
  have z := h.2 x i y j (Ne.symm n) (by rwa [abs_sub_comm])
  rw [abs_sub_comm] at z
  linarith [abs_sub_le (g x) (dq f x y) (g y)]

theorem proposition_6_1_11 (u : UD f g S) : UC g S := by
  intro e p
  obtain ⟨d,h⟩ := u _ (half_pos p)
  exact ⟨d,exercise_6_1_10_reverse p h⟩

theorem corollary_6_1_12 (u : UD f g (Icc a b)) : ∃ B, ∀ x ∈ Icc a b, |g x| ≤ B :=
  corollary_4_1_20 (proposition_6_1_11 u)

lemma remBound (h : DR f g S e d) (i : x ∈ S) (j : y ∈ S) (t : |y-x| < d) :
    |f y-f x-g x*(y-x)| ≤ e*|y-x| := by
  by_cases n : y = x
  · simp [n]
  rw [p202_l42 f g x y,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (h.2 x i y j n t) (abs_nonneg _)

lemma ofRem (p : 0 < d) (r : ∀ x ∈ S, ∀ y ∈ S, |y-x| < d →
    |f y-f x-g x*(y-x)| ≤ e*|y-x|) : DR f g S e d := by
  refine ⟨p,fun x i y j n t => ?_⟩
  have l := r x i y j t
  rw [p202_l42 f g x y,add_sub_cancel_left,abs_mul] at l
  exact le_of_mul_le_mul_right l (abs_pos.mpr (sub_ne_zero.mpr n))

theorem p205_l48_corrected (h : DR f g S 1 d) (b : ∀ x ∈ S, |g x| ≤ M)
    (i : x ∈ S) (j : y ∈ S) (t : |y-x| < d) : |f y-f x| ≤ (M+1)*|y-x| := by
  have w := abs_sub_le (f y-f x) (g x*(y-x)) 0
  simp only [sub_zero,abs_mul] at w
  linarith [remBound h i j t,mul_le_mul_of_nonneg_right (b x i) (abs_nonneg (y-x))]

theorem proposition_6_1_13 (u : UD f g S) (b : ∀ x ∈ S, |g x| ≤ M) : UC f S := by
  intro e p
  obtain ⟨d,h⟩ := u 1 one_pos
  have m : 0 < |M|+1 := by positivity
  refine ⟨min d (e/(|M|+1)),lt_min h.1 (div_pos p m),fun y j x i t => ?_⟩
  obtain ⟨l,r⟩ := lt_min_iff.mp t
  rw [lt_div_iff₀ m,mul_comm] at r
  exact (p205_l48_corrected h (fun x i => (b x i).trans (le_abs_self M)) i j l).trans r.le

theorem p205_l48_counterexample :
    UD id (fun _ => 0) {0,1} ∧ DR id (fun _ => 0) {0,1} 1 2 ∧
    (∀ x ∈ ({0,1} : Set ℝ), |(0:ℝ)| ≤ 0) ∧
    ¬ |dq id 0 1| < 0+1 := by
  refine ⟨?_,⟨by norm_num,fun x _ y _ n _ => by simp [dq,definition_6_1_1,div_self (sub_ne_zero.mpr n)]⟩,
    by simp,by norm_num [dq,definition_6_1_1]⟩
  intro e _
  refine ⟨1,one_pos,fun x i y j n t => ?_⟩
  simp only [mem_insert_iff,mem_singleton_iff] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> norm_num at *

lemma withinD (u : UD f g S) (i : x ∈ S) : HasDerivWithinAt f (g x) S x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds]
  intro e p
  obtain ⟨d,q,r⟩ := u _ (half_pos p)
  refine ⟨d,q,fun y j t => ?_⟩
  rw [Real.dist_eq] at t
  simpa only [Real.dist_eq,slope_def_field,dq,definition_6_1_1] using
    (r x i y j.1 j.2 t).trans_lt (half_lt_self p)

lemma continuousD (u : UD f g S) : ContinuousOn f S :=
  fun _ i => (withinD u i).continuousWithinAt

theorem exercise_6_1_4 (u : UD f g (Ioo a b)) (i : x ∈ Ioo a b) :
    Tendsto (fun h => (f (x+h)-f x)/h) (𝓝[≠] 0) (𝓝 (g x)) :=
  p202_l04.mp ((withinD u i).hasDerivAt (isOpen_Ioo.mem_nhds i))

lemma meshSlope (s : OrdConnected S) (u : UD f g S) (i : x ∈ S) (j : y ∈ S)
    (n : y ≠ x) (w : ∀ t ∈ uIcc x y, g t ∈ Icc a b) : dq f x y ∈ Icc a b := by
  choose! δ h using u
  have sub : uIcc x y ⊆ S := s.uIcc_subset i j
  apply Chapter00.p015_l27 (min x y) (max x y) f g δ a b _ w x y left_mem_uIcc right_mem_uIcc n.symm
  intro e p
  have r : DR f g S e (δ e) := h e p
  refine ⟨r.1,fun v l z k o t => ?_⟩
  simpa [abs_of_nonneg (sub_nonneg.mpr o)] using
    remBound r (sub l) (sub k) (by rwa [abs_of_nonneg (sub_nonneg.mpr o)])

theorem exercise_6_1_10 (s : OrdConnected S) (u : UD f g S) (h : Radius g S e d) :
    DR f g S e d := by
  refine ⟨h.1,fun x i y j n t => ?_⟩
  have l := meshSlope (a := g x-e) (b := g x+e) s u i j n (by
    intro z k
    have r := h.2 z (s.uIcc_subset i j k) x i (by
      rcases mem_uIcc.mp k with k|k <;> exact abs_lt.mpr
        ⟨by linarith [(abs_lt.mp t).1,(abs_lt.mp t).2,k.1,k.2],by linarith [(abs_lt.mp t).1,(abs_lt.mp t).2,k.1,k.2]⟩)
    exact ⟨by linarith [(abs_le.mp r).1],by linarith [(abs_le.mp r).2]⟩)
  exact abs_le.mpr ⟨by linarith [l.1],by linarith [l.2]⟩

-- External comparison: no mean-value point is used in the preceding mesh argument.
lemma fromWithin (s : OrdConnected S) (u : ∀ x ∈ S, HasDerivWithinAt f (g x) S x)
    (k : UC g S) : UD f g S := by
  have aux {x y} (i : x ∈ S) (j : y ∈ S) (o : x < y) :
      ∃ z ∈ Ioo x y, g z = dq f x y := by
    have sub := s.out i j
    exact exists_hasDerivAt_eq_slope f g o (fun z l => ((u z (sub l)).mono sub).continuousWithinAt)
      (fun z l => (u z (sub (Ioo_subset_Icc_self l))).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds l.1 l.2) (Ioo_subset_Icc_self.trans sub)))
  intro e p
  obtain ⟨d,q,r⟩ := k e p
  refine ⟨d,q,fun x i y j n t => ?_⟩
  rcases lt_or_gt_of_ne n with o|o
  · obtain ⟨z,l,w⟩ := aux j i o
    rw [p205_l38,← w]
    exact r z (s.out j i (Ioo_subset_Icc_self l)) x i (abs_lt.mpr
      ⟨by linarith [l.1,(abs_lt.mp t).1],by linarith [l.2]⟩)
  · obtain ⟨z,l,w⟩ := aux i j o
    rw [← w]
    exact r z (s.out i j (Ioo_subset_Icc_self l)) x i (abs_lt.mpr
      ⟨by linarith [l.1],by linarith [l.2,(abs_lt.mp t).2]⟩)

lemma smoothD (s : OrdConnected S) (u : ∀ x ∈ S, HasDerivAt f (g x) x)
    (k : UC g S) : UD f g S :=
  fromWithin s (fun x i => (u x i).hasDerivWithinAt) k

abbrev ClassicalIncrement := @p202_l04
abbrev DifferenceQuotient := @definition_6_1_1
abbrev IncrementSubstitution := @p202_l25
abbrev SecantRemainder := @p202_l42
abbrev UniformDiagonalLimit := @definition_6_1_2
abbrev IncrementTest := @proposition_6_1_3_1
abbrev DerivativeRadius := @definition_6_1_9
abbrev PairTest := @proposition_6_1_3_2
abbrev UniformDerivative := @definition_6_1_4
abbrev LinearizationTest := @proposition_6_1_3_3
abbrev ThreeDerivativeTests := @proposition_6_1_3
abbrev DiagonalFactorization := @remark_6_1_8
abbrev ShrinkDerivativeRadius := @p204_l77
abbrev NoLargestRadius := @p205_l03
abbrev TwoSecantErrors := @p205_l05
abbrev UniqueUniformDerivative := @proposition_6_1_10
abbrev SecantSymmetry := @p205_l38
abbrev DerivativeContinuityBudget := @exercise_6_1_10_reverse
abbrev DerivativeUniform := @proposition_6_1_11
abbrev ClosedDerivativeBound := @corollary_6_1_12
abbrev LocalSecantBound := @p205_l48_corrected
abbrev BoundedDerivativeContinuity := @proposition_6_1_13
abbrev UnitBudgetEquality := @p205_l48_counterexample
abbrev InteriorDerivative := @exercise_6_1_4
abbrev TransferDerivativeRadius := @exercise_6_1_10

end
end Bridger.RealAnalysisConstructive.Chapter06
