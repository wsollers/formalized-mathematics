import Bridger.RealAnalysisConstructive.Chapter06.Fundamental
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
variable {S : Set ℝ} {f g F G : ℝ → ℝ} {a b c x y p q : ℝ}

theorem proposition_6_3_19_corrected (o : a < b) (u : UD f F (Ico a b)) :
    ∃ g G, EqOn g f (Ico a b) ∧ EqOn G F (Ico a b) ∧ UD g G (Icc a b) ∧
    ∀ h H, EqOn h f (Ico a b) → EqOn H F (Ico a b) → UD h H (Icc a b) →
      EqOn h g (Icc a b) ∧ EqOn H G (Icc a b) := by
  have D := example_4_2_10_right o
  obtain ⟨M,_,k⟩ := p193_l33 (proposition_6_1_11 u) Ico_subset_Icc_self
  obtain ⟨g,G,v,h,l,w,_⟩ := exercise_6_1_9 D (proposition_6_1_13 u k) u
  exact ⟨g,G,h,l,w,fun _ _ X Y t => ⟨p168_l04 D (contUC (continuousD t)) v (X.trans h.symm),
    p168_l04 D (proposition_6_1_11 t) (proposition_6_1_11 w) (Y.trans l.symm)⟩⟩

theorem proposition_6_3_19_counterexample :
    UD (fun _ => 0) (fun _ => 0) (Icc 0 0) ∧ UD (fun _ => 1) (fun _ => 0) (Icc 0 0) ∧
    EqOn (fun _ => (0:ℝ)) (fun _ => 1) (Ico (0:ℝ) 0) ∧
    ¬ EqOn (fun _ => (0:ℝ)) (fun _ => 1) (Icc (0:ℝ) 0) :=
  ⟨restrictD (exercise_6_1_1_a _) (subset_univ _),restrictD (exercise_6_1_1_a _) (subset_univ _),
    by simp,fun h => zero_ne_one (h (left_mem_Icc.mpr le_rfl))⟩

lemma shiftD (u : UD f F S) (c : ℝ) : UD (fun x => f x+c) F S := by
  simpa using theorem_6_2_3_sum u (restrictD (exercise_6_1_1_a c) (subset_univ S))

theorem proposition_6_3_20 (o : a ≤ b) (p : b ≤ c) (u : UD f F (Icc a b)) (v : UD g G (Icc b c))
    (k : f b = g b) (w : F b = G b) :
    ∃ h H, UD h H (Icc a c) ∧ EqOn h f (Icc a b) ∧ EqOn H F (Icc a b) ∧
      EqOn h g (Icc b c) ∧ EqOn H G (Icc b c) := by
  let H := splice F G b
  have L : EqOn H F (Icc a b) := proposition_4_2_21_2 w
  have R : EqOn H G (Icc b c) := proposition_4_2_21_3 w
  have t := shiftD (theorem_6_3_1 ordConnected_Icc
    (proposition_4_2_21_1 o p (proposition_6_1_11 u) (proposition_6_1_11 v)) ⟨o,p⟩) (f b)
  refine ⟨_,H,t,?_,L,?_,R⟩
  · intro x i
    have A := corollary_6_3_5 ordConnected_Icc
      (replaceD (restrictD t (Icc_subset_Icc_right p)) (fun _ _ => rfl) L) u i (right_mem_Icc.mpr o)
    simp only [areaSelf] at A; linarith
  · intro x i
    have A := corollary_6_3_5 ordConnected_Icc
      (replaceD (restrictD t (Icc_subset_Icc_left o)) (fun _ _ => rfl) R) v i (left_mem_Icc.mpr p)
    simp only [areaSelf] at A; linarith

abbrev exercise_6_3_4 := @proposition_6_3_20

theorem p218_l29_counterexample : (0:ℝ) ≤ 1 ∧ ¬ (1-1/2:ℝ)^(0:ℝ) ≤ 1-(1/2:ℝ)^(0:ℝ) := by norm_num
abbrev p218_l29_corrected := @Chapter04.p162_l05

def phi (q u : ℝ) := (1-u)^q+u^q

theorem exercise_6_3_9_a_hint (h : 1 ≤ q) :
    (∀ x ∈ Ioo (0:ℝ) (1/2), HasDerivAt (phi q) (q*(x^(q-1)-(1-x)^(q-1))) x ∧
       q*(x^(q-1)-(1-x)^(q-1)) ≤ 0) ∧ Tendsto (phi q) (𝓝[>] 0) (𝓝 1) ∧
       ∀ x, phi q (1-x) = phi q x := by
  refine ⟨fun x i => ⟨?_,?_⟩,?_,fun x => by simp [phi,add_comm]⟩
  · unfold phi
    apply ((((hasDerivAt_id' x).const_sub 1).rpow_const (.inr h)).add
      (hasDerivAt_rpow_const (.inr h))).congr_deriv
    ring
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.mpr (rpow_le_rpow i.1.le (by linarith [i.2]) (by linarith)))
  · have k : Continuous (phi q) := by
      unfold phi
      have := show 0 ≤ q by linarith
      fun_prop
    simpa [phi,zero_rpow (show q ≠ 0 by linarith)] using
      (k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

abbrev exercise_6_3_9_a := @p218_l29_corrected

theorem exercise_6_3_9_b (h : 0 < p) (l : p ≤ 1) (i : 0 ≤ x) (j : 0 ≤ y) :
    |y^p-x^p| ≤ |y-x|^p := by
  wlog o : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm y]; exact this j i (le_of_not_ge o)
  have k := rpow_add_le_add_rpow i (sub_nonneg.mpr o) h.le l
  rw [show x+(y-x) = y by ring] at k
  rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow i o h.le)),abs_of_nonneg (sub_nonneg.mpr o)]
  linarith

theorem proposition_6_3_21 (h : 0 ≤ p) (l : p ≤ 1) : UC (fun x => x^p) (Ioi 0) := by
  rcases h.eq_or_lt with rfl|k
  · simpa using constantUC 1 (Ioi 0)
  intro e t
  refine ⟨_,rpow_pos_of_pos t p⁻¹,fun x i y j r =>
    (exercise_6_3_9_b k l (le_of_lt j) (le_of_lt i)).trans ?_⟩
  simpa [rpow_inv_rpow t.le k.ne'] using rpow_le_rpow (abs_nonneg _) r.le h

theorem corollary_6_3_22 (h : 1 < p) (l : p ≤ 2) :
    UD (fun x => x^p) (fun x => p*x^(p-1)) (Ioi 0) := by
  apply corollary_6_3_17 ordConnected_Ioi one_pos
    (proposition_4_1_11_2 (proposition_6_3_21 (sub_nonneg.mpr h.le) (by linarith)) p)
  intro a b m _
  rcases le_or_gt a b with o|o
  · exact corollary_6_2_7 (m (left_mem_Icc.mpr o)) p
  · simp [Icc_eq_empty_of_lt o,UD,definition_6_1_4,proposition_6_1_3_2,DR,definition_6_1_9] <;> exact fun _ _ => ⟨1,one_pos⟩

theorem exercise_6_3_5 (h : 1 ≤ p) (l : p ≤ 2) :
    UD (fun x => x^p) (fun x => p*x^(p-1)) (Ioi 0) := by
  rcases h.eq_or_lt with rfl|k
  · simpa using restrictD (exercise_6_1_1_b 1) (subset_univ (Ioi 0))
  exact corollary_6_3_22 k l
abbrev exercise_6_3_9_c_uniform := @proposition_6_3_21
abbrev exercise_6_3_9_c_derivative := @corollary_6_3_22

theorem remark_6_3_23 (s : OrdConnected S) (u : UD f F S) (i : a ∈ S) :
    UD (area F a) F S ∧ ∀ x ∈ S, area F a x = f x-f a :=
  ⟨theorem_6_3_1 s (proposition_6_1_11 u) i,fun _ j => corollary_6_3_6 s u i j⟩

abbrev p218_l45 := @Chapter05.exercise_5_2_5_a
theorem p219_l11 (h : f =ᶠ[𝓝 x] g) (u : HasDerivAt f a x) : HasDerivAt g a x :=
  u.congr_of_eventuallyEq h.symm

theorem p219_l16_corrected : UC abs (univ : Set ℝ) ∧
    UD abs (fun _ => 1) (Ici 0) ∧ UD abs (fun _ => -1) (Iic 0) :=
  ⟨exercise_4_1_4 one_pos (fun _ _ _ _ => by rw [one_mul]; exact abs_abs_sub_abs_le _ _),
    replaceD (restrictD (exercise_6_1_1_b 1) (subset_univ _))
      (fun _ i => by rw [one_mul,abs_of_nonneg i]) (fun _ _ => rfl),
    replaceD (restrictD (exercise_6_1_1_b (-1)) (subset_univ _))
      (fun _ i => by rw [neg_one_mul,abs_of_nonpos i]) (fun _ _ => rfl)⟩

theorem p219_l16_counterexample : (0:ℝ) ∈ Ici 0 ∧ UD abs (fun _ => 1) (Ici 0) :=
  ⟨mem_Ici.mpr le_rfl,p219_l16_corrected.2.1⟩

theorem p219_l21_counterexample : ¬ UD (fun x => if 0 ≤ x then x^2 else -x^2) abs (Icc 0 2) := by
  intro h
  have l := proposition_6_1_10 (crowdedSegment (by norm_num : (0:ℝ)<2))
    (replaceD h (show EqOn _ (fun x => x^2) _ from fun x i => if_pos i.1) (fun _ _ => rfl))
    (restrictD example_6_1_5 (subset_univ _)) (show (1:ℝ) ∈ Icc 0 2 by constructor <;> norm_num)
  norm_num at l

theorem p219_l21_corrected : UD (fun x => x*|x|/2) abs univ ∧ ¬ DifferentiableAt ℝ abs (0:ℝ) := by
  refine ⟨?_,not_differentiableAt_abs_zero⟩
  intro e p
  refine ⟨e,p,?_⟩
  intro x _ y _ n t
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr n))
  rw [← abs_mul,show (dq (fun z => z*|z|/2) x y-|x|)*(y-x) =
    y*|y|/2-x*|x|/2-|x| * (y-x) by linarith [p202_l42 (fun z => z*|z|/2) abs x y]]
  apply le_trans _ (mul_le_mul_of_nonneg_right t.le (abs_nonneg _))
  rw [← sq, sq_abs]
  rw [abs_le]
  simp only [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> constructor <;> nlinarith [sq_nonneg (y-x),sq_nonneg (x+y)]

theorem exercise_6_3_7 (s : OrdConnected S) (u : UD f abs S) (i : a ∈ S) (j : x ∈ S) :
    f x = x*|x|/2+(f a-a*|a|/2) := by
  linarith [corollary_6_3_5 s u (restrictD p219_l21_corrected.1 (subset_univ _)) i j]

theorem p219_l30 : UD (fun x => 3/4*x^(4/3:ℝ)) (fun x => x^(1/3:ℝ)) (Ioi 0) ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => x^(1/3:ℝ)) 0 := by
  refine ⟨replaceD (scaleD (3/4) (corollary_6_3_22 (by norm_num : (1:ℝ)<4/3) (by norm_num)))
    (fun _ _ => rfl) (fun x _ => ?_),not_differentiableAt_rpow_const_zero (by norm_num) (by norm_num)⟩
  rw [show (4/3:ℝ)-1 = 1/3 by norm_num]; ring

theorem p219_l40 : UC abs (univ : Set ℝ) ∧ ¬ DifferentiableAt ℝ abs (0:ℝ) ∧ UD (area abs 0) abs univ :=
  ⟨p219_l16_corrected.1,p219_l21_corrected.2,theorem_6_3_1 ordConnected_univ p219_l16_corrected.1 trivial⟩

abbrev UniqueEndpointPair := @proposition_6_3_19_corrected
abbrev NonuniqueEmptyEndpoint := @proposition_6_3_19_counterexample
abbrev GlueDerivatives := @proposition_6_3_20
abbrev GlueExercise := @exercise_6_3_4
abbrev WrongPowerDirection := @p218_l29_counterexample
abbrev CorrectPowerDirection := @p218_l29_corrected
abbrev SymmetricPowerDerivative := @exercise_6_3_9_a_hint
abbrev DualPowerInequality := @exercise_6_3_9_a
abbrev FractionalPowerError := @exercise_6_3_9_b
abbrev FractionalPowerUniform := @proposition_6_3_21
abbrev IntermediatePowerDerivative := @corollary_6_3_22
abbrev PowerDerivativeExercise := @exercise_6_3_5
abbrev PowerContinuityExercise := @exercise_6_3_9_c_uniform
abbrev PowerDifferentiabilityExercise := @exercise_6_3_9_c_derivative
abbrev CalculusInverses := @remark_6_3_23
abbrev IntegralAverage := @p218_l45
abbrev DerivativeLocality := @p219_l11
abbrev CornerRaySlopes := @p219_l16_corrected
abbrev EndpointCornerException := @p219_l16_counterexample
abbrev MissingHalf := @p219_l21_counterexample
abbrev HalfSignedSquare := @p219_l21_corrected
abbrev AllAbsolutePrimitives := @exercise_6_3_7
abbrev CubeRootPrimitive := @p219_l30
abbrev SmoothingExample := @p219_l40

end
end Bridger.RealAnalysisConstructive.Chapter06
