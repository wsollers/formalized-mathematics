import Bartle.RealAnalysis.Chapter07.ClassExercises
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology MeasureTheory
variable {a b c d e u v x L K : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

theorem hint_7_2_16 (l : a < b) (C : ContinuousOn f (Icc a b)) :
    sInf (f '' Icc a b)*(b-a) ≤ J f a b ∧ J f a b ≤ sSup (f '' Icc a b)*(b-a) := by
  have t := isCompact_Icc.image_of_continuousOn C
  have h := value l (theorem_7_2_6 l C)
  exact ⟨theorem_7_1_4_c l (example_7_1_3_a _ a b) h (fun _ hx =>
    csInf_le t.bddBelow (mem_image_of_mem f hx)),
    theorem_7_1_4_c l h (example_7_1_3_a _ a b) (fun _ hx =>
      le_csSup t.bddAbove (mem_image_of_mem f hx))⟩

theorem exercise_7_2_16 (l : a < b) (h : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, J f a b = f c*(b-a) := by
  obtain ⟨A,B⟩ := hint_7_2_16 l h
  obtain ⟨x,hx,E⟩ := corollary_5_3_8 l.le h (k := J f a b/(b-a))
    ⟨(le_div_iff₀ (sub_pos.mpr l)).2 A,(div_le_iff₀ (sub_pos.mpr l)).2 B⟩
  exact ⟨x,hx,(div_eq_iff (sub_pos.mpr l).ne').mp E.symm⟩

theorem exercise_7_2_17 (l : a < b) (h : ContinuousOn f (Icc a b)) (k : ContinuousOn g (Icc a b))
    (p : ∀ x ∈ Icc a b, 0 < g x) :
    ∃ c ∈ Icc a b, J (fun x => f x*g x) a b = f c * J g a b := by
  let r := J (fun x => f x*g x) a b/J g a b
  have t : 0 < J g a b := intervalIntegral.integral_pos l k (fun _ i => (p _ (Ioc_subset_Icc_self i)).le)
    ⟨a,left_mem_Icc.mpr l.le,p _ (left_mem_Icc.mpr l.le)⟩
  obtain ⟨c,hc,E⟩ := exercise_7_2_10 (g := fun x => r*g x) l (h.mul k) (continuousOn_const.mul k) (by
    unfold J; rw [intervalIntegral.integral_const_mul]; exact (div_mul_cancel₀ _ t.ne').symm)
  have w : f c = r := mul_right_cancel₀ (p c hc).ne' E
  exact ⟨c,hc,by rw [w]; exact (div_mul_cancel₀ _ t.ne').symm⟩

theorem exercise_7_2_17_counterexample :
    let g : ℝ → ℝ := fun x => x-1/2
    ContinuousOn g (Icc 0 1) ∧ g 0 < 0 ∧ ∀ c ∈ Icc (0:ℝ) 1,
      J (fun x => g x*g x) 0 1 ≠ g c*J g 0 1 := by
  intro g
  have C : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have z : J g 0 1 = 0 := by
    simpa [g] using HasR.val zero_lt_one (example_7_1_3_c.sub (example_7_1_3_a (1/2) 0 1))
  have w : 0 < J (fun x => g x*g x) 0 1 :=
    intervalIntegral.integral_pos zero_lt_one (C.mul C) (fun _ _ => mul_self_nonneg _)
      ⟨0,by norm_num,by norm_num [g]⟩
  exact ⟨C,by norm_num [g],fun c _ => by rw [z,mul_zero]; exact w.ne'⟩

def moment (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  J (fun x => f x^n) a b ^ ((n:ℝ)⁻¹)

theorem rootLength (h : 0 < d) (c : ℝ) :
    Tendsto (fun n : ℕ => c*d^((n:ℝ)⁻¹)) atTop (𝓝 c) := by
  have T : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have H := (Real.continuousAt_const_rpow (b := 0) h.ne').tendsto.comp T
  simpa [Function.comp_def] using H.const_mul c

theorem exercise_7_2_18 (l : a < b) (h : ContinuousOn f (Icc a b)) (p : ∀ x ∈ Icc a b, 0 ≤ f x) :
    Tendsto (moment f a b) atTop (𝓝 (sSup (f '' Icc a b))) := by
  let M := sSup (f '' Icc a b)
  obtain ⟨z,hz,E⟩ := (p143_l33 l.le h).2.1
  have zM : f z = M := E
  have nn : 0 ≤ M := zM ▸ p z hz
  have V (n : ℕ) := value l (theorem_7_2_6 l (h.pow n))
  have A (n : ℕ) : 0 ≤ J (fun x => f x^n) a b :=
    intervalIntegral.integral_nonneg l.le fun x hx => pow_nonneg (p x hx) n
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases neg : r < 0
    · exact Eventually.of_forall fun n => neg.trans_le (Real.rpow_nonneg (A n) _)
    obtain ⟨t,rt,tm⟩ := exists_between hr
    have ht := lt_of_le_of_lt (not_lt.mp neg) rt
    obtain ⟨u,v,U,W,B,D⟩ := patchAbove l h hz (tm.trans_eq zM.symm)
    filter_upwards [(rootLength (sub_pos.mpr W) t).eventually (lt_mem_nhds rt),
      eventually_gt_atTop 0] with n wn hn
    have k := theorem_7_1_4_c l (exercise_7_1_15 U W.le B (pow_pos ht n)) (V n) (by
      intro x hx; unfold box; split
      · rw [mul_one]; exact pow_le_pow_left₀ ht.le (D _ ‹_›) n
      rw [mul_zero]; exact pow_nonneg (p x hx) n)
    have w := Real.rpow_le_rpow (mul_nonneg (pow_nonneg ht.le n) (sub_nonneg.mpr W.le)) k
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow (pow_nonneg ht.le n) (sub_nonneg.mpr W.le),Real.pow_rpow_inv_natCast ht.le hn.ne'] at w
    exact wn.trans_le w
  intro r hr
  filter_upwards [(rootLength (sub_pos.mpr l) M).eventually (gt_mem_nhds hr),
    eventually_gt_atTop 0] with n wn hn
  have k := theorem_7_1_4_c l (V n) (example_7_1_3_a (M^n) a b) (fun x hx =>
    pow_le_pow_left₀ (p x hx) (le_csSup (isCompact_Icc.image_of_continuousOn h).bddAbove (mem_image_of_mem _ hx)) n)
  have w := Real.rpow_le_rpow (A n) k (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Real.mul_rpow (pow_nonneg nn n) (sub_nonneg.mpr l.le),Real.pow_rpow_inv_natCast nn hn.ne'] at w
  exact w.trans_lt wn

abbrev leftSum (f : ℝ → ℝ) (P : Panels) := S f (retag Panel.l P)
abbrev rightSum (f : ℝ → ℝ) (P : Panels) := S f (retag Panel.r P)

theorem endDifference (f : ℝ → ℝ) (p : Chain a b P) (w : ∀ I ∈ P, I.r-I.l = d) :
    rightSum f P-leftSum f P = (f b-f a)*d := by
  induction p with
  | single _ _ => simp [rightSum,leftSum,retag] at *; rw [← w]; ring
  | join _ _ L R =>
    have A := L (fun _ i => w _ (List.mem_append_left _ i))
    have B := R (fun _ i => w _ (List.mem_append_right _ i))
    simp only [leftSum,rightSum,retag,List.map_append,sAppend] at *
    linarith

theorem exercise_7_2_20_a (p : Chain a b P) (m : MonotoneOn f (Icc a b)) {n : ℕ}
    (hn : 0 < n) (w : ∀ I ∈ P, I.r-I.l = (b-a)/n) :
    leftSum f P ≤ rightSum f P ∧ rightSum f P-leftSum f P = (f b-f a)*((b-a)/n) := by
  have l := chainLt p
  have z := m (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l.le
  exact ⟨sub_nonneg.mp ((endDifference f p w).symm ▸ mul_nonneg (sub_nonneg.mpr z)
    (div_nonneg (sub_nonneg.mpr l.le) (Nat.cast_nonneg n))),endDifference f p w⟩

theorem exercise_7_2_20_c (p : Chain a b P) (m : AntitoneOn f (Icc a b)) {n : ℕ}
    (hn : 0 < n) (w : ∀ I ∈ P, I.r-I.l = (b-a)/n) :
    rightSum f P ≤ leftSum f P ∧ leftSum f P-rightSum f P = (f a-f b)*((b-a)/n) := by
  have l := chainLt p
  have z := m (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l.le
  have E := endDifference f p w
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr z) (div_nonneg (sub_nonneg.mpr l.le) (Nat.cast_nonneg n))]

theorem exercise_7_2_20_b (p : Chain a b P) (m : MonotoneOn f (Icc a b)) :
    f a*(b-a) ≤ leftSum f P ∧ leftSum f P ≤ J f a b ∧ J f a b ≤ rightSum f P ∧
      rightSum f P ≤ f b*(b-a) := by
  induction p with
  | single l _ =>
    have V := value l (theorem_7_2_7 l (.inl m))
    simp only [leftSum,rightSum,retag,List.map_singleton,sOne]
    exact ⟨le_rfl,theorem_7_1_4_c l (example_7_1_3_a _ _ _) V (fun _ h => m (left_mem_Icc.mpr l.le) h h.1),
      theorem_7_1_4_c l V (example_7_1_3_a _ _ _) (fun _ h => m h (right_mem_Icc.mpr l.le) h.2),le_rfl⟩
  | @join a b c P Q p q L R =>
    have ac := chainLt p
    have cb := chainLt q
    have l := ac.trans cb
    obtain ⟨A,B,C,D⟩ := L (m.mono (Icc_subset_Icc le_rfl cb.le))
    obtain ⟨E,F,G,H⟩ := R (m.mono (Icc_subset_Icc ac.le le_rfl))
    have t := m (left_mem_Icc.mpr l.le) ⟨ac.le,cb.le⟩ ac.le
    have s := m ⟨ac.le,cb.le⟩ (right_mem_Icc.mpr l.le) cb.le
    rw [((theorem_7_2_8 ac cb).mp (theorem_7_2_7 l (.inl m))).2.2]
    simp only [leftSum,rightSum,retag,List.map_append,sAppend] at *
    split_ands <;> nlinarith

theorem exercise_7_2_20_d :
    let f := box (1/4) (3/4)
    let P : Panels := [⟨0,1,0⟩]
    Chain 0 1 P ∧ R f 0 1 ∧ ¬ p161_l32 f (Icc 0 1) ∧ max (leftSum f P) (rightSum f P) < J f 0 1 := by
  intro f P
  have H := boxR (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num : (1:ℝ)/4 ≤ 3/4) (by norm_num : (3:ℝ)/4 ≤ 1)
  refine ⟨.single zero_lt_one (by simp),⟨_,H⟩,?_,?_⟩
  · rintro (m|m)
    · have t := m (a := 1/2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
      norm_num [f,box] at t
    have t := m (a := 0) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [f,box] at t
  unfold f; rw [HasR.val zero_lt_one H]; norm_num [leftSum,rightSum,retag,P,box]

abbrev IntegralMeanValue := @exercise_7_2_16
abbrev WeightedMeanValue := @exercise_7_2_17
abbrev SignedWeightFailure := @exercise_7_2_17_counterexample
abbrev MomentRootLimit := @exercise_7_2_18
abbrev LeftEndpointRule := @leftSum
abbrev RightEndpointRule := @rightSum
abbrev IncreasingRuleGap := @exercise_7_2_20_a
abbrev IncreasingIntegralBrackets := @exercise_7_2_20_b
abbrev DecreasingRuleGap := @exercise_7_2_20_c
abbrev NonmonotoneRuleFailure := @exercise_7_2_20_d
abbrev MeanBetweenExtremes := @hint_7_2_16

end
end Bartle.RealAnalysis.Chapter07
