import Bridger.RealAnalysisConstructive.Chapter04.Oscillation

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter02
variable {a b : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}

theorem remark_4_2_27_zero (i : (0:ℝ) ∈ S) : ¬ ∀ x ∈ S, x ≠ 0 := fun h => h 0 i rfl
theorem remark_4_2_27_pos (p : 0 < b) : ¬ UC (fun x => 1/x) (Ioc 0 b) := (p160_l41 p).2.2
theorem remark_4_2_27_neg (p : a < 0) : ¬ UC (fun x => 1/x) (Ico a 0) := by
  intro h
  have v := reflectUC (T := Ioc 0 (-a)) h (fun x i => ⟨by linarith [i.2],neg_lt_zero.mpr i.1⟩)
  exact remark_4_2_27_pos (neg_pos.mpr p) (by simpa using proposition_4_1_11_2 v (-1))

theorem p174_l14 (c : ℝ) : UC (fun _ => c) univ := constantUC c _
theorem p174_l15 : UC Real.sin univ ∧ UC Real.cos univ :=
  ⟨exercise_4_2_7_a,exercise_4_1_4 one_pos (fun x _ y _ => by simpa using Real.abs_cos_sub_cos_le x y)⟩
theorem p174_l16 (n : ℕ) (p : 0 < n) :
    UC (root n) (Ici 0) ∧ (Odd n → UC (signedRoot n) univ) :=
  ⟨fun _ q => ⟨_,p162_l10 p q⟩,fun o _ q => ⟨_,(exercise_4_1_15 p o q).2⟩⟩
theorem p174_l18 (p : 0 < a) :
    UC Real.log (Ici a) ∧ UC Real.exp (Iic a) ∧ UC (fun x => 1/x) (Ici a) ∧
      UC (fun x => 1/x) (Iic (-a)) := by
  have k := proposition_4_1_15_2 (example_4_1_10_id (Ici a))
    ⟨a/2,half_pos p,fun x (i : a ≤ x) => by linarith [le_abs_self x]⟩
  refine ⟨exercise_4_1_4 (by positivity) (exercise_4_1_6_log p),?_,k,?_⟩
  · simpa using reflectUC (T := Iic a) (exercise_4_2_6_a (-a)) (fun x i => (show -a ≤ -x from neg_le_neg i))
  · have v := reflectUC (T := Iic (-a)) k (fun x (i : x ≤ -a) => show a ≤ -x by linarith)
    simpa using proposition_4_1_11_2 v (-1)

lemma reciprocalBound (k : Away g S) : Bdd (fun x => 1/g x) S := by
  obtain ⟨L,p,t⟩ := k
  refine ⟨1/L,fun x i => ?_⟩
  rw [abs_div,abs_one]; exact one_div_lt_one_div_of_lt p (t x i)

theorem p174_l20_corrected (u : UC f S) (v : UC g S) (h : Bdd f S) (k : Away g S) :
    UC (fun x => f x/g x) S := by
  simpa only [div_eq_mul_inv,one_mul] using
    proposition_4_1_15_1 u (proposition_4_1_15_2 v k) h (reciprocalBound k)
theorem p174_l20_counterexample :
    Bdd jump (Icc 0 1) ∧ Away (fun _ => 1) (Icc 0 1) ∧
      ¬ UC (fun x => jump x/1) (Icc 0 1) := by
  refine ⟨⟨2,fun x _ => ?_⟩,⟨1/2,by norm_num,fun _ _ => by norm_num⟩,
    by simpa using exercise_4_2_5_b.2⟩
  unfold jump; split <;> norm_num

theorem p174_l23 : UC (fun x => 1/(1+x^2)) univ ∧ UC (fun x => x/(1+x^2)) univ := by
  have part (x : ℝ) : |x| ≤ x^2+1/4 := by nlinarith [sq_nonneg (|x|-1/2),sq_abs x]
  have aux (x y z : ℝ) (k : |z| ≤ (1+x^2)*(1+y^2)) :
      |(x-y)*z/((1+x^2)*(1+y^2))| ≤ 1*|x-y| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)),abs_mul,one_mul,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  constructor
  · apply exercise_4_1_4 one_pos
    intro x _ y _
    rw [show 1/(1+x^2)-1/(1+y^2) = (x-y)*(-(x+y))/((1+x^2)*(1+y^2)) by field_simp; ring]
    apply aux; rw [abs_neg]
    nlinarith [part x,part y,abs_add_le x y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  · apply exercise_4_1_4 one_pos
    intro x _ y _
    rw [show x/(1+x^2)-y/(1+y^2) = (x-y)*(1-x*y)/((1+x^2)*(1+y^2)) by field_simp; ring]
    apply aux; apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),
      mul_nonneg (sq_nonneg x) (sq_nonneg y)]

def p174_l12 (S : Set ℝ) :=
  (∃ a b, S = Icc a b) ∨ (∃ a, S = Ici a) ∨ (∃ b, S = Iic b)
abbrev SegmentOrRay := p174_l12

theorem p174_l38 (a b : ℝ) (p : Polynomial ℝ) : UC (fun x => p.eval x) (Icc a b) :=
  corollary_4_1_16_poly Subset.rfl p

lemma avoided (h : SegmentOrRay S) (k : a ∉ S) : Away (fun x => x-a) S := by
  have left (b : ℝ) (p : b < a) (l : S ⊆ Iic b) : Away (fun x => x-a) S :=
    ⟨(a-b)/2,by linarith,fun x i => by linarith [neg_le_abs (x-a),show x ≤ b from l i]⟩
  have right (b : ℝ) (p : a < b) (l : S ⊆ Ici b) : Away (fun x => x-a) S :=
    ⟨(b-a)/2,by linarith,fun x i => by linarith [le_abs_self (x-a),show b ≤ x from l i]⟩
  rcases h with ⟨u,v,r⟩|⟨u,r⟩|⟨v,r⟩
  · rw [r,mem_Icc] at k
    rcases lt_or_ge a u with t|t
    · exact right u t (by rw [r]; exact fun _ i => i.1)
    · exact left v (lt_of_not_ge fun s => k ⟨t,s⟩) (by rw [r]; exact fun _ i => i.2)
  · rw [r,mem_Ici] at k; exact right u (lt_of_not_ge k) r.subset
  · rw [r,mem_Iic] at k; exact left v (lt_of_not_ge k) r.subset

lemma fractions (h : SegmentOrRay S) (i : (0:ℝ) ∉ S) (j : (1:ℝ) ∉ S) :
    UC (fun x => 2*(1/x)-1/(x-1)) S ∧ Bdd (fun x => 2*(1/x)-1/(x-1)) S ∧
      UC (fun x => 1/x) S ∧ Bdd (fun x => 1/x) S := by
  have s : Away (fun x => x) S := by simpa using avoided h i
  have t := avoided h j
  have u := proposition_4_1_15_2 (example_4_1_10_id _) s
  have v := proposition_4_1_15_2 (exercise_4_1_2_difference (example_4_1_10_id _) (constantUC 1 _)) t
  refine ⟨exercise_4_1_2_difference (proposition_4_1_11_2 u 2) v,?_,u,reciprocalBound s⟩
  obtain ⟨K,k⟩ := reciprocalBound s
  obtain ⟨L,l⟩ := reciprocalBound t
  refine ⟨2*K+L,fun x w => (abs_sub _ _).trans_lt ?_⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [k x w,l x w]

theorem p174_l28 (h : SegmentOrRay S) (i : (0:ℝ) ∉ S) (j : (1:ℝ) ∉ S) :
    UC (fun x => (x^2-2)/(x*(x-1))) S ∧ UC (fun x => (x^2-2)/(x^2*(x-1))) S ∧
      UC (fun x => (x^3-2)/(x*(x-1))) S := by
  obtain ⟨u,v,w,z⟩ := fractions h i j
  have r := proposition_4_1_11_1 (constantUC 1 S) u
  have t : Bdd (fun x => 1+(2*(1/x)-1/(x-1))) S := by
    obtain ⟨K,k⟩ := v
    exact ⟨|1|+K,fun x m => (abs_add_le _ _).trans_lt (add_lt_add_right (k x m) _)⟩
  refine ⟨replaceUC r ?_,replaceUC (proposition_4_1_15_1 r w t z) ?_,
    replaceUC (proposition_4_1_11_1 (example_4_1_10_id _) r) ?_⟩
  all_goals
    intro x m
    have p : x ≠ 0 := by rintro rfl; exact i m
    have q : x-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact j m)
    field_simp
    ring

theorem p174_l36 (f g : ℝ → ℝ) (h : Continuous f) (k : Continuous g)
    (z : ∀ x ∈ Icc a b, g x ≠ 0) : UC (fun x => f x/g x) (Icc a b) :=
  p156_l04.mpr (isCompact_Icc.uniformContinuousOn_of_continuous
    (h.continuousOn.div k.continuousOn z))

theorem p174_l36_trig :
    ((∀ x ∈ Icc a b, Real.cos x ≠ 0) →
      UC Real.tan (Icc a b) ∧ UC (fun x => 1/Real.cos x) (Icc a b)) ∧
    ((∀ x ∈ Icc a b, Real.sin x ≠ 0) →
      UC (fun x => Real.cos x/Real.sin x) (Icc a b) ∧ UC (fun x => 1/Real.sin x) (Icc a b)) :=
  ⟨fun h => ⟨by simpa only [← Real.tan_eq_sin_div_cos] using p174_l36 _ _ Real.continuous_sin Real.continuous_cos h,
    p174_l36 _ _ continuous_const Real.continuous_cos h⟩,
    fun h => ⟨p174_l36 _ _ Real.continuous_cos Real.continuous_sin h,
      p174_l36 _ _ continuous_const Real.continuous_sin h⟩⟩

abbrev ReciprocalDomain := @remark_4_2_27_zero
abbrev ClosedOrHalfInfinite := @p174_l12
abbrev ClosedPolynomial := @p174_l38
abbrev PositiveReciprocalFailure := @remark_4_2_27_pos
abbrev NegativeReciprocalFailure := @remark_4_2_27_neg
abbrev ConstantCatalogue := @p174_l14
abbrev TrigCatalogue := @p174_l15
abbrev RootCatalogue := @p174_l16
abbrev RayCatalogue := @p174_l18
abbrev QuotientHypotheses := @p174_l20_corrected
abbrev MissingRegularity := @p174_l20_counterexample
abbrev QuadraticDenominators := @p174_l23
abbrev PartialFractionCatalogue := @p174_l28
abbrev CompactQuotientComparison := @p174_l36
abbrev PoleFreeTrigonometry := @p174_l36_trig
end
end Bridger.RealAnalysisConstructive.Chapter04
