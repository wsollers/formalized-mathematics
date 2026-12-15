import Zorich.MathematicalAnalysis1.Chapter06.Classes
import Mathlib.MeasureTheory.Integral.MeanValue

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
variable {a b c d x y m M : ℝ} {f g : ℝ → ℝ}

-- 369:29-43 claim LinearSamples | (6.12) The same tags and widths occur in both sums.
theorem p369_l29 (α β : ℝ) (q : Tagged a b) :
    definition_6_1_3 (α • f + β • g) q = α*definition_6_1_3 f q + β*definition_6_1_3 g q := by
  simp [definition_6_1_3,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

-- 369:17-49 theorem IntegralLinear | (6.11) Closure together with the value formula.
theorem theorem_6_2_1 (h : Proper f a b) (k : Proper g a b) (α β : ℝ) :
    Proper (α • f + β • g) a b ∧ (∫ x in a..b, (α • f + β • g) x) =
      α*(∫ x in a..b, f x) + β*(∫ x in a..b, g x) := by
  refine ⟨proposition_6_1_4_a (proposition_6_1_4_b h α) (proposition_6_1_4_b k β),?_⟩
  apply Eq.symm
  apply unique h.1
  rw [p354_l23]
  change Tendsto (fun q => definition_6_1_3 (α • f + β • g) q) _ _
  simp_rw [p369_l29]
  exact ((p354_l23.mp (bridge h).2).const_mul α).add ((p354_l23.mp (bridge k).2).const_mul β)

-- 369:50-57 definition IntegralFunctional | Bundle the real-valued linear map on the proper subspace.
def p369_l50 (hab : a < b) : p363_l90 hab →ₗ[ℝ] ℝ where
  toFun u := ∫ x in a..b, u.val x
  map_add' u v := integral_add (bridge u.property).1 (bridge v.property).1
  map_smul' c u := integral_const_mul c u.val

-- 370:4-47 lemma SplitInterval | (6.13) Both restrictions are integrable; the total is the sum.
theorem lemma_6_2_1 (u : a < b) (v : b < c) (h : Proper f a c) :
    Proper f a b ∧ Proper f b c ∧ (∫ t in a..c, f t) = (∫ t in a..b, f t)+(∫ t in b..c, f t) := by
  have l := proposition_6_1_4_d h le_rfl v.le u
  have r := proposition_6_1_4_d h u.le le_rfl v
  exact ⟨l,r,(integral_add_adjacent_intervals (bridge l).1 (bridge r).1).symm⟩

-- 370:48-371:24 definition OrientedProper | Underlying unordered segment, with singleton segments always allowed.
def p370_l48 (f : ℝ → ℝ) (a b : ℝ) := a = b ∨ Proper f (min a b) (max a b)

-- 370:61-63 remark RestrictIntegrand | Footnote 3: total extensions agreeing on the segment are interchangeable.
theorem p370_l61 (h : EqOn f g (uIcc a b)) : (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  integral_congr h

-- 371:4-22 claim Orientation | (6.15–16) Reversing the increments negates the integral; a zero-length interval gives zero.
theorem p371_l04 : (∫ t in a..b, f t) = -(∫ t in b..a, f t) ∧ (∫ t in a..a, f t) = 0 :=
  ⟨integral_symm _ _,integral_same⟩

lemma on_segment (h : p370_l48 f a b) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
    p370_l48 f x y := by
  by_cases e : x = y
  · exact Or.inl e
  rcases h with rfl|h
  · simp_all
  exact Or.inr (proposition_6_1_4_d h (le_min hx.1 hy.1) (max_le hx.2 hy.2) (min_lt_max.mpr e))

lemma ordinary (h : p370_l48 f a b) : IntervalIntegrable f volume a b := by
  rcases h with rfl|h
  · exact IntervalIntegrable.refl
  rcases le_total a b with k|k
  · simpa [min_eq_left k,max_eq_right k] using (bridge h).1
  · simpa [min_eq_right k,max_eq_left k] using (bridge h).1.symm

-- 371:25-65 theorem CyclicIntegral | (6.17) Use any enclosing segment, in particular the hull of the three points.
theorem theorem_6_2_2 (h : p370_l48 f x y) (u : a ∈ uIcc x y) (v : b ∈ uIcc x y)
    (w : c ∈ uIcc x y) : p370_l48 f a b ∧ p370_l48 f b c ∧ p370_l48 f c a ∧
    (∫ t in a..b, f t)+(∫ t in b..c, f t)+(∫ t in c..a, f t) = 0 :=
  ⟨on_segment h u v,on_segment h v w,on_segment h w u,
    integral_add_adjacent_intervals_cancel (ordinary (on_segment h u v)) (ordinary (on_segment h v w))⟩

-- 371:66-372:5 definition IntervalAdditive | The middle point need not lie between the endpoints.
def definition_6_2_1 (A : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, A x z = A x y + A y z

-- 372:6-23 claim AdditiveIntegral | (6.18) Orientation is part of the ordered pair.
theorem p372_l06 (h : Proper f a b) : definition_6_2_1 (fun x y => ∫ t in x..y, f t) a b := by
  have H : p370_l48 f a b := Or.inr (by simpa [h.1.le] using h)
  intro x hx y hy z hz
  rw [← uIcc_of_le h.1.le] at hx hy hz
  exact (integral_add_adjacent_intervals (ordinary (on_segment H hx hy)) (ordinary (on_segment H hy hz))).symm

-- 372:29-78 theorem IntegralAbsoluteBound | (6.19–20) Separate modulus integrability, triangle inequality and bound by length.
theorem theorem_6_2_3 (hab : a ≤ b) (h : p370_l48 f a b) :
    p370_l48 (fun x => |f x|) a b ∧ |∫ x in a..b, f x| ≤ (∫ x in a..b, |f x|) ∧
    ∀ C : ℝ, (∀ x ∈ Icc a b, |f x| ≤ C) → (∫ x in a..b, |f x|) ≤ C*(b-a) := by
  have H := h.imp_right proposition_6_1_4_c
  refine ⟨H,abs_integral_le_integral_abs hab,fun C hC => ?_⟩
  simpa [mul_comm] using integral_mono_on hab (ordinary H) (intervalIntegrable_const (c := C)) hC

-- 373:6-28 theorem IntegralOrder | (6.21) Pointwise order on a positively oriented segment.
theorem theorem_6_2_4 (hab : a ≤ b) (h : p370_l48 f a b) (k : p370_l48 g a b)
    (le : ∀ x ∈ Icc a b, f x ≤ g x) : (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  integral_mono_on hab (ordinary h) (ordinary k) le

-- 373:30-43 corollary RectangleBounds | (6.22), including nonnegativity for m = 0.
theorem corollary_6_2_1 (hab : a ≤ b) (h : p370_l48 f a b)
    (u : MapsTo f (Icc a b) (Icc m M)) : (∫ t in a..b, f t) ∈ Icc (m*(b-a)) (M*(b-a)) := by
  constructor
  · simpa [mul_comm] using integral_mono_on hab intervalIntegrable_const (ordinary h) (fun x hx => (u hx).1)
  · simpa [mul_comm] using integral_mono_on hab (ordinary h) intervalIntegrable_const (fun x hx => (u hx).2)

lemma ratio {A B : ℝ} (hm : m ≤ M) (h : A ∈ Icc (m*B) (M*B)) (hb : 0 ≤ B) :
    ∃ y ∈ Icc m M, A = y*B := by
  rcases hb.eq_or_lt with e|e
  · exact ⟨m,⟨le_rfl,hm⟩,by simpa [← e] using h⟩
  exact ⟨A/B,⟨(le_div_iff₀ e).mpr h.1,(div_le_iff₀ e).mpr h.2⟩,(div_mul_cancel₀ _ e.ne').symm⟩

lemma weighted (h : Proper f a b) (k : Proper g a b) (u : MapsTo f (Icc a b) (Icc m M))
    (s : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ y ∈ Icc m M, (∫ x in a..b, f x*g x) = y*(∫ x in a..b, g x) := by
  have t := u (left_mem_Icc.mpr h.1.le)
  have v := (bridge (proposition_6_1_4_e h k)).1
  apply ratio (t.1.trans t.2) _ (integral_nonneg h.1.le s)
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on h.1.le ((bridge k).1.const_mul _) v
      (fun x hx => mul_le_mul_of_nonneg_right (u hx).1 (s x hx))
  · rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on h.1.le v ((bridge k).1.const_mul _)
      (fun x hx => mul_le_mul_of_nonneg_right (u hx).2 (s x hx))

-- 374:14-375:13 theorem FirstMean | (6.25–26) Both signs, including a zero total weight. Use the actual infimum and supremum of the image.
theorem theorem_6_2_5 (h : Proper f a b) (k : Proper g a b)
    (s : (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) :
    ∃ y ∈ Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)),
      (∫ x in a..b, f x*g x) = y*(∫ x in a..b, g x) ∧
      (ContinuousOn f (Icc a b) → ∃ x ∈ Icc a b, f x = y) := by
  obtain ⟨C,B⟩ := proposition_6_1_1 h
  have u : MapsTo f (Icc a b) (Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b))) := by
    intro x hx
    exact ⟨csInf_le ⟨-C,by rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (B z hz)).1⟩ ⟨x,hx,rfl⟩,
      le_csSup ⟨C,by rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (B z hz)).2⟩ ⟨x,hx,rfl⟩⟩
  have r : ∃ y ∈ Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)),
      (∫ x in a..b, f x*g x) = y*(∫ x in a..b, g x) := by
    rcases s with s|s
    · exact weighted h k u s
    have n : Proper (-g) a b := by simpa using proposition_6_1_4_b k (-1)
    simpa [mul_neg] using weighted h n u (fun x hx => neg_nonneg.mpr (s x hx))
  obtain ⟨y,hy,eq⟩ := r
  refine ⟨y,hy,eq,fun cf => ?_⟩
  have K := isCompact_Icc.image_of_continuousOn cf
  have N := (nonempty_Icc.mpr h.1.le).image f
  exact (isPreconnected_Icc.image f cf).Icc_subset (K.sInf_mem N) (K.sSup_mem N) hy

-- 373:44-57 corollary IntegralMean | (6.23) Specialize to weight one, reversing both signs for reversed limits.
theorem corollary_6_2_2 (h : p370_l48 f a b) :
    ∃ y ∈ Icc (sInf (f '' uIcc a b)) (sSup (f '' uIcc a b)), (∫ x in a..b, f x) = y*(b-a) := by
  rcases h with rfl|h
  · exact ⟨f a,by simp,by simp⟩
  obtain ⟨y,hy,k,_⟩ := theorem_6_2_5 h (corollary_6_1_1 h.1 (continuousOn_const (c := (1:ℝ))))
    (.inl fun _ _ => zero_le_one)
  refine ⟨y,hy,?_⟩
  rcases le_total a b with e|e
  · simpa [min_eq_left e,max_eq_right e] using k
  · simp [min_eq_right e,max_eq_left e] at k
    rw [integral_symm,k]; ring

-- 373:58-374:13 corollary AttainedMean | (6.24) A continuous integrand takes its mean.
theorem corollary_6_2_3 (h : ContinuousOn f (uIcc a b)) :
    ∃ x ∈ uIcc a b, (∫ t in a..b, f t) = f x*(b-a) := by
  have r : p370_l48 f a b := by
    by_cases e : a = b
    · exact Or.inl e
    exact Or.inr (corollary_6_1_1 (min_lt_max.mpr e) h)
  obtain ⟨y,hy,k⟩ := corollary_6_2_2 r
  have K := isCompact_uIcc.image_of_continuousOn h
  have N := (show (uIcc a b).Nonempty from nonempty_uIcc).image f
  obtain ⟨x,hx,rfl⟩ := (isPreconnected_uIcc.image f h).Icc_subset (K.sInf_mem N) (K.sSup_mem N) hy
  exact ⟨x,hx,k⟩
abbrev LinearSamples := @p369_l29
abbrev IntegralLinear := @theorem_6_2_1
abbrev IntegralFunctional := @p369_l50
abbrev SplitInterval := @lemma_6_2_1
abbrev OrientedProper := @p370_l48
abbrev RestrictIntegrand := @p370_l61
abbrev Orientation := @p371_l04
abbrev CyclicIntegral := @theorem_6_2_2
abbrev IntervalAdditive := @definition_6_2_1
abbrev AdditiveIntegral := @p372_l06
abbrev IntegralAbsoluteBound := @theorem_6_2_3
abbrev IntegralOrder := @theorem_6_2_4
abbrev RectangleBounds := @corollary_6_2_1
abbrev FirstMean := @theorem_6_2_5
abbrev IntegralMean := @corollary_6_2_2
abbrev AttainedMean := @corollary_6_2_3
end
end Zorich.MathematicalAnalysis1.Chapter06
