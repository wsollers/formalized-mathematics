import Zorich.MathematicalAnalysis1.Chapter06.IntegralProblems
import Mathlib.Analysis.Complex.Basic

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Topology Filter MeasureTheory
variable {n : ℕ} {a b c d : ℝ} {v w : ℝ → Fin n → ℝ}

def vectorSpread (v : ℝ → Fin n → ℝ) (p : Division a b) (i : ℕ) :=
  sSup {r | ∃ x ∈ cell p i, ∃ y ∈ cell p i, r = ‖v x-v y‖}

lemma compareSpread {C : ℝ} (h : ∀ x ∈ Icc a b, ‖v x‖ ≤ C)
    (p : Division a b) {i} (hi : i < p.n) :
    0 ≤ vectorSpread v p i ∧
    (∀ j, spread (fun x => v x j) p i ≤ vectorSpread v p i) ∧
    vectorSpread v p i ≤ ∑ j, spread (fun x => v x j) p i := by
  have B (j) : Bounded (fun x => v x j) a b :=
    ⟨C,fun t ht => by simpa using (norm_le_pi_norm (v t) j).trans (h t ht)⟩
  let S := {r | ∃ x ∈ cell p i, ∃ y ∈ cell p i, r = ‖v x-v y‖}
  have U : BddAbove S := by
    refine ⟨C+C,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (h _ (inside p hi hx)) (h _ (inside p hi hy)))
  have Z : 0 ∈ S := ⟨_,(leftTags p).mem _ hi,_,(leftTags p).mem _ hi,by simp⟩
  have L (j : Fin n) : 0 ≤ spread (fun x => v x j) p i :=
    (p356_l50 (B j) p hi).1 ⟨_,(leftTags p).mem _ hi,_,(leftTags p).mem _ hi,by simp⟩
  refine ⟨le_csSup U Z,fun j => (p356_l50 (B j) p hi).2 ?_,csSup_le ⟨0,Z⟩ ?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (show |v x j-v y j| ≤ ‖v x-v y‖ by simpa using norm_le_pi_norm (v x-v y) j).trans
      (le_csSup U ⟨x,hx,y,hy,rfl⟩)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun j _ => L j))).mpr
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact ((p356_l50 (B j) p hi).1 ⟨x,hx,y,hy,rfl⟩).trans
    (Finset.single_le_sum (fun k _ => L k) (Finset.mem_univ j))

-- 369:10-11 exercise VectorOscillationTest | For the finite product norm each coordinate spread is at most the vector spread, which is at most the sum of all coordinate spreads.
theorem exercise_6_1_6_c (hab : a < b) :
    (∃ I, p360_l18 v a b I) ↔ (∃ C : ℝ, ∀ x ∈ Icc a b, ‖v x‖ ≤ C) ∧
      Tendsto (fun q : Tagged a b => weight q.p (vectorSpread v q.p)) (FineFilter a b) (𝓝 0) := by
  let V (j : Fin n) := fun x => v x j
  let S (j : Fin n) (q : Tagged a b) := weight q.p (spread (V j) q.p)
  have nn (j : Fin n) (h : Bounded (V j) a b) (q : Tagged a b) : 0 ≤ S j q :=
    Finset.sum_nonneg fun i hi => mul_nonneg ((p356_l50 h q.p (Finset.mem_range.mp hi)).1
      ⟨_,q.mem _ (Finset.mem_range.mp hi),_,q.mem _ (Finset.mem_range.mp hi),by simp⟩)
        (width_pos q.p (Finset.mem_range.mp hi)).le
  constructor
  · rintro ⟨I,H⟩
    obtain ⟨C,B⟩ := ((exercise_6_1_6_d v hab).mp ⟨I,H⟩).1
    have L (j) : Tendsto (S j) (FineFilter a b) (𝓝 0) :=
      ((proposition_6_1_2_prime hab).mp ⟨hab,I j,(exercise_6_1_6_b v I).mp H j⟩).2
    have T : Tendsto (fun q => ∑ j, S j q) (FineFilter a b) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => L j)
    refine ⟨⟨C,B⟩,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T ?_ ?_⟩
    · exact fun q => Finset.sum_nonneg fun i hi =>
        mul_nonneg (compareSpread B q.p (Finset.mem_range.mp hi)).1 (width_pos q.p (Finset.mem_range.mp hi)).le
    intro q
    unfold S weight; dsimp only; rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_le_sum; intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (compareSpread B q.p (Finset.mem_range.mp hi)).2.2
      (width_pos q.p (Finset.mem_range.mp hi)).le
  rintro ⟨⟨C,B⟩,T⟩
  have H (j) : Proper (V j) a b := by
    have K : Bounded (V j) a b := ⟨C,fun t ht =>
      by simpa [V] using (norm_le_pi_norm (v t) j).trans (B _ ht)⟩
    refine (proposition_6_1_2_prime hab).mpr ⟨K,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (nn j K) ?_⟩
    exact fun q => Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right ((compareSpread B q.p (Finset.mem_range.mp hi)).2.1 j)
        (width_pos q.p (Finset.mem_range.mp hi)).le
  choose I D using fun j => (H j).2
  exact ⟨I,(exercise_6_1_6_b v I).mpr D⟩

-- 369:13-14 exercise ComplexCoordinates | The real and imaginary sums determine the complex one. There is no order-based pair of complex extrema; use coordinates or the norm instead.
theorem exercise_6_1_6_e (f : ℝ → ℂ) (z : ℂ) :
    p360_l18 f a b z ↔ HasRiemann (fun t => (f t).re) a b z.re ∧
      HasRiemann (fun t => (f t).im) a b z.im := by
  let S (q : Tagged a b) := ∑ i ∈ Finset.range q.p.n, dx q.p i • f (q.t i)
  rw [p354_l23,p354_l23]
  have R (q : Tagged a b) : (S q).re = definition_6_1_3 (fun t => (f t).re) q := by
    simp [S,definition_6_1_3,Complex.re_sum,mul_comm]
  have J (q : Tagged a b) : (S q).im = definition_6_1_3 (fun t => (f t).im) q := by
    simp [S,definition_6_1_3,Complex.im_sum,mul_comm]
  change _ ↔ Tendsto (fun q => definition_6_1_3 (fun t => (f t).re) q) _ _ ∧ Tendsto (fun q => definition_6_1_3 (fun t => (f t).im) q) _ _
  simp_rw [← R,← J]
  constructor
  · intro h
    exact ⟨(Complex.continuous_re.tendsto _).comp h,(Complex.continuous_im.tendsto _).comp h⟩
  rintro ⟨h,k⟩
  have D := ((Complex.continuous_ofReal.tendsto _).comp h).add
    (((Complex.continuous_ofReal.tendsto _).comp k).mul_const Complex.I)
  change Tendsto S _ _
  simpa only [Function.comp_def,Pi.add_def,Complex.re_add_im] using D

-- 369:13-14 exercise ComplexNullTest | For complex functions use the ordinary complex modulus and relative continuity of both components.
theorem exercise_6_1_6_e_null (hab : a < b) (f : ℝ → ℂ) :
    (∃ z, p360_l18 f a b z) ↔ (∃ C : ℝ, ∀ t ∈ Icc a b, ‖f t‖ ≤ C) ∧
      ∀ᵐ t ∂volume, t ∈ Ioc a b → ContinuousWithinAt f (Icc a b) t := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨p,q⟩ := (exercise_6_1_6_e f z).mp h
    have P : Proper (fun x => (f x).re) a b := ⟨hab,_,p⟩
    have Q : Proper (fun x => (f x).im) a b := ⟨hab,_,q⟩
    obtain ⟨C,L⟩ := proposition_6_1_1 P
    obtain ⟨D,U⟩ := proposition_6_1_1 Q
    refine ⟨⟨C+D,fun t ht => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (L _ ht) (U _ ht))⟩,?_⟩
    filter_upwards [spread_reg P,spread_reg Q] with x l u hx
    have A := Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (l hx)
    have B := Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (u hx)
    simpa only [Function.comp_def,Pi.add_def,Complex.re_add_im] using A.add (B.mul_const Complex.I)
  rintro ⟨⟨C,B⟩,H⟩
  have P : Proper (fun t => (f t).re) a b := (theorem_6_1 hab).mpr
    ⟨⟨C,fun t ht => (Complex.abs_re_le_norm _).trans (B t ht)⟩,
      H.mono fun _ k h => Complex.continuous_re.continuousAt.comp_continuousWithinAt (k h)⟩
  have Q : Proper (fun t => (f t).im) a b := (theorem_6_1 hab).mpr
    ⟨⟨C,fun t ht => (Complex.abs_im_le_norm _).trans (B t ht)⟩,
      H.mono fun _ k h => Complex.continuous_im.continuousAt.comp_continuousWithinAt (k h)⟩
  obtain ⟨x,X⟩ := P.2
  obtain ⟨y,Y⟩ := Q.2
  exact ⟨⟨x,y⟩,(exercise_6_1_6_e _ _).mpr ⟨X,Y⟩⟩

-- 362:36-40 claim ComplexOperations | Addition, complex scaling, modulus and interval restriction, without ordering complex numbers.
theorem p362_l36_complex (hab : a < b) {f g : ℝ → ℂ} (scalar : ℂ)
    (h : ∃ z, p360_l18 f a b z) (k : ∃ z, p360_l18 g a b z)
    (u : a ≤ c) (l : c < d) (r : d ≤ b) :
    (∃ z, p360_l18 (f+g) a b z) ∧ (∃ z, p360_l18 (scalar • f) a b z) ∧
      Proper (fun x => ‖f x‖) a b ∧ ∃ z, p360_l18 f c d z := by
  obtain ⟨⟨C,B⟩,P⟩ := (exercise_6_1_6_e_null hab f).mp h
  obtain ⟨⟨D,A⟩,Q⟩ := (exercise_6_1_6_e_null hab g).mp k
  refine ⟨(exercise_6_1_6_e_null hab _).mpr ⟨⟨C+D,fun x hx =>
    (norm_add_le _ _).trans (add_le_add (B _ hx) (A _ hx))⟩,?_⟩,
    (exercise_6_1_6_e_null hab _).mpr ⟨⟨‖scalar‖*C,fun x hx => by
      rw [Pi.smul_apply,norm_smul]; exact mul_le_mul_of_nonneg_left (B x hx) (norm_nonneg _)⟩,
      P.mono fun x H hx => (H hx).const_smul scalar⟩,
    (theorem_6_1 hab).mpr ⟨⟨C,fun x hx => by simpa using B x hx⟩,
      P.mono fun x H hx => (H hx).norm⟩,
    (exercise_6_1_6_e_null l _).mpr ⟨⟨C,fun x hx => B x (Icc_subset_Icc u r hx)⟩,
      P.mono fun x H hx => (H (Ioc_subset_Ioc u r hx)).mono (Icc_subset_Icc u r)⟩⟩
  filter_upwards [P,Q] with x L R hx; exact (L hx).add (R hx)

lemma vectorProper (hab : a < b) :
    (∃ I, p360_l18 v a b I) ↔ ∀ j, Proper (fun x => v x j) a b := by
  constructor
  · rintro ⟨I,H⟩ j
    exact ⟨hab,I j,(exercise_6_1_6_b v I).mp H j⟩
  intro h
  choose I H using fun j => (h j).2
  exact ⟨I,(exercise_6_1_6_b v I).mpr H⟩

-- 362:36-40 claim VectorOperations | Addition, scalar action and restriction are coordinatewise; continuity of the norm carries the null test to the scalar modulus.
theorem p362_l36 (hab : a < b) (h : ∃ I, p360_l18 v a b I) (k : ∃ I, p360_l18 w a b I)
    (scalar : ℝ) (u : a ≤ c) (l : c < d) (r : d ≤ b) :
    (∃ I, p360_l18 (v+w) a b I) ∧ (∃ I, p360_l18 (scalar • v) a b I) ∧
    Proper (fun t => ‖v t‖) a b ∧ ∃ I, p360_l18 v c d I := by
  have V := (vectorProper hab).mp h
  obtain ⟨⟨C,B⟩,L⟩ := (exercise_6_1_6_d v hab).mp h
  refine ⟨(vectorProper hab).mpr fun j => proposition_6_1_4_a (V j) ((vectorProper hab).mp k j),
    (vectorProper hab).mpr fun j => proposition_6_1_4_b (V j) scalar,
    (theorem_6_1 hab).mpr ⟨⟨C,fun t ht => by simpa using B t ht⟩,
      L.mono fun _ ht hx => (ht hx).norm⟩,
    (vectorProper l).mpr fun j => proposition_6_1_4_d (V j) u r l⟩

-- 362:36-40 claim ComplexMultiplication | The components of a product are sums and differences of real products.
theorem p362_l36_product (hab : a < b) {f g : ℝ → ℂ} {z u : ℂ}
    (h : p360_l18 f a b z) (k : p360_l18 g a b u) : ∃ w, p360_l18 (f*g) a b w := by
  obtain ⟨A,B⟩ := (exercise_6_1_6_e f z).mp h
  obtain ⟨C,D⟩ := (exercise_6_1_6_e g u).mp k
  have P : Proper (fun t => (f t).re) a b := ⟨hab,_,A⟩
  have Q : Proper (fun t => (f t).im) a b := ⟨hab,_,B⟩
  have R : Proper (fun t => (g t).re) a b := ⟨hab,_,C⟩
  have S : Proper (fun t => (g t).im) a b := ⟨hab,_,D⟩
  obtain ⟨x,U⟩ := (proposition_6_1_4_a (proposition_6_1_4_e P R)
    (proposition_6_1_4_b (proposition_6_1_4_e Q S) (-1))).2
  obtain ⟨y,V⟩ := (proposition_6_1_4_a (proposition_6_1_4_e P S) (proposition_6_1_4_e Q R)).2
  refine ⟨⟨x,y⟩,(exercise_6_1_6_e _ _).mpr ⟨?_,?_⟩⟩
  · simpa [Complex.mul_re,sub_eq_add_neg,Pi.add_def,Pi.mul_def,Pi.smul_def] using U
  · simpa [Complex.mul_im,Pi.add_def,Pi.mul_def] using V

abbrev VectorOscillationTest := @exercise_6_1_6_c
abbrev ComplexCoordinates := @exercise_6_1_6_e
abbrev ComplexNullTest := @exercise_6_1_6_e_null
abbrev VectorOperations := @p362_l36
abbrev ComplexOperations := @p362_l36_complex
abbrev ComplexMultiplication := @p362_l36_product
end
end Zorich.MathematicalAnalysis1.Chapter06
