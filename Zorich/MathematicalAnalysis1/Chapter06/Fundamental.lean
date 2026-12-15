import Zorich.MathematicalAnalysis1.Chapter06.Bonnet
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
variable {a b x y : ℝ} {f g F G : ℝ → ℝ}

-- 380:77-86 definition Accumulation | (6.40) Use the left endpoint as base, including at x = a.
def p380_l77 (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t

-- 381:17-382:11 lemma PrimitiveDerivative | Only continuity at the evaluation point is needed. At endpoints take the relative derivative.
theorem lemma_6_3_1 (h : Proper f a b) (hx : x ∈ Icc a b)
    (c : ContinuousWithinAt f (Icc a b) x) :
    HasDerivWithinAt (p380_l77 f a) (f x) (Icc a b) x := by
  letI : TendstoIxxClass Ioc (principal (Icc a b)) (principal (Icc a b)) :=
    tendstoIxxClass_principal.2 fun _ u _ v => Ioc_subset_Icc_self.trans (ordConnected_Icc.out u v)
  letI := (show MeasurableSet (Icc a b) from measurableSet_Icc).nhdsWithin_isMeasurablyGenerated x
  letI : FTCFilter x (𝓝[Icc a b] x) (𝓝[Icc a b] x) :=
    { pure_le := pure_le_nhdsWithin hx, le_nhds := inf_le_left }
  have H := (intervalIntegrable_iff_integrableOn_Icc_of_le h.1.le).mp (bridge h).1
  apply integral_hasDerivWithinAt_right _ ⟨Icc a b,self_mem_nhdsWithin,H.aestronglyMeasurable⟩ c
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (H.mono_set (Icc_subset_Icc_right hx.2))

-- 381:21-382:8 estimate TangentRemainder | (6.42) Every uniform oscillation bound on the moving segment bounds the linearization error divided by step length.
theorem p381_l21 (h : Proper f a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {M : ℝ} (B : ∀ t ∈ uIcc x y, |f t-f x| ≤ M) :
    |p380_l77 f a y-p380_l77 f a x-f x*(y-x)| ≤ M*|y-x| := by
  have h' : p370_l48 f a b := Or.inr (by simpa [min_eq_left h.1.le,max_eq_right h.1.le] using h)
  have i := integral_sub (ordinary (on_segment h' (by rwa [uIcc_of_le h.1.le])
    (by rwa [uIcc_of_le h.1.le]) (x := x) (y := y))) (intervalIntegrable_const (c := f x))
  unfold p380_l77
  have J := p372_l06 h a (left_mem_Icc.mpr h.1.le) x hx y hy
  dsimp only at J
  rw [J,add_sub_cancel_left,
    mul_comm,← smul_eq_mul,← intervalIntegral.integral_const,← i]
  simpa using norm_integral_le_of_norm_le_const (a := x) (b := y) (f := fun t => f t-f x)
    (C := M) (fun t ht => by simpa using B t (uIoc_subset_uIcc ht))

-- 382:13-25 theorem ContinuousPrimitiveFamily | (6.43) The constant is the initial value.
theorem theorem_6_3_1 (hab : a ≤ b) (c : ContinuousOn f (Icc a b)) :
    Chapter05.definition_5_7_1 (Icc a b) (p380_l77 f a) f ∧
      ∀ F, Chapter05.definition_5_7_1 (Icc a b) F f →
        ∀ x ∈ Icc a b, F x = p380_l77 f a x + F a := by
  have h := Chapter05.p327_l36 ordConnected_Icc (left_mem_Icc.mpr hab) c
  refine ⟨h,fun u hu t ht => ?_⟩
  have k := Chapter05.proposition_5_7_1 ordConnected_Icc hu h ht (left_mem_Icc.mpr hab)
  simp only [integral_same,sub_zero] at k
  unfold p380_l77; linarith

-- 382:28-31 definition GeneralizedPrimitive | Keep continuity even at all the exceptional points.
def definition_6_3_1 (s : Set ℝ) (F f : ℝ → ℝ) :=
  ContinuousOn F s ∧ ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ s, t ∉ E → HasDerivWithinAt F (f t) s t

lemma finite_ftc {s : Set ℝ} (hs : s.Finite) (hab : a ≤ b) (c : ContinuousOn F (Icc a b))
    (d : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt F (f t) t) (i : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t) = F b-F a := by
  induction s,hs using Set.Finite.induction_on generalizing a b with
  | empty => exact integral_eq_sub_of_hasDerivAt_of_le hab c (fun t ht => d t ht (by simp)) i
  | @insert z s _ _ ih =>
    by_cases hz : z ∈ Ioo a b
    · have L : Icc a z ⊆ Icc a b := Icc_subset_Icc_right hz.2.le
      have R : Icc z b ⊆ Icc a b := Icc_subset_Icc_left hz.1.le
      have I := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp i
      have l := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1.le).mpr (I.mono_set L)
      have r := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.2.le).mpr (I.mono_set R)
      rw [← integral_add_adjacent_intervals l r,
        ih hz.1.le (c.mono L) (fun t ht ne => d t ⟨ht.1,ht.2.trans hz.2⟩
          (by simp [ht.2.ne,ne])) l,
        ih hz.2.le (c.mono R) (fun t ht ne => d t ⟨hz.1.trans ht.1,ht.2⟩
          (by simp [ht.1.ne',ne])) r]
      ring
    exact ih hab c (fun t ht ne => d t ht (by simp [ne,show t ≠ z by rintro rfl; contradiction])) i

lemma eval_general (h : Proper f a b) (u : definition_6_3_1 (Icc a b) F f)
    (hx : x ∈ Icc a b) : p380_l77 f a x = F x-F a := by
  obtain ⟨c,E,hE,d⟩ := u
  have S : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  apply finite_ftc hE hx.1 (c.mono S)
  · exact fun t ht ne => (d t (S (Ioo_subset_Icc_self ht)) ne).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le h.1.le).mp (bridge h).1).mono_set S)

-- 382:34-46 theorem PiecewisePrimitiveFamily | The two finite exceptional sets need not coincide; cut at the exceptions of the proposed primitive.
theorem theorem_6_3_1_prime (hab : a < b) (B : Bounded f a b) {E : Set ℝ} (e : E.Finite)
    (c : ∀ t ∈ Icc a b, t ∉ E → ContinuousWithinAt f (Icc a b) t) :
    definition_6_3_1 (Icc a b) (p380_l77 f a) f ∧
      ∀ F, definition_6_3_1 (Icc a b) F f → ∀ t ∈ Icc a b, F t = p380_l77 f a t + F a := by
  have h := corollary_6_1_2 hab B e.countable c
  exact ⟨⟨lemma_6_2_3 h,E,e,fun t ht ne => lemma_6_3_1 h ht (c t ht ne)⟩,
    fun _ u _ ht => by rw [eval_general h u ht,sub_add_cancel]⟩

-- 383:5-40 theorem NewtonLeibniz | (6.44) Either orientation, including identical endpoints.
theorem theorem_6_3_2 (B : Bounded f (min a b) (max a b)) {E : Set ℝ} (e : E.Finite)
    (c : ∀ t ∈ uIcc a b, t ∉ E → ContinuousWithinAt f (uIcc a b) t)
    (u : definition_6_3_1 (uIcc a b) F f) :
    p370_l48 f a b ∧ (∫ t in a..b, f t) = F b-F a := by
  by_cases eq : a = b
  · subst b; exact ⟨.inl rfl,by simp⟩
  have k := min_lt_max.mpr eq
  have h := corollary_6_1_2 k B e.countable c
  have H := eval_general h u (right_mem_Icc.mpr k.le)
  refine ⟨.inr h,?_⟩
  unfold p380_l77 at H
  rcases le_total a b with r|r
  · simpa [min_eq_left r,max_eq_right r] using H
  simp only [min_eq_right r,max_eq_left r] at H
  rw [integral_symm,H,neg_sub]

-- 384:10-61 proposition DefiniteParts | (6.45) End values of the product minus the transposed derivative integral.
theorem proposition_6_3_1 (u : Chapter05.definition_5_7_1 (uIcc a b) F f)
    (v : Chapter05.definition_5_7_1 (uIcc a b) G g)
    (c : ContinuousOn f (uIcc a b)) (d : ContinuousOn g (uIcc a b)) :
    (∫ t in a..b, F t*g t) = F b*G b-F a*G a-(∫ t in a..b, G t*f t) := by
  rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt u v c.intervalIntegrable
    d.intervalIntegrable]
  simp [mul_comm]

-- 384:62-385:55 proposition IntegralTaylor | (6.46) Book order n+1, i.e. the polynomial has degree at most n.
theorem proposition_6_3_2 {n : ℕ} (h : ContDiffOn ℝ (n+1 : ℕ) f (uIcc a x)) :
    f x = taylorWithinEval f n (uIcc a x) a x +
      ∫ t in a..x, ((x-t)^n / n.factorial)*iteratedDerivWithin (n+1) f (uIcc a x) t := by
  have E := taylor_integral_remainder h
  simp only [smul_eq_mul] at E
  linarith

-- 385:56-85 claim InteriorTaylorPoint | An interior point when the endpoints differ. The reference to 2(d) is to the interior-mean discussion in 2(b).
theorem p385_l56 {n : ℕ} (hx : a ≠ x) (h : ContDiffOn ℝ (n+1) f (uIcc a x)) :
    ∃ y ∈ uIoo a x, f x-taylorWithinEval f n (uIcc a x) a x =
      iteratedDeriv (n+1) f y * (x-a)^(n+1) / (n+1).factorial :=
  taylor_mean_remainder_lagrange_iteratedDeriv hx h

-- 386:4-6 claim IntermediateRemainders | Auxiliary power k+1, from one through n+1, interpolates the Cauchy and Lagrange forms.
theorem p386_l04 {n k : ℕ} (hk : k ≤ n) (hx : a ≠ x)
    (h : ContDiffOn ℝ (n+1) f (uIcc a x)) :
    ∃ y ∈ uIoo a x, f x-taylorWithinEval f n (uIcc a x) a x =
      (x-y)^(n-k)*(x-a)^(k+1)*iteratedDerivWithin (n+1) f (uIcc a x) y /
        (n.factorial*(k+1:ℝ)) := by
  have ne (y : ℝ) (hy : y ∈ uIoo a x) : x-y ≠ 0 := by grind [uIoo]
  obtain ⟨y,hy,r⟩ := taylor_mean_remainder hx h.of_succ
    ((h.differentiableOn_iteratedDerivWithin (by norm_cast; omega)
      (uniqueDiffOn_Icc (min_lt_max.mpr hx))).mono Ioo_subset_Icc_self)
    (g := fun t => (x-t)^(k+1)) (g' := fun t => -((k+1:ℝ)*(x-t)^k)) (by fun_prop)
    (fun t _ => by convert! (((hasDerivAt_id' t).const_sub x).pow (k+1)) using 1 <;> push_cast <;> ring)
    (fun t ht => neg_ne_zero.mpr (mul_ne_zero (by positivity) (pow_ne_zero _ (ne t ht))))
  refine ⟨y,hy,?_⟩
  rw [r,smul_eq_mul,sub_self,zero_pow (by omega : k+1 ≠ 0),
    show (x-y)^n = (x-y)^(n-k)*(x-y)^k by rw [← pow_add,Nat.sub_add_cancel hk]]
  have := ne y hy
  field_simp; ring

abbrev Accumulation := @p380_l77
abbrev PrimitiveDerivative := @lemma_6_3_1
abbrev TangentRemainder := @p381_l21
abbrev ContinuousPrimitiveFamily := @theorem_6_3_1
abbrev GeneralizedPrimitive := @definition_6_3_1
abbrev PiecewisePrimitiveFamily := @theorem_6_3_1_prime
abbrev NewtonLeibniz := @theorem_6_3_2
abbrev DefiniteParts := @proposition_6_3_1
abbrev IntegralTaylor := @proposition_6_3_2
abbrev InteriorTaylorPoint := @p385_l56
abbrev IntermediateRemainders := @p386_l04
end
end Zorich.MathematicalAnalysis1.Chapter06
