import Trench.IntroductionToRealAnalysis.Chapter02.CompactIntervals
import Lebl.BasicAnalysis1.Chapter04.Inverse
import Lebl.BasicAnalysis1.Chapter04.MeanValueExercises
import Mathlib.Analysis.Real.Pi.Bounds
import Lebl.BasicAnalysis1.Chapter04.Oscillation
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! §2.3. Finite slopes at a point and the one-sided traces at the ends. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real Lebl.BasicAnalysis1.Chapter04
variable {f g F G : ℝ → ℝ} {a b c d e : ℝ} {S : Set ℝ}

-- @82:20-33 SlopeLimitDefinition
abbrev definition_2_3_1 := @hasDerivAt_iff_tendsto_slope

-- @82:20-33 DerivativeOnAnInteriorDomain
theorem p082_l20 (h : c ∈ interior S) :
    HasDerivAt f d c ↔ definition_2_1_2 S (slope f c) c d := by
  have u : S ∈ 𝓝[≠] c := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp h)
  exact ⟨fun v => ⟨u,hasDerivAt_iff_tendsto_slope.mp v⟩,
    fun v => hasDerivAt_iff_tendsto_slope.mpr v.2⟩

-- @82:34-39 IncrementAtZero
abbrev p082_l34 := @hasDerivAt_iff_tendsto_slope_zero

-- @82:40-48 HigherDerivativeExistence
def p082_l40 (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  match n with
  | 0 => True
  | k+1 => (∀ᶠ y in 𝓝 x, p082_l40 k f y) ∧ DifferentiableAt ℝ (iteratedDeriv k f) x

-- @83:6-35 PositiveIntegerPowerRule
theorem example_2_3_1 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => y^n) ((n:ℝ)*x^(n-1)) x := hasDerivAt_pow n x

-- @83:40-84:4 SecantApproachesTangent
abbrev p083_l40 := @Lebl.BasicAnalysis1.Chapter04.p155_l28

-- @84:21-29 TangencyByFirstOrderError
def p084_l21 (f : ℝ → ℝ) (c m : ℝ) :=
  Tendsto (fun x => (f x - (f c + m*(x-c)))/(x-c)) (𝓝[≠] c) (𝓝 0)

-- @85:6-11 PointwiseFirstOrderExpansion
theorem lemma_2_3_2 (h : HasDerivAt f d c) :
    ∃ E : ℝ → ℝ, ContinuousAt E c ∧ E c = 0 ∧ ∀ x, f x = f c + (d + E x)*(x-c) := by
  obtain ⟨t,u⟩ := p159_l23 (h.hasDerivWithinAt (s := univ))
  refine ⟨fun x => filledSlope f c d x-d, (continuousWithinAt_univ _ _ |>.mp t).sub continuousAt_const,
    by simp [filledSlope], fun x => ?_⟩
  rw [add_sub_cancel,← u]; ring

-- @85:30-30 DerivativeImpliesContinuity
abbrev theorem_2_3_3 := @HasDerivAt.continuousAt

-- @85:33-86:9 AbsoluteValueCorner
theorem example_2_3_2 :
    Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ abs (0:ℝ) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt abs 1 x) ∧ (∀ x : ℝ, x < 0 → HasDerivAt abs (-1) x) ∧
    Tendsto (slope abs (0:ℝ)) (𝓝[>] 0) (𝓝 1) ∧ Tendsto (slope abs (0:ℝ)) (𝓝[<] 0) (𝓝 (-1)) := by
  refine ⟨continuous_abs,example_4_1_5.2.2,fun x h => (hasDerivAt_id' x).congr_of_eventuallyEq ?_,
    fun x h => (hasDerivAt_id' x).neg.congr_of_eventuallyEq ?_,
    tendsto_const_nhds.congr' ?_,tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [Ioi_mem_nhds h] with y hy using abs_of_pos hy
  · filter_upwards [Iio_mem_nhds h] with y hy using abs_of_neg hy
  · filter_upwards [self_mem_nhdsWithin] with y hy using (example_4_1_5.1 y hy).symm
  · filter_upwards [self_mem_nhdsWithin] with y hy using (example_4_1_5.2.1 y hy).symm

-- @86:14-15 DerivativeSum
theorem theorem_2_3_4_a (u : HasDerivAt f d c) (v : HasDerivAt g e c) :
    HasDerivAt (f+g) (d+e) c := u.add v

-- @86:16-17 ConstantSubtractionRefutesUndifferentiatedTerm
theorem theorem_2_3_4_b_counterexample :
    let f := fun _ : ℝ => (0:ℝ)
    let g := fun _ : ℝ => (1:ℝ)
    HasDerivAt f 0 0 ∧ HasDerivAt g 0 0 ∧ deriv (f-g) 0 ≠ deriv f 0 - g 0 := by
  refine ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,?_⟩
  change deriv (fun _ : ℝ => (0:ℝ)-1) 0 ≠ deriv (fun _ : ℝ => (0:ℝ)) 0 - 1
  simp

-- @86:16-17 CorrectDerivativeDifference
theorem theorem_2_3_4_b_corrected (u : HasDerivAt f d c) (v : HasDerivAt g e c) :
    HasDerivAt (f-g) (d-e) c := u.sub v

-- @86:18-19 DerivativeProduct
theorem theorem_2_3_4_c (u : HasDerivAt f d c) (v : HasDerivAt g e c) :
    HasDerivAt (f*g) (d*g c+f c*e) c := u.mul v

-- @86:20-27 DerivativeQuotient
theorem theorem_2_3_4_d (u : HasDerivAt f d c) (v : HasDerivAt g e c) (p : g c ≠ 0) :
    HasDerivAt (f/g) ((d*g c-f c*e)/(g c)^2) c := u.div v p

-- @86:47-51 ChainRule
theorem theorem_2_3_5 (u : HasDerivAt f d (g c)) (v : HasDerivAt g e c) :
    HasDerivAt (f ∘ g) (d*e) c := u.comp c v

-- @87:29-49 ReciprocalSineChain
theorem example_2_3_3 (h : c ≠ 0) :
    HasDerivAt (fun x : ℝ => sin (1/x)) (cos (1/c)*(-1/c^2)) c := by
  have w := waveDerivative h
  unfold Lebl.BasicAnalysis1.Chapter03.wave at w
  simpa [neg_div,one_div] using w

-- @87:40-49 MissingInnerPrimeAtOne
theorem p087_l40_counterexample : cos (1/(1:ℝ))*(1/1) ≠ cos (1/1)*(-1/(1:ℝ)^2) := by
  have h := cos_pos_of_mem_Ioo (show (1:ℝ) ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩)
  norm_num; linarith

-- @88:11-25 OneSidedSlopeTests
theorem p088_l11 :
    (HasDerivWithinAt f d (Ici c) c ↔ Tendsto (slope f c) (𝓝[>] c) (𝓝 d)) ∧
    (HasDerivWithinAt f d (Iic c) c ↔ Tendsto (slope f c) (𝓝[<] c) (𝓝 d)) := by
  simp only [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left,Iic_sdiff_right,and_self]

-- @88:26-33 MatchingSideDerivatives
theorem p088_l26 : HasDerivAt f d c ↔
    HasDerivWithinAt f d (Iic c) c ∧ HasDerivWithinAt f d (Ici c) c := by
  rw [p088_l11.1,p088_l11.2,hasDerivAt_iff_tendsto_slope_left_right]

def splice (x : ℝ) := if x ≤ 0 then x^3 else x^2*sin (1/x)

-- @88:37-78 SpliceDerivative
theorem example_2_3_4 (x : ℝ) :
    HasDerivAt splice (if x < 0 then 3*x^2 else if x = 0 then 0 else 2*x*sin (1/x)-cos (1/x)) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [if_pos h]
    have t : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
    exact t.congr_of_eventuallyEq (eventuallyEq_of_mem (Iio_mem_nhds h) fun _ e => if_pos (le_of_lt e))
  · subst x
    rw [if_neg (lt_irrefl _),if_pos rfl,hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have t := (theorem_2_1_6.mp (approach 0)).1.pow 2
      norm_num at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (e : y < 0)
      simp [slope_def_field,splice,e.le]; field_simp [e.ne]
    · refine (theorem_2_1_6.mp example_2_1_6.1).2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (e : 0 < y)
      simp [slope_def_field,splice,e.not_ge]; field_simp
  · rw [if_neg h.not_gt,if_neg h.ne']
    have t := (hasDerivAt_pow 2 x).fun_mul (example_2_3_3 h.ne')
    apply (t.congr_deriv (by norm_num; field_simp; ring)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y (e : 0 < y) using if_neg e.not_ge

-- @89:3-7 SpliceDerivativeHasNoRightTrace
theorem p089_l03 : ¬ ∃ l, Tendsto (deriv splice) (𝓝[>] 0) (𝓝 l) := by
  rintro ⟨l,t⟩
  have h := ((theorem_2_1_6.mp example_2_1_6.1).2.const_mul 2).sub t
  have q : Tendsto (fun x : ℝ => cos (1/x)) (𝓝[>] 0) (𝓝 (2*0-l)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x)
    rw [(example_2_3_4 x).deriv,if_neg p.not_gt,if_neg p.ne']; ring
  have w (a : ℝ) : cos a = 2*0-l := by
    have v := q.comp (tendsto_inv_atTop_nhdsGT_zero.comp (phase a))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      by simp [Function.comp_def,one_div,cos_add_nat_mul_two_pi])) v
  have a := w 0; have b := w π; rw [cos_zero] at a; rw [cos_pi] at b; linarith

-- @89:10-14 SegmentDerivative
abbrev definition_2_3_6_a := Lebl.BasicAnalysis1.Chapter04.DerivativesOn

-- @89:15-19 SegmentContinuousDerivative
def definition_2_3_6_b (f F : ℝ → ℝ) (a b : ℝ) :=
  DerivativesOn f F (Icc a b) ∧ ContinuousOn F (Icc a b)

theorem segmentSlopes (p : a < b) :
    definition_2_3_6_a f F (Icc a b) ↔ InteriorD f F a b ∧
      HasDerivWithinAt f (F a) (Ici a) a ∧ HasDerivWithinAt f (F b) (Iic b) b := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2),
      (p155_l39 p).1.mp (h a (left_mem_Icc.mpr p.le)),
      (p155_l39 p).2.mp (h b (right_mem_Icc.mpr p.le))⟩
  · rintro ⟨h,l,r⟩ x ⟨u,v⟩
    rcases u.eq_or_lt with e|u
    · subst x; exact (p155_l39 p).1.mpr l
    rcases v.eq_or_lt with e|v
    · subst x; exact (p155_l39 p).2.mpr r
    exact (h x ⟨u,v⟩).hasDerivWithinAt

theorem segmentSlopeTraces (p : a < b) :
    definition_2_3_6_b f F a b ↔ definition_2_3_6_a f F (Icc a b) ∧
      ContinuousOn F (Ioo a b) ∧ Tendsto F (𝓝[>] a) (𝓝 (F a)) ∧
      Tendsto F (𝓝[<] b) (𝓝 (F b)) := by
  constructor
  · rintro ⟨h,t⟩
    exact ⟨h,t.mono Ioo_subset_Icc_self,
      (t a (left_mem_Icc.mpr p.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT p) Ioo_subset_Icc_self)),
      (t b (right_mem_Icc.mpr p.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT p) Ioo_subset_Icc_self))⟩
  · rintro ⟨h,t,l,r⟩
    refine ⟨h,?_⟩
    rintro x ⟨u,v⟩
    rcases u.eq_or_lt with e|u
    · subst x
      apply Lebl.BasicAnalysis1.Chapter03.punctContinuous.mpr
      exact l.mono_left (nhdsWithin_mono _ fun _ m => lt_of_le_of_ne m.1.1 (Ne.symm m.2))
    rcases v.eq_or_lt with e|v
    · subst x
      apply Lebl.BasicAnalysis1.Chapter03.punctContinuous.mpr
      exact r.mono_left (nhdsWithin_mono _ fun _ m => lt_of_le_of_ne m.1.2 m.2)
    exact (t.continuousAt (Ioo_mem_nhds u v)).continuousWithinAt

-- @89:21-33 RelativeLocalExtrema
abbrev p089_l21 (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := c ∈ D ∧ IsLocalExtrOn f D c

-- @90:30-31 StationaryInteriorExtremum
theorem theorem_2_3_7 (u : HasDerivAt f d c) (h : IsLocalExtr f c) : d = 0 :=
  h.hasDerivAt_eq_zero u

-- @90:47-48 CriticalPoint
abbrev p090_l47 (f : ℝ → ℝ) (c : ℝ) := HasDerivAt f 0 c

-- @90:48-49 CriticalCubicNotExtreme
theorem p090_l48 : HasDerivAt (fun x : ℝ => x^3) 0 0 ∧ ¬ IsLocalExtr (fun x : ℝ => x^3) 0 := by
  refine ⟨by simpa using hasDerivAt_pow 3 (0:ℝ),?_⟩
  rintro (m|m)
  · obtain ⟨x,h,e⟩ := ((show ∀ᶠ x in 𝓝[<] (0:ℝ), x < 0 from self_mem_nhdsWithin).and
      (m.filter_mono nhdsWithin_le_nhds)).exists
    exact not_lt.mpr e ((show Odd 3 from by decide).strictMono_pow h)
  · obtain ⟨x,h,e⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (m.filter_mono nhdsWithin_le_nhds)).exists
    exact not_lt.mpr e ((show Odd 3 from by decide).strictMono_pow h)

-- @91:9-11 Rolle
abbrev theorem_2_3_8 := @Lebl.BasicAnalysis1.Chapter04.theorem_4_2_3

-- @91:20-22 DerivativesTakeIntermediateValues
abbrev theorem_2_3_9 := @Lebl.BasicAnalysis1.Chapter04.theorem_4_2_11

-- @92:8-12 TwoFunctionMeanValue
abbrev theorem_2_3_10 := @Lebl.BasicAnalysis1.Chapter04.theorem_4_2_5

-- @92:22-26 SecantEqualsDerivative
theorem theorem_2_3_11 (p : a < b) (u : ContinuousOn f (Icc a b)) (v : InteriorD f F a b) :
    ∃ x ∈ Ioo a b, F x = (f b-f a)/(b-a) := by
  obtain ⟨x,h,t⟩ := theorem_4_2_4 p u v
  exact ⟨x,h,(eq_div_iff (sub_ne_zero.mpr p.ne')).mpr t.symm⟩

-- @92:32-37 UnorderedIncrementFormula
theorem p092_l32 (i : S.OrdConnected) (u : DerivativesOn f F S) (x y : ℝ)
    (hx : x ∈ S) (hy : y ∈ S) (h : x ≠ y) :
    ∃ z ∈ uIoo x y, f y-f x = F z*(y-x) := by
  rcases h.lt_or_gt with e|e
  · obtain ⟨z,m,_,t⟩ := segmentIncrement i u hx hy e
    exact ⟨z,by simpa [uIoo,min_eq_left e.le,max_eq_right e.le] using m,t⟩
  · obtain ⟨z,m,_,t⟩ := segmentIncrement i u hy hx e
    exact ⟨z,by simpa [uIoo,min_eq_right e.le,max_eq_left e.le] using m,by linarith⟩

-- @93:3-3 ZeroDerivativeForcesConstancy
abbrev theorem_2_3_12 := @Lebl.BasicAnalysis1.Chapter04.proposition_4_2_6

-- @93:4-11 FourMonotonicityTests
theorem theorem_2_3_13 (i : S.OrdConnected) (h : DerivativesOn f F S) :
    ((∀ x ∈ S, 0 < F x) → StrictMonoOn f S) ∧ ((∀ x ∈ S, 0 ≤ F x) → MonotoneOn f S) ∧
    ((∀ x ∈ S, F x < 0) → StrictAntiOn f S) ∧ ((∀ x ∈ S, F x ≤ 0) → AntitoneOn f S) := by
  obtain ⟨p,q⟩ := proposition_4_2_8 i h
  refine ⟨p,?_,q,?_⟩ <;> intro u x hx y hy e <;>
    rcases e.eq_or_lt with rfl|v
  · exact le_rfl
  · obtain ⟨z,_,hz,w⟩ := segmentIncrement i h hx hy v
    exact sub_nonneg.mp (w.symm ▸ mul_nonneg (u z hz) (sub_nonneg.mpr v.le))
  · exact le_rfl
  · obtain ⟨z,_,hz,w⟩ := segmentIncrement i h hx hy v
    exact sub_nonpos.mp (w.symm ▸ mul_nonpos_of_nonpos_of_nonneg (u z hz) (sub_nonneg.mpr v.le))

-- @93:12-18 BoundedSlopeGivesLipschitzControl
abbrev theorem_2_3_14 := @Lebl.BasicAnalysis1.Chapter04.boundedSlopes

-- @93:19-20 LipschitzCondition
abbrev p093_l19 := Lebl.BasicAnalysis1.Chapter03.Lip

abbrev SlopeLimitDefinition := @definition_2_3_1
abbrev DerivativeOnAnInteriorDomain := @p082_l20
abbrev IncrementAtZero := @p082_l34
abbrev HigherDerivativeExistence := @p082_l40
abbrev PositiveIntegerPowerRule := @example_2_3_1
abbrev SecantApproachesTangent := @p083_l40
abbrev TangencyByFirstOrderError := @p084_l21
abbrev PointwiseFirstOrderExpansion := @lemma_2_3_2
abbrev DerivativeImpliesContinuity := @theorem_2_3_3
abbrev AbsoluteValueCorner := @example_2_3_2
abbrev DerivativeSum := @theorem_2_3_4_a
abbrev ConstantSubtractionRefutesUndifferentiatedTerm := @theorem_2_3_4_b_counterexample
abbrev CorrectDerivativeDifference := @theorem_2_3_4_b_corrected
abbrev DerivativeProduct := @theorem_2_3_4_c
abbrev DerivativeQuotient := @theorem_2_3_4_d
abbrev ChainRule := @theorem_2_3_5
abbrev ReciprocalSineChain := @example_2_3_3
abbrev MissingInnerPrimeAtOne := @p087_l40_counterexample
abbrev OneSidedSlopeTests := @p088_l11
abbrev MatchingSideDerivatives := @p088_l26
abbrev SpliceDerivative := @example_2_3_4
abbrev SpliceDerivativeHasNoRightTrace := @p089_l03
abbrev SegmentDerivative := @definition_2_3_6_a
abbrev SegmentContinuousDerivative := @definition_2_3_6_b
abbrev RelativeLocalExtrema := @p089_l21
abbrev StationaryInteriorExtremum := @theorem_2_3_7
abbrev CriticalPoint := @p090_l47
abbrev CriticalCubicNotExtreme := @p090_l48
abbrev Rolle := @theorem_2_3_8
abbrev DerivativesTakeIntermediateValues := @theorem_2_3_9
abbrev TwoFunctionMeanValue := @theorem_2_3_10
abbrev SecantEqualsDerivative := @theorem_2_3_11
abbrev UnorderedIncrementFormula := @p092_l32
abbrev ZeroDerivativeForcesConstancy := @theorem_2_3_12
abbrev FourMonotonicityTests := @theorem_2_3_13
abbrev BoundedSlopeGivesLipschitzControl := @theorem_2_3_14
abbrev LipschitzCondition := @p093_l19

end
end Trench.IntroductionToRealAnalysis.Chapter02
