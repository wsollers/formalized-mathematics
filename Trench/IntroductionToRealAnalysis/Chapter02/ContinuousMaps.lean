import Trench.IntroductionToRealAnalysis.Chapter02.Continuity
import Mathlib.Topology.Order.Lattice

/-! §2.2. Discrete images, compositions and continuous characters. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real Lebl.BasicAnalysis1.Chapter03
variable {f g : ℝ → ℝ} {a b c L : ℝ} {S D : Set ℝ}

-- @79:3-10 SignedRationalIndicator
theorem exercise_2_2_6 (x : ℝ) : ¬ ContinuousAt (fun t => 2*dirichlet t-1) x := by
  intro h
  have e : (fun t => (2*dirichlet t-1+1)/2) = dirichlet := by ext; ring
  apply example_3_2_11 x
  rw [← e]
  exact (h.add continuousAt_const).div_const _

-- @79:11-14 DenominatorWeightsOnPositiveRay
theorem exercise_2_2_7 : ContinuousAt popcorn c ↔ Irrational c :=
  (continuousWithinAt_univ popcorn c).symm.trans (popcornAtCluster (clusterReal c))

-- @79:15-18 FiniteRangeLocalConstancy
theorem exercise_2_2_8 (d : D ∈ 𝓝 c) (h : (f '' D).Finite) :
    ContinuousAt f c ↔ ∀ᶠ x in 𝓝 c, f x = f c := by
  constructor
  · intro t
    have s := (h.diff (t := {f c})).isClosed.isOpen_compl.mem_nhds
      (show f c ∈ (f '' D \ {f c})ᶜ by simp)
    filter_upwards [d,t s] with x hx e
    exact by_contra fun a => e ⟨mem_image_of_mem f hx,a⟩
  · exact fun t => tendsto_const_nhds.congr' (EventuallyEq.symm t)

-- @79:19-26 IndicatorInteriorCriterion
theorem exercise_2_2_9 (T : Set ℝ) (c : ℝ) :
    ContinuousAt (T.indicator fun _ => (1:ℝ)) c ↔ c ∈ interior T ∪ interior Tᶜ := by
  classical
  have fin : (T.indicator (fun _ => (1:ℝ)) '' univ).Finite := by
    apply (show ({0,1} : Set ℝ).Finite by simp).subset
    rintro _ ⟨x,_,rfl⟩; by_cases e : x ∈ T <;> simp [e]
  rw [exercise_2_2_8 univ_mem fin,mem_union,mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  by_cases h : c ∈ T
  · simp [h,Set.indicator,show Tᶜ ∉ 𝓝 c from fun t => mem_of_mem_nhds t h,Filter.Eventually]
  · simp [h,Set.indicator,show T ∉ 𝓝 c from fun t => h (mem_of_mem_nhds t),Filter.Eventually]; rfl

-- @79:27-29 EqualityFromDenseAgreement
theorem exercise_2_2_10 (u : ContinuousOn f D) (v : ContinuousOn g D) (h : S ⊆ D)
    (k : D ⊆ closure S) (e : EqOn f g S) : EqOn f g D := by
  intro x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (k hx)
  exact tendsto_nhds_unique ((u x hx).mono h).tendsto
    (((v x hx).mono h).tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ m => (e m).symm))

-- @79:30-36 LogContinuityFromIdentityAtOne
theorem exercise_2_2_11 (u : Tendsto f (𝓝[≠] 1) (𝓝 0))
    (h : ∀ x y, 0 < x → 0 < y → f x + f y = f (x*y)) (p : 0 < c) : ContinuousAt f c := by
  have z : f 1 = 0 := by simpa using h 1 1 one_pos one_pos
  have t : ContinuousAt f 1 := continuousAt_iff_punctured_nhds.mpr (by rwa [z])
  have r : Tendsto (fun x => x/c) (𝓝 c) (𝓝 1) := by
    simpa [div_self p.ne'] using (show Tendsto (fun x => x) (𝓝 c) (𝓝 c) from tendsto_id).div_const c
  have w := (t.tendsto.comp r).add_const (f c)
  rw [z,zero_add] at w
  refine w.congr' ?_
  filter_upwards [Ioi_mem_nhds p] with x (hx : 0 < x)
  simp [Function.comp_def,h _ _ (div_pos hx p) p,div_mul_cancel₀ _ p.ne']

-- @79:37-44 MultiplicativeTranslationContinuity
theorem exercise_2_2_12 (u : Tendsto f (𝓝[≠] 0) (𝓝 1))
    (h : ∀ x y, f (x+y) = f x*f y) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [continuousAt_iff_punctured_nhds]
  have t : Tendsto (fun y => y-x) (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (approach x).sub_const x,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y e using sub_ne_zero.mpr e
  simpa [Function.comp_def,← h] using (u.comp t).mul_const (f x)

-- @79:46-46 HyperbolicContinuity
theorem exercise_2_2_13_a : Continuous sinh ∧ Continuous cosh := ⟨continuous_sinh,continuous_cosh⟩

-- @79:47-48 HyperbolicQuotientDomains
theorem exercise_2_2_13_b :
    Continuous tanh ∧ ContinuousOn (fun x => cosh x/sinh x) {0}ᶜ ∧ sinh 0 = 0 := by
  refine ⟨?_,continuous_cosh.continuousOn.div continuous_sinh.continuousOn
    (fun _ e => sinh_ne_zero.mpr e),sinh_zero⟩
  simp_rw [show tanh = fun x => (exp x-exp (-x))/(exp x+exp (-x)) by ext; rw [tanh_eq]]
  fun_prop (disch := intros; positivity)

-- @79:49-59 CircularContinuityFromChordIdentity
theorem exercise_2_2_14 (u : Tendsto g (𝓝[≠] 0) (𝓝 1))
    (h : ∀ x y, g (x-y) = g x*g y + f x*f y) (e : ∀ x, f x^2+g x^2 = 1) :
    Continuous f ∧ Continuous g := by
  have t (x : ℝ) : Tendsto (fun y => y-x) (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (approach x).sub_const x,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y m using sub_ne_zero.mpr m
  constructor <;> apply continuous_iff_continuousAt.mpr <;> intro x <;>
    rw [continuousAt_iff_punctured_nhds] <;> apply Metric.tendsto_nhds.mpr <;> intro ε p <;>
    filter_upwards [(u.comp (t x)).eventually (lt_mem_nhds
      (show 1-ε^2/2 < 1 by nlinarith))] with y hy <;>
    change 1-ε^2/2 < g (y-x) at hy <;> rw [h] at hy <;>
    rw [Real.dist_eq,abs_lt] <;> constructor <;>
    nlinarith [e x,e y,sq_nonneg (f x-f y),sq_nonneg (g x-g y)]

-- @79:61-62 StrictLowerPersists
theorem exercise_2_2_15_a (u : ContinuousAt f c) (p : a < f c) :
    ∀ᶠ x in 𝓝 c, a < f x := u.eventually (lt_mem_nhds p)

-- @79:63-64 StrictUpperPersists
theorem exercise_2_2_15_b (u : ContinuousAt f c) (p : f c < a) :
    ∀ᶠ x in 𝓝 c, f x < a := u.eventually (gt_mem_nhds p)

-- @79:65-67 UpperBoundPassesToClosure
theorem exercise_2_2_15_c (u : ContinuousAt f c) (p : c ∈ closure S)
    (h : ∀ x ∈ S, f x ≤ a) : f c ≤ a := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp p
  exact le_of_tendsto (u.continuousWithinAt (s := S)).tendsto
    (eventually_mem_nhdsWithin.mono h)

-- @79:68-70 SideBoundsAndSideAccumulation
theorem exercise_2_2_15_d (u : ContinuousWithinAt f D c) :
    (a < f c → ∀ᶠ x in 𝓝[D] c, a < f x) ∧ (f c < a → ∀ᶠ x in 𝓝[D] c, f x < a) ∧
    (c ∈ closure (S ∩ D) → (∀ x ∈ S, f x ≤ a) → f c ≤ a) := by
  refine ⟨fun p => u.eventually (lt_mem_nhds p),fun p => u.eventually (gt_mem_nhds p),?_⟩
  intro p h
  haveI := mem_closure_iff_nhdsWithin_neBot.mp p
  exact le_of_tendsto (u.mono inter_subset_right).tendsto
    (eventually_mem_nhdsWithin.mono fun _ m => h _ m.1)

-- @80:3-5 ModulusForgetsSign
theorem exercise_2_2_16 :
    (ContinuousAt f c → ContinuousAt (fun x => |f x|) c) ∧
    ∃ u : ℝ → ℝ, ContinuousAt (fun x => |u x|) c ∧ ¬ ContinuousAt u c := by
  refine ⟨fun h => h.abs, fun x => 2*dirichlet x-1,?_,exercise_2_2_6 c⟩
  convert (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) c) using 1
  ext x; dsimp only; unfold dirichlet; split <;> norm_num

-- @80:9-10 ArithmeticContinuityProof
abbrev exercise_2_2_18 := @theorem_2_2_5

-- @80:12-13 FiniteContinuousSumsAndProducts
theorem exercise_2_2_19_a {ι : Type*} (t : Finset ι) (u : ι → ℝ → ℝ)
    (h : ∀ i, ContinuousOn (u i) S) :
    ContinuousOn (fun x => ∑ i ∈ t, u i x) S ∧ ContinuousOn (fun x => ∏ i ∈ t, u i x) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha,Finset.prod_insert ha]
    exact ⟨(h a).add ih.1,(h a).mul ih.2⟩

-- @80:14-16 ContinuousRationalExpression
theorem exercise_2_2_19_b (n m : ℕ) (u v : ℕ → ℝ) :
    let p := fun x : ℝ => ∑ i ∈ Finset.range (n+1), u i*x^i
    let q := fun x : ℝ => ∑ i ∈ Finset.range (m+1), v i*x^i
    ContinuousOn (p/q) {x | q x ≠ 0} := by
  exact (exercise_2_2_19_a _ (fun i x => u i*x^i) (by intro; fun_prop)).1.div
    (exercise_2_2_19_a _ (fun i x => v i*x^i) (by intro; fun_prop)).1 fun _ h => h

-- @80:18-20 BinaryMaximum
theorem exercise_2_2_20_a (u : ContinuousAt f c) (v : ContinuousAt g c) :
    ContinuousAt (fun x => max (f x) (g x)) c := u.max v

-- @80:21-24 FiniteMaximum
abbrev exercise_2_2_20_b := @ContinuousAt.finset_sup'_apply

-- @80:27-28 RootAndSemicircleComposites
theorem exercise_2_2_21_a (x : ℝ) : (0 ≤ 1-x^2 ↔ x ∈ Icc (-1) 1) ∧
    (0 ≤ x ∧ 1-(√x)^2 = 1-x ↔ x ∈ Ici 0) :=
  ⟨(p040_l31 x).1,⟨And.left,fun h => ⟨h,by rw [sq_sqrt h]⟩⟩⟩

-- @80:29-30 LogSineCompositeDomains
theorem exercise_2_2_21_b :
    (definition_2_2_6 (Ioi 0) univ log sin).1 = {x | 0 < sin x} ∧
    (definition_2_2_6 univ (Ioi 0) sin log).1 = Ioi 0 := by simp [definition_2_2_6,Ioi]

-- @80:31-34 CosineAndReciprocalCompositeDomains
theorem exercise_2_2_21_c (x : ℝ) :
    (1-cos x^2 ≠ 0 ↔ ∀ n : ℤ, x ≠ n*π) ∧ (1-x^2 ≠ 0 ↔ x ≠ -1 ∧ x ≠ 1) := by
  rw [show 1-cos x^2 = sin x^2 by linarith [sin_sq_add_cos_sq x],
    show 1-x^2 = (1+x)*(1-x) by ring]
  exact ⟨by simpa using (p040_l31 x).2,by rw [Ne,mul_eq_zero]; grind⟩

-- @80:35-36 DoubleAngleRootCompositeDomains
theorem exercise_2_2_21_d :
    (definition_2_2_6 (Ici 0) univ sqrt (fun x => sin (2*x))).1 = {x | 0 ≤ sin (2*x)} ∧
    (definition_2_2_6 univ (Ici 0) (fun x => sin (2*x)) sqrt).1 = Ici 0 := by
  simp [definition_2_2_6,Ici]

-- @80:38-41 SubstitutionIntoContinuousMap
theorem exercise_2_2_22_a {F : Filter ℝ} (u : Tendsto g F (𝓝 L)) (v : ContinuousAt f L) :
    Tendsto (f ∘ g) F (𝓝 (f L)) := v.tendsto.comp u

-- @80:42-43 RightSubstitution
abbrev exercise_2_2_22_b := @exercise_2_2_22_a

-- @80:44-45 LeftSubstitution
abbrev exercise_2_2_22_c := @exercise_2_2_22_a

theorem composeAt (g f : ℝ → ℝ) (u : ContinuousAt g c) (v : ContinuousAt f (g c)) :
    ContinuousAt (fun x => f (g x)) c :=
  (theorem_2_2_7 (f := f) (D := univ) u ⟨univ_mem,v⟩).2

-- @80:49-51 SemicircleIncludingSideContinuity
theorem exercise_2_2_23_a : ContinuousOn (fun x : ℝ => √(1-x^2)) (Icc (-1) 1) ∧
    interior (Icc (-1:ℝ) 1) = Ioo (-1) 1 :=
  ⟨fun _ _ => (composeAt (fun x => 1-x^2) sqrt (by fun_prop)
    continuous_sqrt.continuousAt).continuousWithinAt,interior_Icc⟩

-- @80:52-52 SineOfGaussian
theorem exercise_2_2_23_b : Continuous (fun x : ℝ => sin (exp (-(x^2)))) :=
  continuous_iff_continuousAt.mpr fun _ =>
    composeAt (fun x => exp (-(x^2))) sin (by fun_prop) continuous_sin.continuousAt

-- @80:53-53 LogSineContinuity
theorem exercise_2_2_23_c (h : sin c ≠ -1) :
    ContinuousAt (fun x => log (1+sin x)) c ∧ 0 < 1+sin c := by
  have p : 0 < 1+sin c := by linarith [(neg_one_le_sin c).lt_of_ne h.symm]
  exact ⟨composeAt (fun x => 1+sin x) log (by fun_prop) (continuousAt_log p.ne'),p⟩

-- @80:54-54 ExponentialWithExcludedHalf
theorem exercise_2_2_23_d (h : c ≠ 1/2) :
    ContinuousAt (fun x => exp (-1/(1-2*x))) c :=
  composeAt (fun x => -1/(1-2*x)) exp (by fun_prop (disch := intro e; apply h; linarith)) continuous_exp.continuousAt

-- @80:55-57 SineOfInverseSquare
theorem exercise_2_2_23_e (h : c ≠ 1) :
    ContinuousAt (fun x : ℝ => sin (1/(x-1)^2)) c :=
  composeAt (fun x => 1/(x-1)^2) sin (by fun_prop (disch := exact pow_ne_zero _ (sub_ne_zero.mpr h)))
    continuous_sin.continuousAt

-- @80:58-62 SineOfSecant
theorem exercise_2_2_23_f (h : cos c ≠ 0) :
    ContinuousAt (fun x => sin (1/cos x)) c :=
  composeAt (fun x => 1/cos x) sin (by fun_prop (disch := assumption)) continuous_sin.continuousAt

-- @80:63-63 ReciprocalRootOfCosineSquare
theorem exercise_2_2_23_g (h : cos c ≠ 0) :
    ContinuousAt (fun x => 1/√(1-sin x^2)) c := by
  have p : 0 < 1-sin c^2 := by linarith [sin_sq_add_cos_sq c,sq_pos_of_ne_zero h]
  exact composeAt (fun x => √(1-sin x^2)) (fun y => 1/y) (by fun_prop)
    (continuousAt_const.div continuousAt_id (sqrt_pos.mpr p).ne')

-- @80:64-64 CotangentOfGaussianDeficit
theorem exercise_2_2_23_h (h : c ≠ 0) :
    let u := fun x : ℝ => 1-exp (-(x^2))
    ContinuousAt (fun x => cos (u x)/sin (u x)) c ∧ sin (u 0) = 0 := by
  have p : 0 < 1-exp (-(c^2)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_ne_zero h)))
  have q := sin_pos_of_pos_of_lt_pi p (by linarith [two_le_pi,exp_pos (-(c^2))])
  exact ⟨composeAt (fun x => 1-exp (-(x^2))) (fun y => cos y/sin y) (by fun_prop)
    (continuous_cos.continuousAt.div continuous_sin.continuousAt q.ne'),by simp⟩

-- @80:65-66 ReciprocalPhaseCosine
theorem exercise_2_2_23_i (h : c ≠ 0) : ContinuousAt (fun x => cos (1/x)) c :=
  composeAt (fun x => 1/x) cos (by fun_prop (disch := assumption)) continuous_cos.continuousAt

abbrev SignedRationalIndicator := @exercise_2_2_6
abbrev DenominatorWeightsOnPositiveRay := @exercise_2_2_7
abbrev FiniteRangeLocalConstancy := @exercise_2_2_8
abbrev IndicatorInteriorCriterion := @exercise_2_2_9
abbrev EqualityFromDenseAgreement := @exercise_2_2_10
abbrev LogContinuityFromIdentityAtOne := @exercise_2_2_11
abbrev MultiplicativeTranslationContinuity := @exercise_2_2_12
abbrev HyperbolicContinuity := @exercise_2_2_13_a
abbrev HyperbolicQuotientDomains := @exercise_2_2_13_b
abbrev CircularContinuityFromChordIdentity := @exercise_2_2_14
abbrev StrictLowerPersists := @exercise_2_2_15_a
abbrev StrictUpperPersists := @exercise_2_2_15_b
abbrev UpperBoundPassesToClosure := @exercise_2_2_15_c
abbrev SideBoundsAndSideAccumulation := @exercise_2_2_15_d
abbrev ModulusForgetsSign := @exercise_2_2_16
abbrev ArithmeticContinuityProof := @exercise_2_2_18
abbrev FiniteContinuousSumsAndProducts := @exercise_2_2_19_a
abbrev ContinuousRationalExpression := @exercise_2_2_19_b
abbrev BinaryMaximum := @exercise_2_2_20_a
abbrev FiniteMaximum := @exercise_2_2_20_b
abbrev RootAndSemicircleComposites := @exercise_2_2_21_a
abbrev LogSineCompositeDomains := @exercise_2_2_21_b
abbrev CosineAndReciprocalCompositeDomains := @exercise_2_2_21_c
abbrev DoubleAngleRootCompositeDomains := @exercise_2_2_21_d
abbrev SubstitutionIntoContinuousMap := @exercise_2_2_22_a
abbrev RightSubstitution := @exercise_2_2_22_b
abbrev LeftSubstitution := @exercise_2_2_22_c
abbrev SemicircleIncludingSideContinuity := @exercise_2_2_23_a
abbrev SineOfGaussian := @exercise_2_2_23_b
abbrev LogSineContinuity := @exercise_2_2_23_c
abbrev ExponentialWithExcludedHalf := @exercise_2_2_23_d
abbrev SineOfInverseSquare := @exercise_2_2_23_e
abbrev SineOfSecant := @exercise_2_2_23_f
abbrev ReciprocalRootOfCosineSquare := @exercise_2_2_23_g
abbrev CotangentOfGaussianDeficit := @exercise_2_2_23_h
abbrev ReciprocalPhaseCosine := @exercise_2_2_23_i

end
end Trench.IntroductionToRealAnalysis.Chapter02
