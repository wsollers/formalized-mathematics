import Trench.IntroductionToRealAnalysis.Chapter06.OperatorSize
import Trench.IntroductionToRealAnalysis.Chapter06.Rows
import Trench.IntroductionToRealAnalysis.Chapter05.Chain
import Trench.IntroductionToRealAnalysis.Chapter05.RelativeLimits
import Trench.IntroductionToRealAnalysis.Chapter05.SmoothPartials
import Mathlib.Topology.Instances.RealVectorSpace

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Metric Matrix
open scoped Topology
open Chapter05 (E rowAt)
open Chapter05.Partials (axis part HasPartial coord axisExpansion)
variable {n m k : ℕ} {F : E n → E m} {G : E k → E n} {a : E n} {u : E k}
    {S : Set (E n)} {A : Mat m n}

lemma coordinateLimit {α : Type*} {l : Filter α} {f : α → E m} {y : E m} :
    Tendsto f l (𝓝 y) ↔ ∀ i, Tendsto (fun z => f z i) l (𝓝 (y i)) := by
  constructor
  · exact fun h i => (Chapter05.Partials.coord i).continuous.continuousAt.tendsto.comp h
  · intro h
    have t : Tendsto (fun z => WithLp.ofLp (f z)) l (𝓝 (WithLp.ofLp y)) :=
      tendsto_pi_nhds.mpr h
    exact (PiLp.continuous_toLp (p := 2) (fun _ : Fin m => ℝ)).continuousAt.tendsto.comp t

theorem p389_l04 : ContinuousWithinAt F S a ↔ ∀ i, ContinuousWithinAt (fun x => F x i) S a :=
  coordinateLimit

theorem theorem_6_2_1 (ha : a ∈ S) (h : AccPt a (𝓟 S)) :
    (∀ i, Chapter05.definition_5_2_6 S (fun x => F x i) a) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ‖x-a‖ < δ → ‖F x-F a‖ < ε := by
  simp only [Chapter05.p319_l20,ha,h,true_and]
  rw [← p389_l04,Metric.continuousWithinAt_iff]
  simp [dist_eq_norm]

abbrev p389_l17 := @tendsto_iff_dist_tendsto_zero

theorem p389_l20 (ha : a ∈ S) (h : AccPt a (𝓟 S)) :
    (∀ i, Chapter05.definition_5_2_6 S (fun x => F x i) a) ↔
    Tendsto F (𝓝[S \ {a}] a) (𝓝 (F a)) := by
  simp only [Chapter05.p319_l20,ha,h,true_and,← p389_l04]
  exact continuousWithinAt_sdiff_self.symm

theorem example_6_2_1 (x y : E 3) {ε : ℝ} (e : 0 < ε) :
    let L := act !![1,1,1;2,-3,1;2,1,-1]
    Continuous L ∧ ‖L x-L y‖^2 ≤ 23*‖x-y‖^2 ∧
      (‖x-y‖ < ε/Real.sqrt 23 → ‖L x-L y‖ < ε) := by
  intro L
  have h : ‖L x-L y‖^2 ≤ 23*‖x-y‖^2 := by
    have h := (p379_l03 (!![1,1,1;2,-3,1;2,1,-1] : Mat 3 3) (x-y)).2
    norm_num [Fin.sum_univ_succ] at h
    exact h
  refine ⟨L.continuous,h,fun t => ?_⟩
  have b := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 23)).mp t
  have d := pow_lt_pow_left₀ b (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at d; nlinarith

abbrev p389_l51 := @differentiableAt_piLp

def p391_l77 (F : E n → E m) (a : E n) : Mat m n :=
  Matrix.of fun i j => part (fun x => F x i) a j
abbrev D {n m : ℕ} := @p391_l77 n m

abbrev p391_l65 := @Chapter05.component

theorem p392_l03 (h : DifferentiableAt ℝ F a) : act (D F a) = fderiv ℝ F a := by
  ext v i
  change ∑ j, part (fun x => F x i) a j*v j = (coord i ∘L fderiv ℝ F a) v
  rw [axisExpansion ((coord i).hasFDerivAt.comp a h.hasFDerivAt)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma act_inj : Function.Injective (act : Mat m n → E n →L[ℝ] E m) := by
  intro A B e; ext i j; exact (act_axis A j i).symm.trans ((congrArg (fun L : E n →L[ℝ] E m => L (axis j) i) e).trans (act_axis B j i))

lemma valueOfDerivative (d : HasFDerivAt F (act A) a) : D F a = A :=
  act_inj ((p392_l03 d.differentiableAt).trans d.fderiv)

lemma byRows (h : DifferentiableAt ℝ F a) (r : ∀ i, rowAt (fun x => F x i) a (A i)) :
    HasFDerivAt F (act A) a := by
  have e : D F a = A := by ext i j; exact (r i j).lineDeriv
  rw [← e,p392_l03 h]; exact h.hasFDerivAt

def p390_l82 (b : E m) (A : Mat m n) (a x : E n) := b+act A (x-a)
abbrev tangent {n m : ℕ} (b : E m) (A : Mat m n) (a x : E n) := p390_l82 b A a x

def p390_l03 (F : E n → E m) (a : E n) (A : Mat m n) :=
  Tendsto (fun x => ‖x-a‖⁻¹ • (F x-F a-act A (x-a))) (𝓝[≠] a) (𝓝 0)
abbrev Approx {n m : ℕ} := @p390_l03 n m

lemma error_iff : Approx F a A ↔ HasFDerivAt F (act A) a := by
  let u := fun x => ‖x-a‖⁻¹ • (F x-F a-act A (x-a))
  have e : u a = 0 := by simp [u]
  have t : Approx F a A ↔ ContinuousAt u a := by
    rw [← continuousWithinAt_univ,← continuousWithinAt_sdiff_self,
      ← compl_eq_univ_sdiff,ContinuousWithinAt,e]; rfl
  rw [t,ContinuousAt,e,tendsto_zero_iff_norm_tendsto_zero,hasFDerivAt_iff_tendsto]
  simp [u,norm_smul]

theorem theorem_6_2_2 : (DifferentiableAt ℝ F a ↔ ∃ A, Approx F a A) ∧
    ∀ A, Approx F a A → A = D F a := by
  exact ⟨⟨fun h => ⟨_,error_iff.mpr (by rw [p392_l03 h]; exact h.hasFDerivAt)⟩,
    fun ⟨_,h⟩ => (error_iff.mp h).differentiableAt⟩,
    fun _ h => (valueOfDerivative (error_iff.mp h)).symm⟩

theorem p392_l73 (h : DifferentiableAt ℝ F a) : Approx F a (D F a) := by
  apply error_iff.mpr; rw [p392_l03 h]; exact h.hasFDerivAt

theorem example_6_2_3 (A : Mat m n) (x : E n) : D (act A) x = A :=
  valueOfDerivative (act A).hasFDerivAt

theorem p393_l41 (x : E n) : D id x = 1 :=
  valueOfDerivative (by rw [act_one]; exact hasFDerivAt_id _)

def p394_l40 (F : E n → E n) (x : E n) := (D F x).det
abbrev J {n : ℕ} := @p394_l40 n

theorem p394_l76 (F : E n → E n) (x : E n) : IsUnit (D F x) ↔ J F x ≠ 0 :=
  unit_det _

abbrev theorem_6_2_3 := @DifferentiableAt.continuousAt

theorem theorem_6_2_4 (h : ∀ᶠ x in 𝓝 a, ∀ i j,
    HasPartial (fun z => F z i) (D F x i j) x j)
    (c : ∀ i j, ContinuousAt (fun x => D F x i j) a) : DifferentiableAt ℝ F a :=
  (differentiableAt_piLp 2).mpr fun i =>
    (Chapter05.theorem_5_3_10 (h.mono fun _ hx => hx i) (c i)).differentiableAt

def p395_l32 (F : E n → E m) (S : Set (E n)) :=
  ∃ U : Set (E n), IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ 1 F U

abbrev p395_l33 := @Chapter05.Partials.vectorPartials

theorem theorem_6_2_8 (f : DifferentiableAt ℝ F (G u)) (g : DifferentiableAt ℝ G u) :
    DifferentiableAt ℝ (F ∘ G) u ∧ D (F ∘ G) u = D F (G u)*D G u ∧
    fderiv ℝ (F ∘ G) u = (fderiv ℝ F (G u)).comp (fderiv ℝ G u) := by
  refine ⟨f.comp u g,act_inj ?_,fderiv_comp u f g⟩
  rw [p392_l03 (f.comp u g),theorem_6_1_7_c,p392_l03 f,p392_l03 g,fderiv_comp u f g]

abbrev exercise_6_2_1 := @theorem_6_2_1
abbrev exercise_6_2_3 := @ContinuousWithinAt.smul

theorem exercise_6_2_4 {H : E n → E m} (f : ContinuousWithinAt F S a)
    (g : ContinuousWithinAt H S a) : ContinuousWithinAt (F+H) S a ∧
    ContinuousWithinAt (F-H) S a := ⟨f.add g,f.sub g⟩

abbrev exercise_6_2_5 := @ContinuousAt.comp
abbrev exercise_6_2_6 := @ContinuousOn.norm
abbrev exercise_6_2_8 := @LinearMap.continuous_of_finiteDimensional

def p402_l11 (F : E n → E m) (S : Set (E n)) :=
  ∀ i, UniformContinuousOn (fun x => F x i) S

theorem exercise_6_2_10 (h : p402_l11 F S) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < δ → ‖F x-F y‖ < ε := by
  have u : UniformContinuousOn F S := by
    rw [uniformContinuousOn_iff_restrict]
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
    have t : UniformContinuous (e ∘ S.restrict F) :=
      uniformContinuous_pi.mpr fun i => uniformContinuousOn_iff_restrict.mp (h i)
    exact e.symm.toContinuousLinearMap.uniformContinuous.comp t
  simpa [Metric.uniformContinuousOn_iff,dist_eq_norm] using u

theorem exercise_6_2_11_corrected (c : Continuous F) (h : ∀ x y, F (x+y) = F x+F y) :
    ∃ L : E n →ₗ[ℝ] E m, ⇑L = F := by
  have t : F 0 = 0 := by simpa using (h 0 0).symm
  let f : E n →+ E m := ⟨⟨F,t⟩,h⟩
  exact ⟨(f.toRealLinearMap c).toLinearMap,rfl⟩

abbrev exercise_6_2_16 := @theorem_6_2_3

theorem exercise_6_2_21 {F G : E n → E n} (g : DifferentiableAt ℝ G a)
    (f : DifferentiableAt ℝ F (G a)) : J (F ∘ G) a = J F (G a)*J G a := by
  unfold J p394_l40
  rw [(theorem_6_2_8 f g).2.1,Matrix.det_mul]

theorem exercise_6_2_22 (hx : a ∈ S) (ha : AccPt a (𝓟 S)) :
    ContinuousWithinAt F S a ↔ ∀ v : ℕ → E n, (∀ j, v j ∈ S) →
      Tendsto v atTop (𝓝 a) → Tendsto (F ∘ v) atTop (𝓝 (F a)) := by
  rw [p389_l04]
  have e (i) := @Chapter05.exercise_5_2_15 n S a (fun z => F z i) hx ha
  simp only [Chapter05.p319_l20,hx,ha,true_and] at e
  exact ⟨fun h v b t => coordinateLimit.mpr fun i => (e i).mp (h i) v b t,
    fun h i => (e i).mpr fun v b t => coordinateLimit.mp (h v b t) i⟩

abbrev exercise_6_2_23 := @IsCompact.image_of_continuousOn

abbrev ComponentContinuityWithinDomain := @p389_l04 -- 389:4-6
abbrev VectorContinuityByRadii := @theorem_6_2_1 -- 389:7-16
abbrev VectorLimitThroughDistance := @p389_l17 -- 389:17-19
abbrev VectorContinuityByDeletedLimit := @p389_l20 -- 389:20-22
abbrev ThreeRowRadiusEstimate := @example_6_2_1 -- 389:23-50
abbrev ComponentDifferentiability := @p389_l51 -- 389:51-54
abbrev DifferentialMatrixOfPartials := @p391_l77 -- 391:77-110
abbrev ColumnOfDifferentials := @p391_l65 -- 391:65-76
abbrev DifferentialIsMatrixAction := @p392_l03 -- 392:3-72
abbrev CenteredAffineTransformation := @p390_l82 -- 390:82-86
abbrev VanishingScaledError := @p390_l03 -- 390:3-10
abbrev UniqueMatrixApproximation := @theorem_6_2_2 -- 390:3-81
abbrev ScaledErrorOfDifferential := @p392_l73 -- 392:73-78
abbrev DerivativeOfLinearTransformation := @example_6_2_3 -- 393:3-40
abbrev DifferentialOfIdentity := @p393_l41 -- 393:41-41
abbrev SignedJacobian := @p394_l40 -- 394:40-75
abbrev RegularityByJacobian := @p394_l76 -- 394:76-78
abbrev DifferentiabilityGivesContinuity := @theorem_6_2_3 -- 395:21-21
abbrev ComponentPartialsContinuousAtBase := @theorem_6_2_4 -- 395:23-31
abbrev ContinuouslyDifferentiableNearSet := @p395_l32 -- 395:32-34
abbrev OpenSetPartialCriterion := @p395_l33 -- 395:32-34
abbrev MatrixAndOperatorChainRules := @theorem_6_2_8 -- 398:37-399:43
abbrev ComponentsEquivalentToRadiusTest := @exercise_6_2_1 -- 400:101-401:4
abbrev ContinuousScalarTimesVector := @exercise_6_2_3 -- 401:42-45
abbrev SumAndDifferenceOnSameDomain := @exercise_6_2_4 -- 401:46-48
abbrev ContinuityUnderComposition := @exercise_6_2_5 -- 401:49-52
abbrev ContinuityOfLength := @exercise_6_2_6 -- 401:53-54
abbrev LinearContinuityByFiniteDimension := @exercise_6_2_8 -- 401:61-63
abbrev ComponentwiseUniformContinuity := @p402_l11 -- 402:11-13
abbrev UniformContinuityFromComponents := @exercise_6_2_10 -- 402:11-19
abbrev ContinuousAdditiveMeansLinear := @exercise_6_2_11_corrected -- 402:20-22
abbrev ProveContinuityOfDifferentiableMaps := @exercise_6_2_16 -- 403:11-12
abbrev EvaluationPointsForJacobianProduct := @exercise_6_2_21 -- 404:42-50
abbrev SequentialComponentCriterion := @exercise_6_2_22 -- 404:51-54
abbrev ContinuousCompactImage := @exercise_6_2_23 -- 404:55-57

end Trench.IntroductionToRealAnalysis.Chapter06
