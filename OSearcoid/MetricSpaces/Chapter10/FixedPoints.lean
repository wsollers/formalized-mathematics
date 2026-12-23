import OSearcoid.MetricSpaces.Chapter09.Contractions
import OSearcoid.MetricSpaces.Chapter09.Examples
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter01 Chapter09 Function Set Filter Real
open scoped Topology NNReal

def definition_10_10_1 {T : Type*} [Nonempty T] (f : T → T) (x : T) := f x = x
abbrev FixedPoint := @definition_10_10_1

theorem example_10_10_2 (f : Segment → Segment) (regular : Continuous f) : ∃ x, f x = x := by
  let left : Segment := ⟨0,le_rfl,zero_le_one⟩
  let right : Segment := ⟨1,zero_le_one,le_rfl⟩
  obtain ⟨x,same⟩ := intermediate_value_univ₂ (a := right) (b := left)
    (continuous_subtype_val.comp regular) continuous_subtype_val
    (f right).property.2 (f left).property.1
  exact ⟨x,Subtype.ext same⟩
abbrev EveryContinuousSelfMapOfTheUnitSegmentMeetsTheDiagonal := example_10_10_2

theorem p196_l44 : ∃ f : Segment → Segment, Continuous f ∧ ∀ x, f x = x :=
  ⟨id,continuous_id,fun _ => rfl⟩
abbrev ContinuousSelfMapsMayFixTheWholeSegment := p196_l44

theorem p304_l74 (f : Segment → Segment)
    (above : 0 < (f ⟨0,le_rfl,zero_le_one⟩).val) (below : (f ⟨1,zero_le_one,le_rfl⟩).val < 1) :
    0 < (f ⟨0,le_rfl,zero_le_one⟩).val - 0 ∧ (f ⟨1,zero_le_one,le_rfl⟩).val - 1 < 0 :=
  ⟨sub_pos.mpr above,sub_neg.mpr below⟩
abbrev DisplacementHasOppositeEndpointSigns := p304_l74

theorem exercise_10_10 (f : Segment → Segment) (regular : Continuous f)
    (above : 0 < (f ⟨0,le_rfl,zero_le_one⟩).val) (below : (f ⟨1,zero_le_one,le_rfl⟩).val < 1) :
    ∃ x : Segment, x.val ∈ Ioo (0 : ℝ) 1 ∧ f x = x := by
  obtain ⟨x,same⟩ := example_10_10_2 f regular
  refine ⟨x,⟨lt_of_le_of_ne x.property.1 ?_,lt_of_le_of_ne x.property.2 ?_⟩,same⟩
  · intro equal
    rw [show (⟨0,le_rfl,zero_le_one⟩ : Segment) = x from Subtype.ext equal,same] at above
    exact above.ne equal
  intro equal
  rw [show (⟨1,zero_le_one,le_rfl⟩ : Segment) = x from Subtype.ext equal.symm,same] at below
  exact below.ne equal
abbrev StrictInwardMotionAtBothEndsForcesAnInteriorFixedPoint := exercise_10_10

variable {X : Type*} [MetricSpace X] {f : X → X}

theorem theorem_10_10_3 [Nonempty X] [CompleteSpace X] (strong : StrongContraction f) :
    ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧ ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 z) := by
  obtain ⟨k,bounds,estimate⟩ := strong
  have contracts : ContractingWith ⟨k,bounds.1⟩ f :=
    ⟨bounds.2,LipschitzWith.of_dist_le_mul estimate⟩
  exact ⟨_,contracts.fixedPoint_isFixedPt,fun _ fixed => contracts.fixedPoint_unique fixed,
    contracts.tendsto_iterate_fixedPoint⟩
abbrev BanachUniqueFixedPointAndConvergenceFromEveryStart := @theorem_10_10_3

theorem exercise_10_9 [CompleteSpace X] (strong : StrongContraction (f ∘ f)) :
    (∃ x, f x = x) ↔ Nonempty X := by
  refine ⟨fun ⟨x,_⟩ => ⟨x⟩,fun inhabited => ?_⟩
  obtain ⟨z,fixed,unique,_⟩ := theorem_10_10_3 strong
  exact ⟨z,unique (f z) (congrArg f fixed)⟩
abbrev ContractiveSquareForcesAFixedPointExactlyWhenInhabited := @exercise_10_9

theorem p205_l41 : CompleteSpace Empty ∧ StrongContraction ((id : Empty → Empty) ∘ id) ∧
    ¬ ∃ x : Empty, id x = x :=
  ⟨inferInstance,⟨0,⟨le_rfl,zero_lt_one⟩,fun x => nomatch x⟩,fun ⟨x,_⟩ => nomatch x⟩
abbrev EmptyIdentityHasContractingSquareButNoFixedPoint := p205_l41

theorem example_10_10_4 {g : ℝ → ℝ} (regular : Differentiable ℝ g) {k : ℝ}
    (bounds : k ∈ Ico (0 : ℝ) 1) (small : ∀ x, |deriv g x| ≤ k) :
    StrongContraction g ∧ ∃! z, g z = z := by
  have lipschitz : LipschitzWith ⟨k,bounds.1⟩ g :=
    lipschitzWith_of_nnnorm_deriv_le regular (fun x => by
      change ‖deriv g x‖ ≤ k
      exact (Real.norm_eq_abs _).trans_le (small x))
  have strong : StrongContraction g := ⟨k,bounds,lipschitz.dist_le_mul⟩
  obtain ⟨z,fixed,unique,_⟩ := theorem_10_10_3 strong
  exact ⟨strong,z,fixed,unique⟩
abbrev StrictUniformDerivativeBoundGivesUniqueFixedPoint := @example_10_10_4

theorem p198_l26 : ¬ ∃ k ∈ Ico (0 : ℝ) 1,
    ∀ x ∈ Icc (0:ℝ) (π/2), ∀ y ∈ Icc (0:ℝ) (π/2), dist (cos x) (cos y) ≤ k * dist x y := by
  rintro ⟨k,bounds,estimate⟩
  have controls : LipschitzOnWith ⟨k,bounds.1⟩ cos (Icc 0 (π/2)) :=
    LipschitzOnWith.of_dist_le_mul estimate
  have small : Ioo 0 (π/2) ⊆ {x : ℝ | |sin x| ≤ k} := by
    intro x inside
    have bound : ‖deriv cos x‖ ≤ k :=
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds inside.1 inside.2) controls
    simpa [Real.deriv_cos,Real.norm_eq_abs] using bound
  have endpoint : π/2 ∈ closure (Ioo 0 (π/2)) := by
    rw [closure_Ioo (by positivity : (0:ℝ) < π/2).ne]
    exact ⟨by positivity,le_rfl⟩
  have impossible : |sin (π/2)| ≤ k :=
    closure_minimal small (isClosed_le continuous_sin.abs continuous_const) endpoint
  exact bounds.2.not_ge (by simpa using impossible)
abbrev CosineOnTheFirstQuadrantHasNoFactorBelowOne := p198_l26

theorem p198_l28 : sin 1 ∈ Ioo (0 : ℝ) 1 ∧
    ∀ x : ℝ, deriv (cos ∘ cos) x = sin (cos x) * sin x ∧ |deriv (cos ∘ cos) x| ≤ sin 1 := by
  have positive := sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [two_le_pi])
  refine ⟨⟨positive, by simpa [abs_of_pos positive] using abs_sin_lt_abs one_ne_zero⟩,fun x => ?_⟩
  have derivative : deriv (cos ∘ cos) x = sin (cos x) * sin x := by
    simpa using ((Real.hasDerivAt_cos (cos x)).comp x (Real.hasDerivAt_cos x)).deriv
  refine ⟨derivative,?_⟩
  rw [derivative,abs_mul,abs_sin_eq_sin_abs_of_abs_le_pi
    ((abs_cos_le_one x).trans (by linarith [two_le_pi]))]
  exact (mul_le_mul (sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (cos x),pi_pos])
    one_le_pi_div_two (abs_cos_le_one x)) (abs_sin_le_one x) (abs_nonneg _) positive.le).trans_eq
    (mul_one _)
abbrev SecondCosineIterateHasDerivativeBoundedBySineOfOne := p198_l28

theorem example_10_10_6 : StrongContraction (cos ∘ cos) ∧
    ∃ z ∈ Ioo 0 (π/2), cos z = z ∧ (∀ y, cos y = y → y = z) ∧
      ∀ x, Tendsto (fun n => cos^[n] x) atTop (𝓝 z) := by
  obtain ⟨bounds,derivative⟩ := p198_l28
  have strong := (example_10_10_4 (differentiable_cos.comp differentiable_cos)
    ⟨bounds.1.le,bounds.2⟩ (fun x => (derivative x).2)).1
  obtain ⟨z,fixed,unique,limit⟩ := theorem_10_10_3 strong
  have same : cos z = z := unique (cos z) (congrArg cos fixed)
  have high : z ≤ π/2 := same ▸ (cos_le_one z).trans one_le_pi_div_two
  have low : -(π/2) ≤ z := by linarith [neg_one_le_cos z,one_le_pi_div_two]
  have nonnegative := cos_nonneg_of_mem_Icc ⟨low,high⟩
  refine ⟨strong,z,⟨?_,?_⟩,same,fun y equal => unique y (by simp [equal]),fun x => ?_⟩
  · by_contra! wrong
    have zero : z = 0 := by linarith
    simp [zero] at same
  · refine lt_of_le_of_ne high fun endpt => ?_
    rw [endpt,cos_pi_div_two] at same
    linarith [pi_pos]
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨N,even⟩ := Metric.tendsto_atTop.mp (limit x) ε positive
  obtain ⟨M,odd⟩ := Metric.tendsto_atTop.mp (limit (cos x)) ε positive
  have powers (m : ℕ) : (cos ∘ cos)^[m] = cos^[2*m] := by
    rw [Function.iterate_mul]; rfl
  refine ⟨2*(N+M),fun n late => ?_⟩
  rcases Nat.even_or_odd n with ⟨m,form⟩ | ⟨m,form⟩
  · rw [show n = 2*m by omega,← powers]; exact even m (by omega)
  rw [show n = 2*m+1 by omega,iterate_succ,← powers]; exact odd m (by omega)
abbrev CosineIteratesConvergeToTheUniqueInteriorFixedPoint := example_10_10_6

def coupledStep (p : ℝ × ℝ) :=
  ((3*sin p.1 - 2*cos p.2 + 12)/6, (cos p.1 + 3*sin p.2 - 6)/6)

theorem exercise_10_11 :
    ∃ p : ℝ × ℝ, (3*sin p.1 - 2*cos p.2 = 6*p.1-12 ∧ cos p.1 + 3*sin p.2 = 6*p.2+6) ∧
      Tendsto (fun n => coupledStep^[n] (0,0)) atTop (𝓝 p) := by
  have strong : StrongContraction coupledStep := by
    refine ⟨5/6,by norm_num,fun p q => ?_⟩
    have first : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have second : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    have bound {g : ℝ → ℝ} (regular : LipschitzWith 1 g) {a b : ℝ} (near : dist a b ≤ dist p q) :
        -dist p q ≤ g a - g b ∧ g a - g b ≤ dist p q := by
      rw [← abs_le,← Real.dist_eq]
      exact (show dist (g a) (g b) ≤ dist a b by simpa using regular.dist_le_mul a b).trans near
    have sinA := bound lipschitzWith_sin first
    have sinB := bound lipschitzWith_sin second
    have cosA := bound lipschitzWith_cos first
    have cosB := bound lipschitzWith_cos second
    rw [Prod.dist_eq,max_le_iff]
    simp only [coupledStep,Real.dist_eq,abs_le]
    constructor <;> constructor <;> linarith
  obtain ⟨p,fixed,_,limit⟩ := theorem_10_10_3 strong
  have left := congrArg Prod.fst fixed
  have right := congrArg Prod.snd fixed
  simp only [coupledStep] at left right
  exact ⟨p,⟨by linarith,by linarith⟩,limit (0,0)⟩
abbrev IteratingTheCoupledSineCosineSystemConstructsASolution := exercise_10_11

theorem exercise_10_13 : IsComplete (Ici (1 : ℝ)) ∧
    MapsTo (fun x : ℝ => x^2+x⁻¹) (Ici 1) (Ici 1) ∧
    ∀ x ∈ Ici (1 : ℝ), x^2+x⁻¹ ≠ x := by
  have increases (x : ℝ) (lower : 1 ≤ x) : x < x^2+x⁻¹ := by
    nlinarith [inv_pos.mpr (zero_lt_one.trans_le lower),sq_nonneg (x-1)]
  exact ⟨isClosed_Ici.isComplete, fun x hx => le_trans hx (increases x hx).le,
    fun x hx => (increases x hx).ne'⟩
abbrev SquarePlusReciprocalHasNoFixedPointOnTheCompleteUpperRay := exercise_10_13

theorem p205_l52 (x : Chapter09.UpperRay) : addReciprocal x ≠ x := by
  intro equal
  have value : x.val+x.val⁻¹ = x.val := congrArg Subtype.val equal
  linarith [inv_pos.mpr (zero_lt_one.trans_le (mem_Ici.mp x.property))]
abbrev EarlierUnsquaredReciprocalPerturbationAlsoHasNoFixedPoint := p205_l52

end OSearcoid.MetricSpaces.Chapter10
