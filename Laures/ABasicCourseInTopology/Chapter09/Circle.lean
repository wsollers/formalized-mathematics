import Laures.ABasicCourseInTopology.Chapter09.Charts
import Laures.ABasicCourseInTopology.Chapter08.Powers
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter06 Chapter08 Set Topology
open scoped unitInterval ComplexConjugate

abbrev CircleTangent := {pair : Circle × ℂ // (pair.2 * conj (pair.1 : ℂ)).re = 0}

lemma tangentCoefficient (point : CircleTangent) :
    ((point.val.2 * conj (point.val.1 : ℂ)).im : ℂ) * Complex.I * point.val.1 =
      point.val.2 := by
  let ratio := point.val.2 * conj (point.val.1 : ℂ)
  have imaginary : (ratio.im : ℂ) * Complex.I = ratio := by
    have realZero : ratio.re = 0 := point.property
    simpa [realZero] using Complex.re_add_im ratio
  rw [imaginary]
  dsimp [ratio]
  rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero _),mul_one]

def example_9_1_2 : CircleTangent ≃ₜ Circle × ℝ where
  toFun point := (point.val.1,(point.val.2 * conj (point.val.1 : ℂ)).im)
  invFun pair := ⟨(pair.1,(pair.2 : ℂ) * Complex.I * pair.1),by
    dsimp only
    rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,mul_assoc _ (pair.1 : ℂ),
      mul_inv_cancel₀ (Circle.coe_ne_zero _),mul_one]
    simp⟩
  left_inv point := Subtype.ext (Prod.ext rfl (tangentCoefficient point))
  right_inv pair := by
    apply Prod.ext
    · rfl
    dsimp only
    rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,mul_assoc _ (pair.1 : ℂ),
      mul_inv_cancel₀ (Circle.coe_ne_zero _),mul_one]
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev CircleTangentChart := example_9_1_2

theorem figure_9_1 (point : CircleTangent) :
    (CircleTangentChart point).1 = point.val.1 ∧
    ((CircleTangentChart point).2 : ℂ) = point.val.2 / (Complex.I * point.val.1) := by
  refine ⟨rfl,(eq_div_iff (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _))).mpr ?_⟩
  rw [← mul_assoc]
  exact tangentCoefficient point
abbrev TangentScalarInRotatedFrame := figure_9_1

def DiscreteLine := ℝ
instance : TopologicalSpace DiscreteLine := ⊥
instance : DiscreteTopology DiscreteLine := ⟨rfl⟩
def forgetDiscrete : DiscreteLine → ℝ := fun point => point

theorem example_9_1_3_discrete :
    Continuous forgetDiscrete ∧ (∀ base, Nonempty (Fiber forgetDiscrete base ≃ₜ Unit)) ∧
    ∀ (F : Type) [TopologicalSpace F], ¬ TrivialProjection F forgetDiscrete := by
  refine ⟨continuous_of_discreteTopology,fun base => ⟨{
    toFun := fun _ => ()
    invFun := fun _ => ⟨base,rfl⟩
    left_inv := fun point => Subtype.ext point.property.symm
    right_inv := fun _ => Subsingleton.elim _ _
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩,?_⟩
  intro F _ trivialization
  letI : Nonempty F := ⟨(trivialization.choose (0 : ℝ)).2⟩
  obtain ⟨sectionMap,projects⟩ := p192_l15 trivialization
  have sameValue : sectionMap 0 = sectionMap 1 :=
    PreconnectedSpace.constant inferInstance sectionMap.continuous
  exact zero_ne_one ((projects 0).symm.trans ((congrArg forgetDiscrete sameValue).trans (projects 1)))
abbrev DiscreteLineNotProduct := example_9_1_3_discrete

theorem example_9_1_3_section :
    ¬ ∃ sectionMap : CircleMaps, ∀ base, PowerMap 2 (sectionMap base) = base := by
  rintro ⟨sectionMap,projects⟩
  have identity : (PowerMap 2).comp sectionMap = PowerMap 1 :=
    ContinuousMap.ext fun base => (projects base).trans (zpow_one base).symm
  have parity := exercise_6_4_108 (PowerMap 2) sectionMap
  rw [identity,example_6_4_3_degree,example_6_4_3_degree] at parity
  omega
abbrev NoContinuousSquareRoot := example_9_1_3_section

theorem example_9_1_3_square {F : Type*} [TopologicalSpace F] :
    ¬ TrivialProjection F (PowerMap 2) := by
  intro trivialization
  letI : Nonempty F := ⟨(trivialization.choose 1).2⟩
  exact example_9_1_3_section (p192_l15 trivialization)
abbrev NontrivialSquareCover := @example_9_1_3_square

theorem example_9_1_3_connected : IsPreconnected (univ : Set Circle) ∧
    IsEmpty (Circle ≃ₜ Circle × Bool) := by
  refine ⟨isPreconnected_univ,⟨fun chart => ?_⟩⟩
  have equalLabels := PreconnectedSpace.constant inferInstance chart.continuous.snd
    (x := chart.symm (1,false)) (y := chart.symm (1,true))
  simp at equalLabels
abbrev CircleNotTwoCopies := example_9_1_3_connected

theorem example_9_1_5_square : LocallyTrivial Bool (PowerMap 2) := by
  intro base
  have evenly := example_8_1_3_power 2 base
  letI := evenly.1
  have count : Nat.card (Fiber (PowerMap 2) base) = 2 := p163_l32 2 base
  letI : Finite (Fiber (PowerMap 2) base) := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite (Fiber (PowerMap 2) base)
  let labels := Fintype.equivOfCardEq (α := Fiber (PowerMap 2) base) (β := Bool)
    (by simpa [Nat.card_eq_fintype_card] using count)
  letI : Nonempty (Fiber (PowerMap 2) base) := ⟨labels.symm false⟩
  let homeo : Fiber (PowerMap 2) base ≃ₜ Bool :=
    ⟨labels,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  exact ⟨evenly.toTrivialization.transFiberHomeomorph homeo,evenly.mem_toTrivialization_baseSet⟩
abbrev LocalSquareRootCharts := example_9_1_5_square

inductive Seam : (I × Circle) → (I × Circle) → Prop where
  | twist (value : Circle) : Seam (0,value) (1,-value)

def twistedProjection : Quot Seam → Circle :=
  Quot.lift (fun pair => turn pair.1) (by intro _ _ related; cases related; exact turn_ends)

theorem exercise_9_1_151 : TrivialProjection Circle twistedProjection := by
  let rotate : I × Circle → Circle × Circle :=
    fun pair => (turn pair.1,Circle.exp (Real.pi * pair.1.val) * pair.2)
  have continuousRotation : Continuous rotate :=
    (turn_identification.continuous.comp continuous_fst).prodMk (by fun_prop)
  have onto : Function.Surjective rotate := by
    rintro ⟨base,value⟩
    obtain ⟨time,rfl⟩ := turn_identification.surjective base
    exact ⟨(time,(Circle.exp (Real.pi * time.val))⁻¹ * value),Prod.ext rfl (mul_inv_cancel_left _ _)⟩
  have halfTurn : Circle.exp Real.pi = -1 := Subtype.ext (by
    rw [Circle.coe_exp,Complex.exp_pi_mul_I,Circle.coe_neg,Circle.coe_one])
  have respects : ∀ left right, Seam left right → rotate left = rotate right := by
    intro left right related
    cases related with
    | twist value =>
      refine Prod.ext turn_ends ?_
      apply Subtype.ext
      simp [rotate,halfTurn]
  have sameFiber : ∀ left right, Quot.mk Seam left = Quot.mk Seam right ↔ rotate left = rotate right := by
    rintro ⟨start,value⟩ ⟨finish,other⟩
    refine ⟨fun equality => congrArg (Quot.lift rotate respects) equality,fun equality => ?_⟩
    have sameTime (time : I) (a b : Circle) (same : rotate (time,a) = rotate (time,b)) : a = b :=
      mul_left_cancel (Prod.mk.inj same).2
    rcases (example_2_4_7_kernel start finish).mp (Prod.mk.inj equality).1 with rfl|⟨first,last⟩
    · rw [sameTime _ _ _ equality]
    simp only [mem_insert_iff,mem_singleton_iff] at first last
    rcases first with rfl|rfl <;> rcases last with rfl|rfl
    · rw [sameTime _ _ _ equality]
    · rw [← sameTime 1 (-value) other ((respects _ _ (.twist value)).symm.trans equality)]
      exact Quot.sound (.twist value)
    · rw [← sameTime 1 (-other) value ((respects _ _ (.twist other)).symm.trans equality.symm)]
      exact (Quot.sound (Seam.twist other)).symm
    · rw [sameTime _ _ _ equality]
  obtain ⟨chart,chartFormula⟩ := equalFiberHomeomorph isQuotientMap_quot_mk
    (continuousRotation.isClosedMap.isQuotientMap continuousRotation onto) sameFiber
  refine ⟨chart,?_⟩
  rintro ⟨pair⟩
  exact congrArg Prod.fst (chartFormula pair)
abbrev UntwistHalfTurnTorus := exercise_9_1_151

end Laures.ABasicCourseInTopology.Chapter09
