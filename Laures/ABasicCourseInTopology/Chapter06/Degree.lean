import Laures.ABasicCourseInTopology.Chapter06.Lifting
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Analysis.Normed.Group.Uniform

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 ContinuousMap
open scoped unitInterval
abbrev CircleMaps := C(Circle,Circle)

private def normalizedLoops : C(CircleMaps,Paths Circle) :=
  (⟨fun z => z.1 (around z.2) / z.1 1,by fun_prop⟩ : C(CircleMaps × I,Circle)).curry

private theorem normalLift :
    ∃! q : C(CircleMaps,Paths ℝ), ∀ f, Lifts (normalizedLoops f) (q f) ∧ q f 0 = 0 :=
  exercise_6_4_110 normalizedLoops (ContinuousMap.const _ 0) fun f => by
    change f (turn 0) / f 1 = Wrap 0
    rw [p041_l30.1,div_self',wrap_zero]

def travel := normalLift.exists.choose
@[simp] theorem travel_start (f : CircleMaps) : travel f 0 = 0 := (normalLift.exists.choose_spec f).2
theorem travel_spec (f : CircleMaps) (t : I) : Wrap (travel f t) = f (turn t) / f 1 :=
  DFunLike.congr_fun (normalLift.exists.choose_spec f).1 t

theorem p127_l25 (f : CircleMaps) : ∃ n : ℤ, travel f 1 = n := by
  have h : Wrap (travel f 1) = Wrap 0 := by rw [travel_spec,p041_l30.2,div_self',wrap_zero]
  simpa only [sub_zero] using (p125_l36 _ _).mp h
abbrev IntegralTravel := p127_l25

def definition_6_4_2 (f : CircleMaps) : ℤ := (p127_l25 f).choose
abbrev Degree := definition_6_4_2
theorem travel_end (f : CircleMaps) : travel f 1 = (Degree f : ℝ) := (p127_l25 f).choose_spec

theorem p127_l24 (f : CircleMaps) (q : Paths ℝ) (h : Lifts (f.comp around) q) :
    (Degree f : ℝ) = q 1 - q 0 := by
  have e (t : I) : Wrap (q t) = f (turn t) := DFunLike.congr_fun h t
  have hq : Lifts (normalizedLoops f) (q - ContinuousMap.const _ (q 0)) := by
    apply ContinuousMap.ext
    intro t
    change Wrap (q t - q 0) = f (turn t) / f 1
    rw [wrap_sub,e,e,p041_l30.1]
  obtain ⟨n,hn⟩ := p127_l23 hq (normalLift.exists.choose_spec f).1
  have a := hn 0
  have b := hn 1
  change q 0 - q 0 = travel f 0 + n at a
  change q 1 - q 0 = travel f 1 + n at b
  rw [travel_start] at a
  rw [travel_end] at b
  linarith
abbrev DegreeFromAnyLift := p127_l24

theorem theorem_6_4_10 : Continuous Degree := by
  apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
  rw [show ((↑) : ℤ → ℝ) ∘ Degree = fun f => travel f 1 from funext fun f => (travel_end f).symm]
  exact (continuous_eval_const _).comp travel.continuous
abbrev DegreeContinuous := theorem_6_4_10

theorem theorem_6_4_4 {f g : CircleMaps} (h : f.Homotopic g) : Degree f = Degree g :=
  p113_l26 ⟨Degree,theorem_6_4_10⟩ ((joinedMaps f g).mp h)
abbrev DegreeHomotopyInvariant := @theorem_6_4_4

def example_6_4_3 (n : ℤ) : CircleMaps := ⟨fun z => z ^ n,continuous_zpow _⟩
abbrev PowerMap := example_6_4_3

theorem example_6_4_3_lift (n : ℤ) :
    Lifts ((PowerMap n).comp around) (⟨fun t => (n : ℝ)*t.val,by fun_prop⟩ : Paths ℝ) := by
  apply ContinuousMap.ext
  intro t
  change AddCircle.homeomorphCircle one_ne_zero ((↑n * t.val : ℝ) : AddCircle (1 : ℝ)) =
    (AddCircle.homeomorphCircle one_ne_zero (t.val : AddCircle (1 : ℝ))) ^ n
  rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zsmul,AddCircle.homeomorphCircle_apply]
abbrev LinearPowerLift := example_6_4_3_lift

@[simp] theorem example_6_4_3_degree (n : ℤ) : Degree (PowerMap n) = n := by
  have h := p127_l24 _ _ (example_6_4_3_lift n)
  change (Degree (PowerMap n) : ℝ) = n * ((1 : I) : ℝ) - n * ((0 : I) : ℝ) at h
  simpa using h
abbrev PowerDegree := example_6_4_3_degree

@[simp] theorem degree_const (z : Circle) : Degree (ContinuousMap.const Circle z) = 0 := by
  obtain ⟨a,rfl⟩ := wrap_surj z
  have h := p127_l24 (ContinuousMap.const Circle (Wrap a)) (ContinuousMap.const _ a) rfl
  simpa using h

@[simp] theorem degree_id : Degree (ContinuousMap.id Circle) = 1 := by
  rw [show ContinuousMap.id Circle = PowerMap 1 from ContinuousMap.ext fun z => (zpow_one z).symm]
  exact example_6_4_3_degree _

theorem corollary_6_4_5 : ¬ ContractibleSpace Circle := by
  intro h
  obtain ⟨z,hz⟩ := id_nullhomotopic Circle
  simpa using theorem_6_4_4 hz
abbrev CircleNotContractible := corollary_6_4_5

theorem p129_l35 (m n : ℤ) : PowerMap m * PowerMap n = PowerMap (m+n) :=
  ContinuousMap.ext fun z => (zpow_add z m n).symm
abbrev MultiplyPowerMaps := p129_l35

theorem hasLiftAround (f : CircleMaps) : ∃ q : Paths ℝ, Lifts (f.comp around) q := by
  obtain ⟨a,ha⟩ := wrap_surj ((f.comp around) 0)
  obtain ⟨q,⟨hq,_⟩,_⟩ := p127_l21 _ _ ha.symm
  exact ⟨q,hq⟩

theorem theorem_6_4_8 (f g : CircleMaps) : Degree (f*g) = Degree f + Degree g := by
  obtain ⟨p,hp⟩ := hasLiftAround f
  obtain ⟨q,hq⟩ := hasLiftAround g
  have e : Lifts ((f*g).comp around) (p+q) := ContinuousMap.ext fun t =>
    (wrap_add (p t) (q t)).trans (congrArg₂ (· * ·) (DFunLike.congr_fun hp t) (DFunLike.congr_fun hq t))
  apply Int.cast_injective (R := ℝ)
  rw [Int.cast_add,p127_l24 _ _ e,p127_l24 _ _ hp,p127_l24 _ _ hq]
  simp only [ContinuousMap.add_apply]
  ring
abbrev DegreeOfProduct := theorem_6_4_8

theorem degree_div (f g : CircleMaps) : Degree (f/g) = Degree f - Degree g := by
  rw [eq_sub_iff_add_eq,← theorem_6_4_8,div_mul_cancel]

theorem p130_l24 (f : CircleMaps) : Degree f = 0 ↔ f.Nullhomotopic := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := hasLiftAround f
    have e := p127_l24 _ _ hq
    rw [h,Int.cast_zero] at e
    obtain ⟨b,hb,_⟩ := descendCircle (ContinuousMap.const Unit q)
      (fun _ => (sub_eq_zero.mp e.symm).symm)
    refine (p126_l08 _).mp ⟨b (),ContinuousMap.ext fun z => ?_⟩
    obtain ⟨t,rfl⟩ := turn_identification.surjective z
    exact (congrArg Wrap (hb () t)).trans (DFunLike.congr_fun hq t)
  · rintro ⟨z,h⟩
    exact (theorem_6_4_4 h).trans (degree_const z)
abbrev DegreeZeroExactlyNull := p130_l24

theorem degree_eq_iff (f g : CircleMaps) : Degree f = Degree g ↔ f.Homotopic g := by
  refine ⟨fun h => ?_,theorem_6_4_4⟩
  have hd : Degree (f/g) = 0 := by rw [degree_div,h,sub_self]
  obtain ⟨z,hz⟩ := (p130_l24 _).mp hd
  have k := hz.trans ((p121_l29 _ 1).mpr (PathConnectedSpace.joined z 1))
  have j : Joined (f/g) (1 : CircleMaps) := (joinedMaps _ _).mp k
  simpa using (joinedMaps _ _).mpr (j.mul (Joined.refl g))

def p128_l20 : Classes Circle Circle → ℤ :=
  Quotient.lift Degree (fun _ _ h => theorem_6_4_4 h)
abbrev ClassDegree := p128_l20

theorem p128_l22 : Function.Surjective ClassDegree :=
  fun n => ⟨classOf (PowerMap n),example_6_4_3_degree n⟩
abbrev ClassDegreeOnto := p128_l22

def theorem_6_4_9 : Classes Circle Circle ≃ ℤ :=
  Equiv.ofBijective ClassDegree ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b fun f g h => ?_
    exact (p121_l23 _ _).mpr ((degree_eq_iff _ _).mp h),p128_l22⟩
abbrev DegreeClassification := theorem_6_4_9

local instance : Group (Components CircleMaps) := example_6_2_10 _

def theorem_6_4_9_group : Components CircleMaps ≃* Multiplicative ℤ where
  toEquiv := classComponents.symm.trans (theorem_6_4_9.trans Multiplicative.ofAdd)
  map_mul' a b := by
    obtain ⟨f,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨g,rfl⟩ := ZerothHomotopy.mk_surjective b
    exact congrArg Multiplicative.ofAdd (theorem_6_4_8 f g)
abbrev DegreeGroupIsomorphism := theorem_6_4_9_group

theorem exercise_6_4_108 (g f : CircleMaps) : Degree (g.comp f) = Degree g * Degree f := by
  have h (k : CircleMaps) : k.Homotopic (PowerMap (Degree k)) :=
    (degree_eq_iff _ _).mp (example_6_4_3_degree _).symm
  rw [theorem_6_4_4 (theorem_6_3_7 (h f) (h g)),
    show (PowerMap (Degree g)).comp (PowerMap (Degree f)) = PowerMap (Degree g * Degree f) from
      ContinuousMap.ext fun z => by
        change (z ^ Degree f) ^ Degree g = z ^ (Degree g * Degree f)
        rw [mul_comm,zpow_mul],example_6_4_3_degree]
abbrev DegreeOfComposition := exercise_6_4_108

theorem exercise_6_4_109 (f : CircleMaps) (h : Degree f ≠ 1) : ∃ z, f z = z := by
  by_contra! hn
  have k := p125_l39 (f / ContinuousMap.id Circle) 1 fun z =>
    fun he => hn z (div_eq_one.mp (show f z / z = 1 from he))
  have e := (p130_l24 _).mpr ((p126_l08 _).mp k)
  rw [degree_div,degree_id,sub_eq_zero] at e
  exact h e
abbrev CircleFixedPoint := exercise_6_4_109

end Laures.ABasicCourseInTopology.Chapter06
