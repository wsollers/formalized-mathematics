import Laures.ABasicCourseInTopology.Chapter06.Contractions
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 ContinuousMap Set Topology
open scoped unitInterval
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def p125_l32 : C(ℝ,Circle) :=
  ⟨fun t => AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)),
    (AddCircle.homeomorphCircle one_ne_zero).continuous.comp (AddCircle.continuous_mk' _)⟩
abbrev Wrap := p125_l32

theorem figure_6_6 : IsCoveringMap Wrap :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).homeomorph_comp (AddCircle.homeomorphCircle one_ne_zero)
abbrev ExponentialCover := figure_6_6

theorem wrap_exp (x : ℝ) : Wrap x = Circle.exp (2 * Real.pi * x) := by
  simp [Wrap,p125_l32,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]

theorem wrap_surj : Function.Surjective Wrap := by
  intro z
  obtain ⟨t,rfl⟩ := turn_identification.surjective z
  exact ⟨t.val,rfl⟩

@[simp] theorem wrap_zero : Wrap 0 = 1 := p041_l30.1
theorem wrap_add (x y : ℝ) : Wrap (x+y) = Wrap x * Wrap y := by
  rw [wrap_exp,mul_add,Circle.exp_add,wrap_exp,wrap_exp]
theorem wrap_sub (x y : ℝ) : Wrap (x-y) = Wrap x / Wrap y := by
  rw [wrap_exp,mul_sub,sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,div_eq_mul_inv,wrap_exp,wrap_exp]

theorem p125_l36 (x y : ℝ) : Wrap x = Wrap y ↔ ∃ n : ℤ, x - y = n := by
  rw [wrap_exp,wrap_exp,Circle.exp_eq_exp]
  refine exists_congr fun n => ⟨fun h => ?_,fun h => ?_⟩
  · apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    rw [mul_sub,h]; ring
  · rw [show x = n + y by linarith]; ring
abbrev IntegerFibers := p125_l36

theorem p125_l37 (a x : ℝ) :
    Wrap x ≠ Wrap a ↔ ∃! n : ℤ, x ∈ Ioo (a+n) (a+n+1) := by
  rw [ne_eq,p125_l36]
  constructor
  · intro h
    have h₀ := Int.floor_le (x-a)
    have h₁ := Int.lt_floor_add_one (x-a)
    have h₂ : x-a ≠ (⌊x-a⌋ : ℝ) := fun he => h ⟨_,he⟩
    refine ⟨⌊x-a⌋,⟨by linarith [lt_of_le_of_ne h₀ h₂.symm],by linarith⟩,?_⟩
    rintro m ⟨l,u⟩
    exact (Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩).symm
  · rintro ⟨n,⟨l,u⟩,_⟩ ⟨k,hk⟩
    have e : ⌊x-a⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [hk,Int.floor_intCast] at e
    subst k
    linarith
abbrev DisjointSheets := p125_l37

def p125_l38 (a : ℝ) : ↥(Ioo a (a+1)) ≃ₜ {z : Circle // z ≠ Wrap a} := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  let c := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have h (z : {z : Circle // z ≠ Wrap a}) : c.symm z.val ∈ e.target :=
    fun he => z.property ((c.apply_symm_apply _).symm.trans (congrArg c he))
  exact {
    toFun := fun x => ⟨Wrap x.val,fun he => e.map_source x.property (c.injective he)⟩
    invFun := fun z => ⟨e.symm (c.symm z.val),e.map_target (h z)⟩
    left_inv := fun x => Subtype.ext (by
      change e.symm (c.symm (c (e x.val))) = x.val
      rw [c.symm_apply_apply,e.left_inv x.property])
    right_inv := fun z => Subtype.ext (by
      change c (e (e.symm (c.symm z.val))) = z.val
      rw [e.right_inv (h z),c.apply_symm_apply])
    continuous_toFun := (Wrap.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.continuousOn_invFun.comp_continuous
      (c.symm.continuous.comp continuous_subtype_val) h).subtype_mk _ }
abbrev PuncturedCircleChart := p125_l38

variable {X : Type*} [TopologicalSpace X]

abbrev p125_l34 (f : C(X,Circle)) (g : C(X,ℝ)) := Wrap.comp g = f
abbrev Lifts := @p125_l34

theorem p125_l39 (f : C(X,Circle)) (z : Circle) (hz : ∀ x, f x ≠ z) :
    ∃ g : C(X,ℝ), Lifts f g := by
  obtain ⟨a,rfl⟩ := wrap_surj z
  let k : C(X,{z : Circle // z ≠ Wrap a}) := ⟨fun x => ⟨f x,hz x⟩,f.continuous.subtype_mk _⟩
  let e := p125_l38 a
  exact ⟨⟨fun x => (e.symm (k x)).val,continuous_subtype_val.comp
    (e.symm.continuous.comp k.continuous)⟩,
    ContinuousMap.ext fun x => congrArg Subtype.val (e.apply_symm_apply (k x))⟩
abbrev OmittedValueLift := @p125_l39

theorem theorem_6_4_1 (H : C(I × X,Circle)) (f : C(X,ℝ)) (h : ∀ x, H (0,x) = Wrap (f x)) :
    ∃! F : C(I × X,ℝ), Lifts H F ∧ ∀ x, F (0,x) = f x := by
  let F := figure_6_6.liftHomotopy H f h
  refine ⟨F,⟨ContinuousMap.ext (congrFun (figure_6_6.liftHomotopy_lifts H f h)),
    figure_6_6.liftHomotopy_zero H f h⟩,?_⟩
  exact fun G hG => (figure_6_6.eq_liftHomotopy_iff' h G).mpr
    ⟨funext fun z => DFunLike.congr_fun hG.1 z,hG.2⟩
abbrev HomotopyLifting := @theorem_6_4_1

theorem p126_l08 (f : C(X,Circle)) : (∃ g : C(X,ℝ), Lifts f g) ↔ f.Nullhomotopic := by
  constructor
  · rintro ⟨g,h⟩
    rw [← show Wrap.comp g = f from h]
    exact ((id_nullhomotopic ℝ).comp_right Wrap).comp_left _
  · rintro ⟨z,⟨H⟩⟩
    obtain ⟨a,rfl⟩ := wrap_surj z
    obtain ⟨F,⟨hF,_⟩,_⟩ := theorem_6_4_1 H.symm.toContinuousMap
      (ContinuousMap.const X a) H.symm.apply_zero
    exact ⟨F.curry 1,ContinuousMap.ext fun x =>
      (DFunLike.congr_fun hF (1,x)).trans (H.symm.apply_one x)⟩
abbrev LiftExactlyNull := @p126_l08

theorem exercise_6_4_110 (p : C(X,Paths Circle)) (a : C(X,ℝ))
    (h : ∀ x, p x 0 = Wrap (a x)) :
    ∃! q : C(X,Paths ℝ), ∀ x, Lifts (p x) (q x) ∧ q x 0 = a x := by
  let H : C(I × X,Circle) := ⟨fun z => p z.2 z.1,p.uncurry.continuous.comp continuous_swap⟩
  obtain ⟨F,⟨hF,k⟩,u⟩ := theorem_6_4_1 H a h
  let q := (⟨fun z => F (z.2,z.1),F.continuous.comp continuous_swap⟩ : C(X × I,ℝ)).curry
  refine ⟨q,fun x => ⟨ContinuousMap.ext fun t => DFunLike.congr_fun hF (t,x),k x⟩,?_⟩
  intro r hr
  let G : C(I × X,ℝ) := ⟨fun z => r z.2 z.1,r.uncurry.continuous.comp continuous_swap⟩
  have e := u G ⟨ContinuousMap.ext fun z => DFunLike.congr_fun (hr z.2).1 z.1,fun x => (hr x).2⟩
  exact ContinuousMap.ext fun x => ContinuousMap.ext fun t => DFunLike.congr_fun e (t,x)
abbrev InitialLiftPullback := @exercise_6_4_110

theorem exercise_6_4_110_square : Continuous (fun q : Paths ℝ => Wrap.comp q) ∧
    Continuous (fun q : Paths ℝ => q 0) ∧ Continuous (fun p : Paths Circle => p 0) ∧
    ∀ q : Paths ℝ, (Wrap.comp q) 0 = Wrap (q 0) :=
  ⟨ContinuousMap.continuous_postcomp _,continuous_eval_const _,continuous_eval_const _,fun _ => rfl⟩
abbrev InitialEvaluationSquare := exercise_6_4_110_square

theorem p127_l21 (p : Paths Circle) (a : ℝ) (h : p 0 = Wrap a) :
    ∃! q : Paths ℝ, Lifts p q ∧ q 0 = a := by
  obtain ⟨q,hq,hq'⟩ := figure_6_6.exists_path_lifts p a h
  refine ⟨q,⟨ContinuousMap.ext (congrFun hq),hq'⟩,fun r hr => ?_⟩
  exact ContinuousMap.ext (congrFun (figure_6_6.eq_of_comp_eq r.continuous q.continuous
    ((funext fun t => DFunLike.congr_fun hr.1 t).trans hq.symm) 0 (hr.2.trans hq'.symm)))
abbrev PrescribedStartLift := p127_l21

theorem p127_l23 {p : Paths Circle} {q r : Paths ℝ} (hq : Lifts p q) (hr : Lifts p r) :
    ∃ n : ℤ, ∀ t, q t = r t + n := by
  have h (t : I) : Wrap (q t - r t) = 1 := by
    rw [wrap_sub,show Wrap (q t) = p t from DFunLike.congr_fun hq t,
      show Wrap (r t) = p t from DFunLike.congr_fun hr t,div_self']
  obtain ⟨n,hn⟩ := (p125_l36 _ _).mp ((h 0).trans wrap_zero.symm)
  refine ⟨n,fun t => ?_⟩
  have e := figure_6_6.const_of_comp (q.continuous.sub r.continuous)
    (fun s t => (h s).trans (h t).symm) t 0
  change q t - r t = q 0 - r 0 at e
  linarith
abbrev LiftTranslation := @p127_l23

theorem p127_l23_all {p : Paths Circle} {q : Paths ℝ} (hq : Lifts p q) (n : ℤ) :
    Lifts p (q + ContinuousMap.const _ (n : ℝ)) :=
  ContinuousMap.ext fun t => ((p125_l36 (q t+n) (q t)).mpr ⟨n,by ring⟩).trans
    (DFunLike.congr_fun hq t)
abbrev IntegerTranslatesLift := @p127_l23_all

end Laures.ABasicCourseInTopology.Chapter06
