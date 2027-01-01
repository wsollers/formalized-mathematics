import Laures.ABasicCourseInTopology.Chapter06.Degree

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 ContinuousMap Set

theorem p129_l33 : IsTopologicalGroup CircleMaps := inferInstance
abbrev CircleMapGroup := p129_l33

theorem p131_l08 (f : CircleMaps) : f ∈ pathComponent (1 : CircleMaps) ↔ Degree f = 0 := by
  change Joined (ContinuousMap.const Circle (1 : Circle)) f ↔ _
  rw [← joinedMaps,← degree_eq_iff,degree_const,eq_comm]
abbrev IdentityComponent := p131_l08

def p131_l06 (f g : CircleMaps) : ↥(pathComponent f) ≃ₜ ↥(pathComponent g) where
  toFun h := ⟨g/f*h.val,by
    have k := (Joined.refl (g/f)).mul (show Joined f h.val from h.property)
    rwa [div_mul_cancel] at k⟩
  invFun h := ⟨f/g*h.val,by
    have k := (Joined.refl (f/g)).mul (show Joined g h.val from h.property)
    rwa [div_mul_cancel] at k⟩
  left_inv h := Subtype.ext (by
    change f/g*(g/f*h.val) = h.val
    rw [← mul_assoc,div_mul_div_cancel,div_self',one_mul])
  right_inv h := Subtype.ext (by
    change g/f*(f/g*h.val) = h.val
    rw [← mul_assoc,div_mul_div_cancel,div_self',one_mul])
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
abbrev TranslateComponents := p131_l06

theorem p131_l11 (f : CircleMaps) : IsOpen (pathComponent f) := by
  have e : pathComponent f = Degree ⁻¹' {Degree f} := by
    ext g
    change Joined f g ↔ Degree g = Degree f
    rw [← joinedMaps,← degree_eq_iff,eq_comm]
  rw [e]
  exact (isOpen_discrete _).preimage theorem_6_4_10
abbrev OpenMappingComponents := p131_l11

theorem p131_l15 (f : CircleMaps) (h : ∀ z, f z ≠ -1) :
    f ∈ pathComponent (1 : CircleMaps) :=
  (p131_l08 _).mpr ((p130_l24 _).mpr ((p126_l08 _).mp (p125_l39 f (-1) h)))
abbrev AvoidingMinusOne := p131_l15

def p131_l17 : CircleMaps →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (Degree f)
  map_one' := congrArg Multiplicative.ofAdd (degree_const 1)
  map_mul' f g := congrArg Multiplicative.ofAdd (theorem_6_4_8 f g)
abbrev DegreeHomomorphism := p131_l17

theorem p131_l19_onto : Continuous p131_l17 ∧ Function.Surjective p131_l17 :=
  ⟨(continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp theorem_6_4_10,
    fun n => ⟨PowerMap n.toAdd,congrArg Multiplicative.ofAdd (example_6_4_3_degree _)⟩⟩
abbrev DegreeContinuousSurjection := p131_l19_onto

def p131_l19 : Subgroup CircleMaps where
  carrier := {f | Degree f = 0 ∧ f 1 = 1}
  one_mem' := ⟨degree_const 1,rfl⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨by rw [theorem_6_4_8,ha,hb,add_zero],by rw [mul_apply,ha',hb',one_mul]⟩
  inv_mem' := by
    rintro a ⟨h,h'⟩
    have e := degree_div (1 : CircleMaps) a
    rw [one_div,show Degree (1 : CircleMaps) = 0 from degree_const 1,h,sub_zero] at e
    exact ⟨e,by rw [inv_apply,h',inv_one]⟩
abbrev BasedKernel := p131_l19

def p131_l30 : Submodule ℝ C(Circle,ℝ) where
  carrier := {u | u 1 = 0}
  zero_mem' := rfl
  add_mem' := fun {u v} hu hv => by
    change u 1 + v 1 = 0
    rw [show u 1 = 0 from hu,show v 1 = 0 from hv,add_zero]
  smul_mem' := fun a u hu => by
    change a • u 1 = 0
    rw [show u 1 = 0 from hu,smul_zero]
abbrev BasedAngles := p131_l30

private theorem kernel_descent :
    ∃! b : C(↥BasedKernel,C(Circle,ℝ)), ∀ f t, b f (turn t) = travel f.val t := by
  apply descendCircle (travel.comp ⟨Subtype.val,continuous_subtype_val⟩)
  intro f
  change travel f.val 0 = travel f.val 1
  rw [travel_start,travel_end,f.property.1,Int.cast_zero]

private def unwind := kernel_descent.exists.choose
private theorem unwind_spec (f : BasedKernel) (z : Circle) : Wrap (unwind f z) = f.val z := by
  obtain ⟨t,rfl⟩ := turn_identification.surjective z
  rw [show unwind f (turn t) = travel f.val t from kernel_descent.exists.choose_spec f t,
    travel_spec,f.property.2,div_one]

private theorem unwind_start (f : BasedKernel) : unwind f 1 = 0 := by
  rw [← p041_l30.1]
  exact (kernel_descent.exists.choose_spec f 0).trans (travel_start _)

-- The inverse is continuous by path lifting because of Errata Laures-018.
def p131_l29 : ↥BasedAngles ≃ₜ ↥BasedKernel where
  toFun u := ⟨Wrap.comp u.val,(p130_l24 _).mpr ((p126_l08 _).mp ⟨u.val,rfl⟩),
    (congrArg Wrap (show u.val 1 = 0 from u.property)).trans wrap_zero⟩
  invFun f := ⟨unwind f,unwind_start f⟩
  left_inv u := by
    apply Subtype.ext
    apply ContinuousMap.ext
    apply congrFun
    exact figure_6_6.eq_of_comp_eq (ContinuousMap.continuous _) u.val.continuous
      (funext fun z => unwind_spec _ z) 1 ((unwind_start _).trans (Eq.symm u.property))
  right_inv f := Subtype.ext (ContinuousMap.ext (unwind_spec f))
  continuous_toFun := ((continuous_postcomp Wrap).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := unwind.continuous.subtype_mk _
abbrev ExponentialOnBasedMaps := p131_l29

theorem theorem_6_4_11 : ContractibleSpace ↥BasedKernel := p131_l29.symm.contractibleSpace
abbrev BasedKernelContractible := theorem_6_4_11

theorem p131_l36_counterexample :
    ∃ f : BasedKernel, f.val (-1) ∈ Wrap '' Ioo (-(1/2) : ℝ) (1/2) ∧
      ∀ u : BasedAngles, p131_l29 u = f → u.val (-1) ∉ Ioo (-(1/2) : ℝ) (1/2) := by
  let u : BasedAngles := ⟨⟨fun z => (1 - (z : ℂ).re)/2,by fun_prop⟩,by
    change (1 - ((1 : Circle) : ℂ).re)/2 = 0
    simp⟩
  have hu : u.val (-1) = 1 := by
    change (1 - ((-1 : Circle) : ℂ).re)/2 = 1
    norm_num
  refine ⟨p131_l29 u,⟨0,by constructor <;> norm_num,?_⟩,fun v hv => ?_⟩
  · change Wrap 0 = Wrap (u.val (-1))
    rw [hu,wrap_zero]; exact p041_l30.2.symm
  · rw [p131_l29.injective hv,hu]; norm_num
abbrev SingleCompactTestInsufficient := p131_l36_counterexample

abbrev Coordinates := Multiplicative ℤ × Circle × ↥BasedKernel
private def sectionMap (n : ℤ) (z : Circle) := PowerMap n * ContinuousMap.const Circle z
private theorem section_degree (n : ℤ) (z : Circle) : Degree (sectionMap n z) = n := by
  rw [sectionMap,theorem_6_4_8,example_6_4_3_degree,degree_const,add_zero]
private theorem section_start (n : ℤ) (z : Circle) : sectionMap n z 1 = z := by
  change (1 : Circle) ^ n * z = z
  rw [one_zpow,one_mul]

private def splitMap (f : CircleMaps) : Coordinates :=
  (Multiplicative.ofAdd (Degree f),f 1,
    ⟨f / sectionMap (Degree f) (f 1),by rw [degree_div,section_degree,sub_self],
      by rw [div_apply,section_start,div_self']⟩)
private def joinMap (v : Coordinates) := sectionMap v.1.toAdd v.2.1 * v.2.2.val

def p131_l21 : CircleMaps ≃ₜ Coordinates where
  toFun := splitMap
  invFun := joinMap
  left_inv f := by
    change sectionMap (Degree f) (f 1) * (f / sectionMap (Degree f) (f 1)) = f
    exact mul_div_cancel _ _
  right_inv := by
    rintro ⟨n,z,h⟩
    have hd : Degree (sectionMap n.toAdd z * h.val) = n.toAdd := by
      rw [theorem_6_4_8,section_degree,h.property.1,add_zero]
    have he : (sectionMap n.toAdd z * h.val) 1 = z := by
      rw [mul_apply,section_start,h.property.2,mul_one]
    simp only [splitMap,joinMap,hd,he,ofAdd_toAdd,mul_div_cancel_left]
  continuous_toFun := by
    have h : Continuous (fun f : CircleMaps => sectionMap (Degree f) (f 1)) :=
      ((continuous_of_discreteTopology (f := PowerMap)).comp theorem_6_4_10).mul
        (continuous_const'.comp (continuous_eval_const 1))
    refine ((continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp theorem_6_4_10).prodMk
      ((continuous_eval_const 1).prodMk ?_)
    apply Continuous.subtype_mk
    exact continuous_id.div' h
  continuous_invFun := by
    have h : Continuous (fun n : Multiplicative ℤ => PowerMap n.toAdd) :=
      continuous_of_discreteTopology
    exact ((h.comp continuous_fst).mul (continuous_const'.comp continuous_snd.fst)).mul
      (continuous_subtype_val.comp continuous_snd.snd)
abbrev SplitCircleMaps := p131_l21

theorem p131_l25 (f g : CircleMaps) : p131_l21 (f*g) = p131_l21 f * p131_l21 g := by
  apply p131_l21.symm.injective
  have h (a b : Coordinates) : joinMap (a*b) = joinMap a * joinMap b := by
    apply ContinuousMap.ext
    intro z
    change (z ^ (a.1.toAdd + b.1.toAdd) * (a.2.1*b.2.1)) * (a.2.2.val z*b.2.2.val z) =
      (z ^ a.1.toAdd * a.2.1 * a.2.2.val z) * (z ^ b.1.toAdd * b.2.1 * b.2.2.val z)
    rw [zpow_add]; ac_rfl
  rw [p131_l21.symm_apply_apply]
  exact ((congrArg₂ (· * ·) (p131_l21.symm_apply_apply f)
    (p131_l21.symm_apply_apply g)).symm.trans (h _ _).symm)
abbrev SplittingPreservesProducts := p131_l25

def corollary_6_4_12 : CircleMaps ≃ₕ (ℤ × Circle) := by
  let e : Multiplicative ℤ ≃ₜ ℤ := {
    toEquiv := Multiplicative.toAdd
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  letI := theorem_6_4_11
  let k := Classical.choice (ContractibleSpace.hequiv_unit ↥BasedKernel)
  exact p131_l21.toHomotopyEquiv.trans (e.toHomotopyEquiv.prodCongr
    (((HomotopyEquiv.refl Circle).prodCongr k).trans (Homeomorph.prodUnique Circle Unit).toHomotopyEquiv))
abbrev CircleMapHomotopyType := corollary_6_4_12

end Laures.ABasicCourseInTopology.Chapter06
