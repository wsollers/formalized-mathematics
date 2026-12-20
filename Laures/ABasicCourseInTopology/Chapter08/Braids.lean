import Laures.ABasicCourseInTopology.Chapter08.Transport
import Laures.ABasicCourseInTopology.Chapter07.Torus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Group.Equiv.Opposite

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter07 Chapter05 Set Topology
open scoped unitInterval
variable (labels : Finset ℂ)
abbrev Labels := Equiv.Perm ↥labels

def relabel (σ : Labels labels) (f : Configurations labels) : Configurations labels :=
  ⟨⟨fun i => f.val (σ.symm i),continuous_of_discreteTopology⟩,
    f.property.comp σ.symm.injective⟩

local instance numbering : MulAction (Labels labels) (Configurations labels) where
  smul := relabel labels
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem p176_l35 : IsCancelSMul (Labels labels) (Configurations labels) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro σ f fixesConfiguration
  ext i
  have fixesIndex : σ.symm (σ i) = σ i :=
    f.property (congrArg (fun g : Configurations labels => g.val (σ i)) fixesConfiguration)
  exact fixesIndex.symm.trans (σ.symm_apply_apply i)
abbrev FreeRelabeling := p176_l35

local instance relabelContinuous : ContinuousConstSMul (Labels labels) (Configurations labels) where
  continuous_const_smul σ := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_prod_of_discrete_right.mpr fun i =>
      (continuous_apply (σ.symm i)).comp continuous_subtype_val

abbrev p176_l36 := OrbitSpace (Labels labels) (Configurations labels)
abbrev Unordered := p176_l36
abbrev forgetOrder : Configurations labels → Unordered labels := project (Labels labels)

theorem equalOrbitsIffEqualRanges (f g : Configurations labels) :
    forgetOrder labels f = forgetOrder labels g ↔ range f.val = range g.val := by
  constructor
  · intro sameOrbit
    obtain ⟨σ,rfl⟩ := Quotient.exact sameOrbit
    exact σ.symm.surjective.range_comp g.val
  intro sameRange
  let firstEnumeration := Equiv.ofInjective f.val f.property
  let secondEnumeration := Equiv.ofInjective g.val g.property
  let σ := (firstEnumeration.trans (Equiv.setCongr sameRange)).trans secondEnumeration.symm
  exact Quotient.sound ⟨σ.symm,Subtype.ext (ContinuousMap.ext fun k =>
    congrArg Subtype.val (secondEnumeration.apply_symm_apply (Equiv.setCongr sameRange (firstEnumeration k))))⟩

theorem forgetOrderCovering : IsQuotientCoveringMap (forgetOrder labels) (Labels labels) := by
  refine { toIsQuotientMap := p096_l26 _, toContinuousConstSMul := inferInstance,
    apply_eq_iff_mem_orbit := Quotient.eq'', disjoint := ?_ }
  intro x
  let nonidentity := {σ : Labels labels // σ ≠ 1}
  have separateTranslate (σ : nonidentity) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, σ.val • y ∉ U := by
    obtain ⟨A,B,openTranslated,openOriginal,translateMem,originalMem,disjointOpens⟩ := t2_separation (show σ.val • x ≠ x from
      fun fixed => σ.property (isCancelSMul_iff_eq_one_of_smul_eq.mp (p176_l35 labels) _ _ fixed))
    exact ⟨B ∩ (σ.val • ·) ⁻¹' A,
      (openOriginal.inter (openTranslated.preimage (continuous_const_smul _))).mem_nhds ⟨originalMem,translateMem⟩,
      fun _ inOriginal inTranslate => disjoint_left.mp disjointOpens inOriginal.2 inTranslate.1⟩
  choose U neighborhoods excludesTranslate using separateTranslate
  refine ⟨⋂ i, U i,Filter.iInter_mem.mpr neighborhoods,?_⟩
  rintro σ ⟨_,⟨y,pointInside,rfl⟩,translateInside⟩
  by_contra notIdentity
  exact excludesTranslate ⟨σ,notIdentity⟩ y (mem_iInter.mp pointInside _) (mem_iInter.mp translateInside _)

theorem configurationPathConnected : PathConnectedSpace (Configurations labels) := by
  let inclusion : Configurations labels := ⟨⟨Subtype.val,continuous_subtype_val⟩,Subtype.val_injective⟩
  refine ⟨⟨inclusion⟩,fun f g => ?_⟩
  let interpolate (t : ℂ) (i : labels) := f.val i + t * (g.val i - f.val i)
  let collisionTimes := {t | ¬ Function.Injective (interpolate t)}
  have countableCollisions : collisionTimes.Countable := by
    let collisionParameter (pair : ↥labels × ↥labels) := (f.val pair.2 - f.val pair.1) /
      ((g.val pair.1 - f.val pair.1) - (g.val pair.2 - f.val pair.2))
    refine (countable_range collisionParameter).mono ?_
    intro t collision
    change ¬ Function.Injective (interpolate t) at collision
    unfold Function.Injective at collision
    push_neg at collision
    obtain ⟨i,j,samePosition,distinctLabels⟩ := collision
    have collisionEquation : (f.val j - f.val i) = t * ((g.val i - f.val i) - (g.val j - f.val j)) := by
      unfold interpolate at samePosition; linear_combination -samePosition
    exact ⟨(i,j),(div_eq_iff (fun zeroDifference => distinctLabels (f.property
      (sub_eq_zero.mp (by rw [collisionEquation,zeroDifference,mul_zero])).symm))).mpr collisionEquation⟩
  have connectedComplement := countableCollisions.isPathConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Complex.finrank_real_complex]))
  have zeroSafe : 0 ∈ collisionTimesᶜ := fun collision => collision (by simpa [interpolate] using f.property)
  have oneSafe : 1 ∈ collisionTimesᶜ := fun collision => collision (by simpa [interpolate,add_sub_cancel] using g.property)
  obtain ⟨p,avoidsCollisions⟩ := connectedComplement.joinedIn 0 zeroSafe 1 oneSafe
  let deformation (t : I) : Configurations labels :=
    ⟨⟨interpolate (p t),continuous_of_discreteTopology⟩,not_not.mp (avoidsCollisions t)⟩
  have continuousDeformation : Continuous deformation := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_prod_of_discrete_right.mpr fun i => by
      change Continuous (fun t => interpolate (p t) i); unfold interpolate; fun_prop
  exact ⟨⟨⟨deformation,continuousDeformation⟩,Subtype.ext (ContinuousMap.ext fun i => by simp [deformation,interpolate]),
    Subtype.ext (ContinuousMap.ext fun i => by simp [deformation,interpolate,add_sub_cancel])⟩⟩

abbrev marked : Configurations labels := ⟨⟨Subtype.val,continuous_subtype_val⟩,Subtype.val_injective⟩
abbrev p177_l04 := FundamentalGroup (Unordered labels) (forgetOrder labels (marked labels))
abbrev FullBraids := p177_l04

def strandMap : FullBraids labels →* Labels labels :=
  (MulEquiv.inv' (Labels labels)).symm.toMonoidHom.comp
    ((forgetOrderCovering labels).fundamentalGroupToMulOpposite
      (x := forgetOrder labels (marked labels)) ⟨marked labels,rfl⟩)

theorem exercise_8_3_140_surjective : Function.Surjective (strandMap labels) :=
  letI := configurationPathConnected labels
  (MulEquiv.inv' (Labels labels)).symm.surjective.comp
    ((forgetOrderCovering labels).fundamentalGroupToMulOpposite_surjective
      (x := forgetOrder labels (marked labels)) ⟨marked labels,rfl⟩)
abbrev EveryStrandPermutation := exercise_8_3_140_surjective

def exercise_8_3_140_kernel : PureBraids labels ≃* (strandMap labels).ker := by
  let quotientCover := forgetOrderCovering labels
  let forgetOnLoops := FundamentalGroup.map (⟨forgetOrder labels,quotientCover.continuous⟩ : C(Configurations labels,Unordered labels)) (marked labels)
  let markedPoint : Fiber (forgetOrder labels) (forgetOrder labels (marked labels)) := ⟨marked labels,rfl⟩
  have kernelIsImage : (strandMap labels).ker = forgetOnLoops.range := by
    rw [show forgetOnLoops.range = imageAt quotientCover.isCoveringMap markedPoint by
      congr 1
      ext g
      rw [FundamentalGroup.mapOfEq_apply]; obtain ⟨a⟩ := g; rfl]
    rw [imageAt,← quotientCover.ker_monodromyPerm markedPoint,← quotientCover.ker_fundamentalGroupToMulOpposite markedPoint]
    ext g
    simp [strandMap,markedPoint,quotientCover,MonoidHom.mem_ker]
  rw [kernelIsImage]
  exact MulEquiv.ofInjective (theorem_8_3_5_injective quotientCover.isCoveringMap _)
abbrev PureBraidsAreKernel := exercise_8_3_140_kernel
end Laures.ABasicCourseInTopology.Chapter08
