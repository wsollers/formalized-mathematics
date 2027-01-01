import Laures.ABasicCourseInTopology.Chapter08.IcosahedralGroup
import Laures.ABasicCourseInTopology.Chapter08.SpinCover
import Laures.ABasicCourseInTopology.Chapter08.Galois

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Chapter07 CategoryTheory Matrix Topology

/-- The preimage of the icosahedral rotations under the spin covering. -/
def binary : Subgroup SpecialUnitary := (symmetries icosahedron).comap spin

theorem binary_card : Nat.card binary = 120 := by
  have contained : spin.ker ≤ binary := spin.ker_le_comap _
  have product := Subgroup.relIndex_mul_relIndex ⊥ spin.ker binary bot_le contained
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,spin_kernel_card,Subgroup.relIndex_ker,
    binary,Subgroup.map_comap_eq_self_of_surjective spin_surjective,icosahedral_card] at product
  exact product.symm

instance binaryFinite : Finite binary :=
  Nat.finite_of_card_ne_zero (by rw [binary_card]; decide)

/-- Left translation by unit quaternions, read on the three-sphere. -/
instance binaryAction : MulAction binary ↥(UnitSphere 3) where
  smul g x := unitarySphere (g.val * unitarySphere.symm x)
  one_smul x := by change unitarySphere (1 * _) = x; simp
  mul_smul g h x := by
    change unitarySphere (g.val * h.val * _) = unitarySphere (g.val * unitarySphere.symm (unitarySphere _))
    rw [Homeomorph.symm_apply_apply,mul_assoc]

theorem binary_smul (g : binary) (x : ↥(UnitSphere 3)) :
    g • x = unitarySphere (g.val * unitarySphere.symm x) := rfl

instance binaryContinuous : ContinuousConstSMul binary ↥(UnitSphere 3) where
  continuous_const_smul _ :=
    unitarySphere.continuous.comp (continuous_const.mul unitarySphere.symm.continuous)

theorem binary_free (g : binary) (x : ↥(UnitSphere 3)) (fixed : g • x = x) : g = 1 := by
  rw [binary_smul] at fixed
  have same := congrArg unitarySphere.symm fixed
  rw [Homeomorph.symm_apply_apply] at same
  exact Subtype.ext (mul_eq_right.mp same)

instance binaryCancel : IsCancelSMul binary ↥(UnitSphere 3) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr binary_free

abbrev PoincareSphere := MulAction.orbitRel.Quotient binary ↥(UnitSphere 3)
def poincareProjection : ↥(UnitSphere 3) → PoincareSphere := Quotient.mk _

theorem poincareCover : IsQuotientCoveringMap poincareProjection binary := by
  letI : CompactSpace ↥(UnitSphere 3) := unitarySphere.compactSpace
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem poincareUniversal : Universal poincareProjection :=
  ⟨poincareCover.isCoveringMap,theorem_7_2_8 3 (by decide)⟩

def poincareLoops (b : PoincareSphere) : FundamentalGroup PoincareSphere b ≃* binary :=
  letI := theorem_7_2_8 3 (by decide)
  (poincareCover.fundamentalGroupEquiv
    (⟨_,(poincareCover.surjective b).choose_spec⟩ : poincareProjection ⁻¹' {b})).trans
    (MulEquiv.inv' binary).symm

theorem p187_l35 :
    (∀ (g : binary) (x : ↥(UnitSphere 3)),g • x = x → g = 1) ∧
    Universal poincareProjection ∧
    ∀ b : PoincareSphere,Nonempty (FundamentalGroup PoincareSphere b ≃* binary) :=
  ⟨binary_free,poincareUniversal,fun b => ⟨poincareLoops b⟩⟩
abbrev PoincareSphereLoops := p187_l35

def poincareCovering : Cover.{0,0} PoincareSphere :=
  { total := ↥(UnitSphere 3), p := poincareProjection, covering := poincareUniversal.1 }

theorem p187_l37 : (homAction poincareCovering).IsEquivalence := by
  letI := sphereLocalPaths 3
  letI := p177_l31 poincareUniversal.1 poincareCover.surjective
  letI := poincareUniversal.2
  letI := poincareCover.surjective.pathConnectedSpace poincareUniversal.1.continuous
  exact corollary_8_5_14 poincareCovering
    (universalImpliesSemilocal poincareUniversal poincareCover.surjective) poincareUniversal.2
abbrev ClassifyPoincareCovers := p187_l37

/-- Coverings of the Poincaré sphere are the sets on which the binary group acts. -/
def poincareClassification : Cover.{0,0} PoincareSphere ≌ Actions binary := by
  letI := sphereLocalPaths 3
  letI := p177_l31 poincareUniversal.1 poincareCover.surjective
  letI := poincareUniversal.2
  letI := poincareCover.surjective.pathConnectedSpace poincareUniversal.1.continuous
  letI := p187_l37
  let point : Fiber poincareProjection (poincareProjection (Classical.arbitrary _)) := ⟨_,rfl⟩
  let periods := (p187_l09 poincareUniversal point).symm.trans (poincareLoops _)
  exact (homAction poincareCovering).asEquivalence.trans periods.toSingleObjEquiv.congrLeft

end Laures.ABasicCourseInTopology.Chapter08
