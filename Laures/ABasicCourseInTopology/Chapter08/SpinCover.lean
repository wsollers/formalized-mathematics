import Laures.ABasicCourseInTopology.Chapter08.Spin
import Laures.ABasicCourseInTopology.Chapter08.Counting
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Chapter07 Matrix Topology

instance unitaryCompact : CompactSpace SpecialUnitary := by
  letI : CompactSpace ↥(UnitSphere 3) := by
    rw [show UnitSphere 3 = Metric.sphere (0 : Rn 4) 1 by
      ext; simp [UnitSphere,p032_l11]]
    infer_instance
  exact unitarySphere.symm.compactSpace

instance unitaryTopologicalGroup : IsTopologicalGroup SpecialUnitary where
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _

theorem spin_quotient : IsQuotientMap spin :=
  spin_continuous.isClosedMap.isQuotientMap spin_continuous spin_surjective

theorem spin_kernel : (spin.ker : Set SpecialUnitary) = {1,minusOne} := by
  ext A
  change spin A = 1 ↔ _
  rw [← map_one spin,spin_fibers,mul_one]
  rfl

theorem minusOne_ne : (1 : SpecialUnitary) ≠ minusOne := fun same => by
  have entry := congrArg (fun A : SpecialUnitary => (A.val 0 0).re) same
  norm_num [minusOne] at entry

theorem spin_kernel_card : Nat.card spin.ker = 2 := by
  change Nat.card ↥(spin.ker : Set SpecialUnitary) = 2
  rw [spin_kernel,Nat.card_coe_set_eq,Set.ncard_pair minusOne_ne]

theorem spin_quotientCover : IsQuotientCoveringMap spin spin.ker := by
  apply spin_quotient.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
  rw [spin_kernel]
  exact (Set.toFinite _).isDiscrete

theorem example_8_5_15_spin :
    Covering spin ∧ Function.Surjective spin ∧ Nat.card spin.ker = 2 :=
  ⟨spin_quotientCover.isCoveringMap,spin_surjective,spin_kernel_card⟩
abbrev SpinDoubleCover := example_8_5_15_spin

instance unitarySimplyConnected : SimplyConnectedSpace SpecialUnitary := by
  letI := theorem_7_2_8 3 (by decide)
  exact unitarySphere.toHomotopyEquiv.simplyConnectedSpace

theorem p187_l30 : Nonempty (SpecialUnitary ≃ₜ ↥(UnitSphere 3)) ∧ Universal spin :=
  ⟨⟨unitarySphere⟩,spin_quotientCover.isCoveringMap,inferInstance⟩
abbrev SpinIsUniversal := p187_l30

def rotationLoops (R : Rotation) : FundamentalGroup Rotation R ≃* Parity :=
  ((spin_quotientCover.fundamentalGroupEquiv
      (⟨_,(spin_surjective R).choose_spec⟩ : spin ⁻¹' {R})).trans
    (MulEquiv.inv' spin.ker).symm).trans
    (mulEquivOfPrimeCardEq (p := 2) spin_kernel_card
      (by rw [Nat.card_eq_fintype_card]; decide))

/-- Rotations and lines are the same quotient of the three-sphere. -/
def rotationProjective : Rotation ≃ₜ RealProjective 3 := by
  let lines : SpecialUnitary → RealProjective 3 := sphereLine 3 ∘ unitarySphere
  have quotient : IsQuotientMap lines := (example_2_4_12 3).2.comp unitarySphere.isQuotientMap
  have antipodal (B : SpecialUnitary) :
      unitarySphere (minusOne * B) = (antipode 3).f (unitarySphere B) := by
    apply Subtype.ext
    ext i
    change quaternionOf ((-1) * B.val) i = -quaternionOf B.val i
    fin_cases i <;> simp [quaternionOf]
  have same (A B) : spin A = spin B ↔ lines A = lines B := by
    change _ ↔ sphereLine 3 (unitarySphere A) = sphereLine 3 (unitarySphere B)
    rw [spin_fibers,lineRel,← antipodal,unitarySphere.injective.eq_iff,
      unitarySphere.injective.eq_iff]
  let cover : C(SpecialUnitary,Rotation) := ⟨spin,spin_continuous⟩
  let line : C(SpecialUnitary,RealProjective 3) := ⟨lines,quotient.continuous⟩
  have fromCover : IsQuotientMap cover := spin_quotient
  have fromLine : IsQuotientMap line := quotient
  exact fromCover.homeomorph.symm.trans
    ((Homeomorph.Quotient.congrRight (r := Setoid.ker cover) (r' := Setoid.ker line) same).trans
      fromLine.homeomorph)

theorem p187_l32 (R : Rotation) :
    Nonempty (FundamentalGroup Rotation R ≃* Parity) ∧ Nonempty (Rotation ≃ₜ RealProjective 3) :=
  ⟨⟨rotationLoops R⟩,⟨rotationProjective⟩⟩
abbrev RotationsAreProjectiveSpace := p187_l32

end Laures.ABasicCourseInTopology.Chapter08
