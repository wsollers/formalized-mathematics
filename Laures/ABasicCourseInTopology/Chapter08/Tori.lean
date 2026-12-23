import Laures.ABasicCourseInTopology.Chapter08.Counting
import Laures.ABasicCourseInTopology.Chapter08.Galois

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter06 CategoryTheory Set Topology
open scoped Topology

abbrev TorusOfDimension (n : ℕ) := Fin n → Circle
abbrev PeriodLattice (n : ℕ) := Multiplicative (Fin n → ℤ)
def wrapCoordinates (n : ℕ) : (Fin n → ℝ) → TorusOfDimension n := fun x i => Wrap (x i)

variable (n : ℕ)
local instance periodTranslations : MulAction (PeriodLattice n) (Fin n → ℝ) where
  smul shift point i := (shift.toAdd i : ℝ) + point i
  one_smul point := by funext i; change ((0 : ℤ) : ℝ) + _ = _; simp
  mul_smul first second point := by
    funext i
    change ((first.toAdd i + second.toAdd i : ℤ) : ℝ) + point i =
      first.toAdd i + ((second.toAdd i : ℝ) + point i)
    rw [Int.cast_add,add_assoc]

theorem latticeProjection : IsQuotientCoveringMap (wrapCoordinates n) (PeriodLattice n) where
  toIsQuotientMap := by
    have openQuotient : IsOpenQuotientMap Wrap :=
      ⟨wrap_surj,Wrap.continuous,figure_6_6.isOpenMap⟩
    exact (IsOpenQuotientMap.piMap (fun _ : Fin n => openQuotient)).isQuotientMap
  continuous_const_smul shift :=
    continuous_pi fun i => continuous_const.add (continuous_apply i)
  apply_eq_iff_mem_orbit {x y} := by
    constructor
    · intro sameImage
      choose shifts difference using fun i => (p125_l36 (x i) (y i)).mp (congrFun sameImage i)
      exact ⟨Multiplicative.ofAdd shifts,funext fun i => (sub_eq_iff_eq_add.mp (difference i)).symm⟩
    rintro ⟨shift,rfl⟩
    exact funext fun i => (p125_l36 _ _).mpr ⟨shift.toAdd i,add_sub_cancel_right _ _⟩
  disjoint x := by
    let box := ⋂ i, (fun y : Fin n → ℝ => y i) ⁻¹' Ioo (x i - 1/2) (x i + 1/2)
    have openBox : IsOpen box := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
    refine ⟨box,openBox.mem_nhds (mem_iInter.mpr fun i => ⟨by linarith,by linarith⟩),?_⟩
    rintro shift ⟨_,⟨y,inside,rfl⟩,translated⟩
    apply Multiplicative.toAdd.injective
    funext i
    have before : y i ∈ Ioo (x i - 1/2) (x i + 1/2) := mem_iInter.mp inside i
    have after : (shift.toAdd i : ℝ) + y i ∈ Ioo (x i - 1/2) (x i + 1/2) :=
      mem_iInter.mp translated i
    have lower : (-1 : ℝ) < shift.toAdd i := by linarith [before.2,after.1]
    have upper : (shift.toAdd i : ℝ) < 1 := by linarith [before.1,after.2]
    norm_cast at lower upper
    change shift.toAdd i = 0
    omega

theorem example_8_5_16_cover : Universal (wrapCoordinates n) :=
  ⟨(latticeProjection n).isCoveringMap,inferInstance⟩
abbrev UniversalTorus := example_8_5_16_cover

def example_8_5_16_loops (b : TorusOfDimension n) :
    FundamentalGroup (TorusOfDimension n) b ≃* PeriodLattice n := by
  have liftExists := (latticeProjection n).surjective b
  let baseLift : Fiber (wrapCoordinates n) b := ⟨liftExists.choose, liftExists.choose_spec⟩
  exact ((latticeProjection n).fundamentalGroupEquiv baseLift).trans (MulEquiv.inv' _).symm
abbrev TorusLoopLattice := example_8_5_16_loops

def example_8_5_16 (n : ℕ) : Cover.{0,0} (TorusOfDimension n) ≌ Actions (PeriodLattice n) := by
  let universal := example_8_5_16_cover n
  let P : Cover.{0,0} (TorusOfDimension n) :=
    { total := Fin n → ℝ, p := wrapCoordinates n, covering := universal.1 }
  letI := p177_l31 universal.1 (latticeProjection n).surjective
  letI := (latticeProjection n).surjective.pathConnectedSpace universal.1.continuous
  let semilocal := universalImpliesSemilocal universal (latticeProjection n).surjective
  letI := corollary_8_5_14 P semilocal universal.2
  let point : Fiber P.p (P.p 0) := ⟨0,rfl⟩
  let periods := (p187_l09 universal point).symm.trans (example_8_5_16_loops n (P.p 0))
  exact (homAction P).asEquivalence.trans periods.toSingleObjEquiv.congrLeft
abbrev ClassifyTorusCovers := example_8_5_16

end Laures.ABasicCourseInTopology.Chapter08
