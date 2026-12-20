import Laures.ABasicCourseInTopology.Chapter04.Covers
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Logic.Denumerable

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Filter OnePoint Chapter02 LightProfinite
variable {X : Type*} [TopologicalSpace X]

abbrev p070_l16 (X : Type*) := OnePoint X
abbrev AdjoinInfinity := p070_l16

theorem p070_l19 (s : Set (OnePoint X)) :
    (∞ ∈ s → (IsOpen s ↔ IsClosed (OnePoint.some ⁻¹' s : Set X)ᶜ ∧
      IsCompact (OnePoint.some ⁻¹' s : Set X)ᶜ)) ∧
    (∞ ∉ s → (IsOpen s ↔ IsOpen (OnePoint.some ⁻¹' s : Set X))) :=
  ⟨OnePoint.isOpen_iff_of_mem, OnePoint.isOpen_iff_of_notMem⟩
abbrev AdjoinedPointTopology := @p070_l19

theorem p070_l21 (X : Type*) [TopologicalSpace X] :
    IsOpenEmbedding (OnePoint.some : X → OnePoint X) ∧ CompactSpace (OnePoint X) :=
  ⟨OnePoint.isOpenEmbedding_coe, inferInstance⟩
abbrev OnePointCompactExtension := p070_l21

def p070_l23 (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    OnePoint X ≃ₜ X ⊕ Unit where
  toFun z := z.elim (Sum.inr ()) Sum.inl
  invFun := Sum.elim OnePoint.some (fun _ => ∞)
  left_inv := by rintro (_ | x) <;> rfl
  right_inv := by rintro (x | ⟨⟩) <;> rfl
  continuous_toFun := by
    have hb : coclosedCompact X = ⊥ :=
      Filter.hasBasis_coclosedCompact.eq_bot_iff.mpr ⟨univ, ⟨isClosed_univ, isCompact_univ⟩,
        compl_univ⟩
    rw [OnePoint.continuous_iff, hb]
    exact ⟨tendsto_bot, continuous_inl⟩
  continuous_invFun := continuous_sum_dom.mpr ⟨OnePoint.continuous_coe, continuous_const⟩
abbrev CompactCaseSplits := p070_l23

def p070_l26 (n : ℕ) : OnePoint (Rn n) ≃ₜ UnitSphere n :=
  (onePointEquivSphereOfFinrankEq (V := Rn n) (ι := Fin (n + 1)) (by simp [Rn])).trans
    (Homeomorph.setCongr (by ext; simp [UnitSphere, p032_l11, Metric.mem_sphere]))
abbrev CompactifiedEuclideanSpace := p070_l26

def reciprocalSet : Set ℝ := insert 0 (range (fun n : ℕ => 1 / (n + 1 : ℝ)))

def exercise_4_1_71_nat : OnePoint ℕ ≃ₜ reciprocalSet := by
  have he : range natUnionInftyEmbedding = reciprocalSet := by
    ext x
    constructor
    · rintro ⟨(_ | n), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨∞, rfl⟩
      · exact ⟨n, rfl⟩
  exact isClosedEmbedding_natUnionInftyEmbedding.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr he)
abbrev CompactifiedNaturals := exercise_4_1_71_nat

def exercise_4_1_71_int : OnePoint ℤ ≃ₜ reciprocalSet :=
  (Homeomorph.ofDiscrete (Denumerable.eqv ℤ)).onePointCongr.trans exercise_4_1_71_nat
abbrev CompactifiedIntegers := exercise_4_1_71_int

end Laures.ABasicCourseInTopology.Chapter04
