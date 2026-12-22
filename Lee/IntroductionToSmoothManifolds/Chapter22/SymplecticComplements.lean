import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter22

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V} (S : Submodule ℝ V)

abbrev p583_l04 (h : ω.Nondegenerate) : V ≃ₗ[ℝ] Dual ℝ V := ω.toDual h
abbrev ContractionEquivalence := @p583_l04

theorem p583_l42 (ha : ω.IsAlt) (v : V) : v ∈ ω.orthogonal S ↔ ∀ w ∈ S, ω v w = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun h w hw => ha.isRefl w v (h w hw), fun h w hw => ha.isRefl v w (h w hw)⟩
abbrev SymplecticComplement := @p583_l42

theorem lemma_22_3 (h : ω.Nondegenerate) : finrank ℝ S + finrank ℝ (ω.orthogonal S) = finrank ℝ V := by
  have ht := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := ω) S
  rwa [h.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at ht
abbrev ComplementDimension := @lemma_22_3

theorem exercise_22_4 (ha : ω.IsAlt) (h : ω.Nondegenerate) : ω.orthogonal (ω.orthogonal S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal h ha.isRefl S
abbrev DoubleComplement := @exercise_22_4

abbrev p584_l21 (ω : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) := Disjoint W (ω.orthogonal W)
abbrev SymplecticSubspace := @p584_l21

abbrev p584_l22 (ω : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) := W ≤ ω.orthogonal W
abbrev Isotropic := @p584_l22

abbrev p584_l23 (ω : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) := ω.orthogonal W ≤ W
abbrev Coisotropic := @p584_l23

abbrev p584_l24 (ω : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) := W = ω.orthogonal W
abbrev Lagrangian := @p584_l24

theorem proposition_22_5_a (ha : ω.IsAlt) (h : ω.Nondegenerate) : p584_l21 ω S ↔ p584_l21 ω (ω.orthogonal S) := by
  unfold p584_l21
  rw [exercise_22_4 S ha h]
  exact disjoint_comm
abbrev SymplecticComplementCriterion := @proposition_22_5_a

theorem proposition_22_5_b (ha : ω.IsAlt) : p584_l21 ω S ↔ (ω.restrict S).Nondegenerate :=
  ((LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal ha.isRefl).trans
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ha.isRefl)).symm
abbrev RestrictionNondegenerate := @proposition_22_5_b

theorem proposition_22_5_c (ω : LinearMap.BilinForm ℝ V) : p584_l22 ω S ↔ ω.restrict S = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact h y.property x x.property
  · intro h x hx y hy
    exact LinearMap.congr_fun (LinearMap.congr_fun h ⟨y, hy⟩) ⟨x, hx⟩
abbrev IsotropicRestriction := @proposition_22_5_c

theorem proposition_22_5_d (ha : ω.IsAlt) (h : ω.Nondegenerate) : p584_l23 ω S ↔ p584_l22 ω (ω.orthogonal S) := by
  unfold p584_l23 p584_l22
  rw [exercise_22_4 S ha h]
abbrev CoisotropicComplement := @proposition_22_5_d

theorem proposition_22_5_e (h : ω.Nondegenerate) :
    p584_l24 ω S ↔ ω.restrict S = 0 ∧ 2 * finrank ℝ S = finrank ℝ V := by
  rw [← proposition_22_5_c S ω, two_mul]
  have hd := lemma_22_3 S h
  constructor
  · intro he
    exact ⟨le_of_eq he, by rw [← show S = ω.orthogonal S from he] at hd; exact hd⟩
  · rintro ⟨hi, he⟩
    exact Submodule.eq_of_le_of_finrank_le hi (le_of_eq (Nat.add_left_cancel (hd.trans he.symm)))
abbrev LagrangianDimension := @proposition_22_5_e

theorem proposition_22_5 (ha : ω.IsAlt) (h : ω.Nondegenerate) :
    (p584_l21 ω S ↔ p584_l21 ω (ω.orthogonal S)) ∧
    (p584_l21 ω S ↔ (ω.restrict S).Nondegenerate) ∧
    (p584_l22 ω S ↔ ω.restrict S = 0) ∧
    (p584_l23 ω S ↔ p584_l22 ω (ω.orthogonal S)) ∧
    (p584_l24 ω S ↔ ω.restrict S = 0 ∧ 2 * finrank ℝ S = finrank ℝ V) :=
  ⟨proposition_22_5_a S ha h, proposition_22_5_b S ha, proposition_22_5_c S ω,
    proposition_22_5_d S ha h, proposition_22_5_e S h⟩
abbrev SubspaceCriteria := @proposition_22_5

abbrev problem_22_1 := @proposition_22_5
abbrev ProveSubspaceCriteria := @problem_22_1

end Lee.IntroductionToSmoothManifolds.Chapter22
