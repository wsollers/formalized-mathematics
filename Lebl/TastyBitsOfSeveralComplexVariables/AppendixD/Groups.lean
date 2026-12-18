import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.MinimalAxioms

namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD

abbrev definition_D_1 := Group
abbrev GroupStructure := definition_D_1

theorem p225_l07 {A : Type*} (op : A → A → A)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (unit : ∃ e, (∀ x, op e x = x ∧ op x e = x) ∧
      ∀ x, ∃ y, op x y = e ∧ op y x = e) :
    ∃ s : Group A, letI := s; ∀ x y, x * y = op x y := by
  obtain ⟨e, he, inv⟩ := unit
  letI : Mul A := ⟨op⟩
  letI : One A := ⟨e⟩
  letI : Inv A := ⟨fun x => (inv x).choose⟩
  exact ⟨Group.ofLeftAxioms (G := A) assoc (fun x => (he x).1) (fun x => (inv x).choose_spec.2),
    fun _ _ => rfl⟩
abbrev GroupFromBinaryOperation := @p225_l07

variable {G H : Type*} [Group G] [Group H]

theorem p225_l09 (x y z : G) :
    (x * y) * z = x * (y * z) ∧ 1 * x = x ∧ x * 1 = x ∧
      x * x⁻¹ = 1 ∧ x⁻¹ * x = 1 :=
  ⟨mul_assoc x y z, one_mul x, mul_one x, mul_inv_cancel x, inv_mul_cancel x⟩
abbrev GroupLaws := @p225_l09

theorem p225_l14 (G : Type*) [Group G] :
    IsMulCommutative G ↔ ∀ x y : G, x * y = y * x :=
  isMulCommutative_iff
abbrev AbelianCriterion := @p225_l14

private def bundle (f : G → H) (h : ∀ x y, f (x * y) = f x * f y) : G →* H where
  toFun := f
  map_mul' := h
  map_one' := mul_eq_left.mp ((h 1 1).symm.trans (congrArg f (one_mul 1)))

theorem p225_l16 (S : Set G) :
    (∃ K : Subgroup G, (K : Set G) = S) ↔
      ∃ g : Group S, letI := g; ∀ x y : S, (↑(x * y) : G) = x.val * y.val := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨inferInstanceAs (Group K), fun _ _ => rfl⟩
  · rintro ⟨g, h⟩
    letI : Group S := g
    let f := bundle (fun x : S => x.val) h
    refine ⟨f.range, Set.ext fun x => ?_⟩
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (show f y ∈ S from y.property), fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
abbrev SubgroupByInheritedProduct := @p225_l16

theorem p225_l17 (f : G → H) :
    (∃ φ : G →* H, ⇑φ = f) ↔ ∀ x y, f (x * y) = f x * f y := by
  constructor
  · rintro ⟨φ, rfl⟩; exact map_mul φ
  · exact fun h => ⟨bundle f h, rfl⟩
abbrev GroupHomomorphismCriterion := @p225_l17

theorem p225_l18 (φ : G →* H) :
    (∃ e : G ≃* H, ⇑e = ⇑φ) ↔ Function.Bijective φ := by
  constructor
  · rintro ⟨e, h⟩; rw [← h]; exact e.bijective
  · exact fun h => ⟨MulEquiv.ofBijective φ h, rfl⟩
abbrev GroupIsomorphismCriterion := @p225_l18

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
