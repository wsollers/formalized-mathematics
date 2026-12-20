import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Coset.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
variable (k E : Type*) [Field k] [Field E] [Algebra k E]

def p188_l14 (K : Type*) [Field K] [Algebra k K] : MulAction (E ≃ₐ[k] E) (K →ₐ[k] E) where
  smul automorphism embedding := automorphism.toAlgHom.comp embedding
  one_smul _ := AlgHom.ext fun _ => rfl
  mul_smul _ _ _ := AlgHom.ext fun _ => rfl
abbrev EmbeddingAction := p188_l14

def p188_l16 (M : Type*) [MulAction (E ≃ₐ[k] E) M] : Subalgebra k (M → E) where
  carrier := {f | ∀ (g : E ≃ₐ[k] E) x, f (g • x) = g (f x)}
  add_mem' := fun first second g x => (congrArg₂ (· + ·) (first g x) (second g x)).trans
    (map_add g _ _).symm
  mul_mem' := fun first second g x => (congrArg₂ (· * ·) (first g x) (second g x)).trans
    (map_mul g _ _).symm
  algebraMap_mem' := fun scalar g _ => (g.commutes scalar).symm
abbrev EquivariantFunctionAlgebra := p188_l16

variable {k E}
def p188_l17 (H : Subgroup (E ≃ₐ[k] E)) :
    p188_l16 k E ((E ≃ₐ[k] E) ⧸ H) ≃ₐ[k] IntermediateField.fixedField H := by
  let origin : (E ≃ₐ[k] E) ⧸ H := QuotientGroup.mk 1
  let evaluate : p188_l16 k E ((E ≃ₐ[k] E) ⧸ H) →ₐ[k] IntermediateField.fixedField H := {
    toFun f := ⟨f.val origin,(IntermediateField.mem_fixedField_iff H _).mpr (by
      intro g member
      have fixesOrigin : g • origin = origin := by
        change QuotientGroup.mk (g * 1) = (QuotientGroup.mk 1 : (E ≃ₐ[k] E) ⧸ H)
        rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
        exact member
      exact (f.property g origin).symm.trans (congrArg f.val fixesOrigin))⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    commutes' _ := rfl }
  refine AlgEquiv.ofBijective evaluate ⟨?_,?_⟩
  · intro f g sameValue
    have agreeAtOrigin : f.val origin = g.val origin := congrArg Subtype.val sameValue
    apply Subtype.ext
    funext coset
    obtain ⟨representative,rfl⟩ := QuotientGroup.mk_surjective coset
    have represents : representative • origin =
        (QuotientGroup.mk representative : (E ≃ₐ[k] E) ⧸ H) :=
      congrArg QuotientGroup.mk (mul_one representative)
    rw [← represents,f.property,g.property,agreeAtOrigin]
  intro fixed
  let extension : (E ≃ₐ[k] E) ⧸ H → E := Quotient.lift (fun g => g fixed.val) (by
    intro g h sameCoset
    have stabilizes := (IntermediateField.mem_fixedField_iff H _).mp fixed.property
      (g⁻¹ * h) (QuotientGroup.leftRel_apply.mp sameCoset)
    change g.symm (h fixed.val) = fixed.val at stabilizes
    exact (g.symm_apply_eq.mp stabilizes).symm)
  refine ⟨⟨extension,?_⟩,Subtype.ext rfl⟩
  intro g coset
  obtain ⟨representative,rfl⟩ := QuotientGroup.mk_surjective coset
  rfl
abbrev CosetFunctionsAsFixedField := @p188_l17

end Laures.ABasicCourseInTopology.Chapter08
