import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.Group.Subgroup.Defs

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter27
variable {n : ℕ}

abbrev p468_l08 (m : ℕ) := EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m)
abbrev SpaceIsometry := @p468_l08

def p468_l16 (S : Set (EuclideanSpace ℝ (Fin n))) : Subgroup (p468_l08 n) where
  carrier := {f | ∀ x, f x ∈ S ↔ x ∈ S}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {f g} hf hg x => (hf (g x)).trans (hg x)
  inv_mem' := fun {f} hf x => by simpa using (hf (f⁻¹ x)).symm
abbrev SymmetryGroup := @p468_l16

theorem p468_l17 (S : Set (EuclideanSpace ℝ (Fin n))) (f : p468_l08 n) :
    f ∈ p468_l16 S ↔ f '' S = S := by
  change (∀ x, f x ∈ S ↔ x ∈ S) ↔ _
  constructor
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mpr hx
    · intro hy
      obtain ⟨x, rfl⟩ := f.surjective y
      exact ⟨x, (h x).mp hy, rfl⟩
  · intro he x
    constructor
    · intro hx
      rw [← he] at hx
      obtain ⟨y, hy, eq⟩ := hx
      exact f.injective eq ▸ hy
    · intro hx
      rw [← he]
      exact Set.mem_image_of_mem f hx
abbrev SymmetryImageCriterion := @p468_l17

def p469_l20 (f : p468_l08 n) : Prop := ∃ v, ∀ x, f x = x + v
abbrev IsTranslation := @p469_l20

theorem p469_l21 (f : p468_l08 n) (hf : p469_l20 f) (x y : EuclideanSpace ℝ (Fin n)) :
    f x - x = f y - y := by
  obtain ⟨v, h⟩ := hf
  rw [h, h, add_sub_cancel_left, add_sub_cancel_left]
abbrev ConstantDisplacement := @p469_l21

theorem exercise_27_1 (f : p468_l08 n) : Function.Injective f := f.injective
abbrev IsometryInjective := @exercise_27_1

theorem exercise_27_2 (m : ℕ) : ∃ H : Subgroup (p468_l08 m), ∀ f, f ∈ H ↔ p469_l20 f := by
  let H : Subgroup (p468_l08 m) := {
    carrier := {f | p469_l20 f}
    one_mem' := ⟨0, fun x => (add_zero x).symm⟩
    mul_mem' := by
      rintro f g ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨b + a, fun x => by rw [IsometryEquiv.mul_apply, ha, hb, add_assoc]⟩
    inv_mem' := by
      rintro f ⟨a, ha⟩
      refine ⟨-a, fun x => ?_⟩
      apply f.injective
      rw [IsometryEquiv.apply_inv_self, ha, neg_add_cancel_right] }
  exact ⟨H, fun _ => Iff.rfl⟩
abbrev TranslationsFormSubgroup := @exercise_27_2

end Gallian.ContemporaryAbstractAlgebra.Chapter27
