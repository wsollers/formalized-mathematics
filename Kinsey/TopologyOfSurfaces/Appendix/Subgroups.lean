import Kinsey.TopologyOfSurfaces.Appendix.Groups
import Mathlib.Algebra.Group.Subgroup.Ker

namespace Kinsey.TopologyOfSurfaces.Appendix

abbrev definition_a_2 := Subgroup
abbrev SubgroupStructure := definition_a_2

variable {G : Type*} [Group G]

theorem p255_l19 (x : G) : x ∈ (⊥ : Subgroup G) ↔ x = 1 := Subgroup.mem_bot
abbrev IdentitySubgroup := @p255_l19

theorem p255_l20 :
    Function.Injective (Int.castAddHom ℝ) ∧
    ∀ x : ℝ, x ∈ (Int.castAddHom ℝ).range ↔ ∃ n : ℤ, (n : ℝ) = x :=
  ⟨Int.cast_injective, fun _ => Iff.rfl⟩
abbrev IntegralRealSubgroup := p255_l20

theorem p255_l22 (s : Set G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔
    (∀ x ∈ s, ∀ y ∈ s, x*y ∈ s) ∧ 1 ∈ s ∧ ∀ x ∈ s, x⁻¹ ∈ s := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨fun _ hx _ hy => H.mul_mem hx hy, H.one_mem, fun _ hx => H.inv_mem hx⟩
  · rintro ⟨hm, ho, hi⟩
    exact ⟨{ carrier := s, mul_mem' := fun hx hy => hm _ hx _ hy, one_mem' := ho,
             inv_mem' := fun hx => hi _ hx }, rfl⟩
abbrev InheritedGroupTest := @p255_l22

theorem p255_l30 {A : Type*} [CommGroup A] (H : Subgroup A) (a b : H) : a*b = b*a :=
  mul_comm ..
abbrev CommutativityPassesToSubgroups := @p255_l30

theorem theorem_a_3 (s : Set G) (hne : s.Nonempty) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ ∀ x ∈ s, ∀ y ∈ s, x * y⁻¹ ∈ s := by
  constructor
  · rintro ⟨H, rfl⟩ _ hx _ hy
    exact H.mul_mem hx (H.inv_mem hy)
  · exact fun h => ⟨Subgroup.ofDiv s hne h, rfl⟩
abbrev OneStepSubgroupTest := @theorem_a_3

theorem exercise_a_1 (s : Set G) (hne : s.Nonempty) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔ ∀ x ∈ s, ∀ y ∈ s, x * y⁻¹ ∈ s :=
  theorem_a_3 s hne
abbrev ProveSubgroupTest := @exercise_a_1

def IsCarrier {A : Type} [AddGroup A] (P : A → Prop) :=
  ∃ H : AddSubgroup A, ∀ x, x ∈ H ↔ P x

lemma ofDifference {A : Type} [AddGroup A] {P : A → Prop} (h0 : P 0)
    (h : ∀ x y, P x → P y → P (x-y)) : IsCarrier P := by
  have hn {x} (hx : P x) : P (-x) := by simpa using h 0 x h0 hx
  exact ⟨{ carrier := {x | P x}, zero_mem' := h0, neg_mem' := hn,
           add_mem' := fun {x y} hx hy => by simpa using h x (-y) hx (hn hy) }, fun _ => Iff.rfl⟩

theorem p255_l35 :
    IsCarrier (fun x : Four => x = 0 ∨ x = (1,0)) ∧
    IsCarrier (fun x : Four => x = 0) ∧
    IsCarrier (fun x : Four => x = 0 ∨ x = (0,1)) ∧
    IsCarrier (fun x : Four => x = 0 ∨ x = (1,0)+(0,1)) := by
  refine ⟨ofDifference ?_ ?_, ofDifference ?_ ?_, ofDifference ?_ ?_, ofDifference ?_ ?_⟩
  all_goals decide
abbrev ProperFourGroupSubgroups := p255_l35

theorem exercise_a_2 (P : ZMod 6 → Prop) :
    IsCarrier P ↔
    P = (fun x => x = 0) ∨ P = (fun x => x = 0 ∨ x = 3) ∨
    P = (fun x => x = 0 ∨ x = 2 ∨ x = 4) ∨ P = (fun _ => True) := by
  constructor
  · rintro ⟨H, h⟩
    have h0 := H.zero_mem
    have h5 : (5 : ZMod 6) ∈ H ↔ 1 ∈ H := by
      rw [show (5 : ZMod 6) = -1 by decide, H.neg_mem_iff]
    have h4 : (4 : ZMod 6) ∈ H ↔ 2 ∈ H := by
      rw [show (4 : ZMod 6) = -2 by decide, H.neg_mem_iff]
    have all : ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
    by_cases h1 : (1 : ZMod 6) ∈ H
    · right; right; right
      funext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      exact propext (iff_true_intro ((h _).mp (by simpa using H.zsmul_mem h1 k)))
    have h23 (h2 : (2 : ZMod 6) ∈ H) (h3 : (3 : ZMod 6) ∈ H) : False :=
      h1 (by rw [show (1 : ZMod 6) = 3-2 by decide]; exact H.sub_mem h3 h2)
    by_cases h2 : (2 : ZMod 6) ∈ H
    · have h3 : (3 : ZMod 6) ∉ H := h23 h2
      right; right; left
      funext x; apply propext; rw [← h]
      rcases all x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h5, h4, h0, h1, h2, h3] <;> decide
    by_cases h3 : (3 : ZMod 6) ∈ H
    · right; left
      funext x; apply propext; rw [← h]
      rcases all x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h5, h4, h0, h1, h2, h3] <;> decide
    · left
      funext x; apply propext; rw [← h]
      rcases all x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h5, h4, h0, h1, h2, h3] <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> apply ofDifference <;> decide
abbrev AllSubgroupsOfSix := exercise_a_2

end Kinsey.TopologyOfSurfaces.Appendix
