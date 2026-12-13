import Zoerich.MathematicalAnalysis1.Chapter01.Relations
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.PNat.Basic

/-! §1.4.1. Compare types in a common universe. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

noncomputable section

open Set Function Cardinal
open scoped Cardinal

universe u
variable (X Y Z : Type u)

theorem p046_l35 : Nonempty (X ≃ Y) ↔ ∃ f : X → Y, Bijective f :=
  ⟨fun ⟨e⟩ => ⟨e,e.bijective⟩,fun ⟨f,h⟩ => ⟨Equiv.ofBijective f h⟩⟩

theorem p047_l04 : Equivalence (fun A B : Type u => Nonempty (A ≃ B)) :=
  ⟨fun A => ⟨Equiv.refl A⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

theorem p047_l07 : #X = #Y ↔ Nonempty (X ≃ Y) := Cardinal.eq

theorem p047_l18 : #X ≤ #Y ↔ ∃ S : Set Y, #X = #S := by
  exact le_mk_iff_exists_set.trans (exists_congr fun _ => eq_comm)

theorem p047_l22 (A : Set X) : #A ≤ #X := mk_set_le A

theorem p047_l25 :
    let I := Ioo (-1 : ℝ) 1
    I ⊂ univ ∧ Bijective (fun x : I => x.val / (1 - |x.val|)) := by
  intro I
  have d (x : I) : 0 < 1 - |x.val| := sub_pos.mpr (abs_lt.mpr x.property)
  have p (y : ℝ) : 0 < 1 + |y| := by positivity
  let g : ℝ → I := fun y => ⟨y/(1+|y|), abs_lt.mp (by
    rw [abs_div,abs_of_pos (p y),div_lt_iff₀ (p y)]
    linarith)⟩
  refine ⟨⟨subset_univ _, fun h => lt_irrefl (1:ℝ) (h (mem_univ 1)).2⟩,
    bijective_iff_has_inverse.mpr ⟨g,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change x.val/(1-|x.val|)/(1+|x.val/(1-|x.val|)|) = x.val
    rw [abs_div, abs_of_pos (d x),
      show 1 + |x.val|/(1-|x.val|) = 1/(1-|x.val|) by
        have := d x; field_simp <;> ring]
    have := d x
    field_simp
  · intro y
    change y/(1+|y|)/(1-|y/(1+|y|)|) = y
    rw [abs_div, abs_of_pos (p y),
      show 1 - |y|/(1+|y|) = 1/(1+|y|) by
        have := p y; field_simp <;> ring]
    have := p y
    field_simp

theorem p047_l29 : Infinite X ↔ ∃ S : Set X, S ⊂ univ ∧ Nonempty (X ≃ S) := by
  classical
  constructor
  · intro h
    letI := h
    let x := Classical.arbitrary X
    have small : #({x} : Set X) < #X := by
      simpa using (one_lt_aleph0.trans_le (aleph0_le_mk X))
    exact ⟨{x}ᶜ,⟨subset_univ _,fun t => t (mem_univ x) rfl⟩,
      Cardinal.eq.mp (mk_compl_of_infinite _ small).symm⟩
  · rintro ⟨S,h,⟨e⟩⟩
    refine ⟨fun fin => ?_⟩
    letI := fin
    have onto : Surjective (fun x => (e x).val) :=
      Finite.surjective_of_injective (Subtype.val_injective.comp e.injective)
    apply h.2
    intro x _
    obtain ⟨y,rfl⟩ := onto x
    exact (e y).property

theorem p047_l31 : Finite X ↔ ¬ ∃ S : Set X, S ⊂ univ ∧ Nonempty (X ≃ S) := by
  rw [← p047_l29, not_infinite_iff_finite]

theorem order_1_4_1 (a : #X ≤ #Y) (b : #Y ≤ #Z) : #X ≤ #Z := a.trans b

theorem order_1_4_2 (a : #X ≤ #Y) (b : #Y ≤ #X) : #X = #Y := le_antisymm a b

theorem order_1_4_3 : #X ≤ #Y ∨ #Y ≤ #X := le_total _ _

theorem p048_l04 : #X < #Y ↔ #X ≤ #Y ∧ #X ≠ #Y := lt_iff_le_and_ne

theorem p048_l10 : #X ≤ #(Set X) :=
  mk_le_of_injective (f := fun x : X => ({x} : Set X)) (by intro a b h; simpa using h)

theorem p048_l13 (f : X → Set X) : {x | x ∉ f x} ∉ range f := by
  rintro ⟨a,e⟩
  have h : a ∈ f a ↔ a ∉ f a := Set.ext_iff.mp e a
  have n : a ∉ f a := fun t => h.mp t t
  exact n (h.mpr n)

theorem theorem_1_4 : #X < #(Set X) := by
  refine lt_of_le_of_ne (p048_l10 X) ?_
  intro h
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact p048_l13 X e (e.surjective _)

theorem p048_l22 [Infinite X] : ℵ₀ ≤ #X ∧ #X < #(Set X) :=
  ⟨aleph0_le_mk _,theorem_1_4 X⟩

theorem p047_l13 (f : ℕ+ → Set ℕ+) : ¬ Surjective f :=
  fun h => p048_l13 _ f (h _)

abbrev Equipollent := @p046_l35
abbrev EquipollenceEquivalence := @p047_l04
abbrev CardinalClasses := @p047_l07
abbrev CardinalComparison := @p047_l18
abbrev SubsetCardinality := @p047_l22
abbrev OpenIntervalBijection := @p047_l25
abbrev DedekindInfinity := @p047_l29
abbrev DedekindFiniteness := @p047_l31
abbrev CardinalTransitivity := @order_1_4_1
abbrev SchroederBernstein := @order_1_4_2
abbrev CardinalTotality := @order_1_4_3
abbrev StrictCardinalComparison := @p048_l04
abbrev SingletonEmbedding := @p048_l10
abbrev CantorDiagonal := @p048_l13
abbrev PowerSetLarger := @theorem_1_4
abbrev DistinctInfinities := @p048_l22
abbrev NaturalEnumerationImpossible := @p047_l13

end

end Zoerich.MathematicalAnalysis1.Chapter01
