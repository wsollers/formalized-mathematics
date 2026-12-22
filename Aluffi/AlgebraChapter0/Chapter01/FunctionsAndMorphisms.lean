import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

noncomputable section
open CategoryTheory CategoryTheory.Limits
variable {A B D E : Type*}
namespace Aluffi.AlgebraChapter0.Chapter01

abbrev definition_1_1_1 (r : A → A → Prop) := Equivalence r
abbrev EquivalenceRelation := @definition_1_1_1

theorem p031_l06 (s : Setoid A) (a b : A) : Quotient.mk s a = Quotient.mk s b ↔ s.r a b :=
  Quotient.eq
abbrev ClassesCoincide := @p031_l06

theorem p034_l03 (f : A → B) (g : B → D) (h : D → E) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := rfl
abbrev CompositionAssociativity := @p034_l03

theorem p034_l21 (f : A → B) : id ∘ f = f ∧ f ∘ id = f := ⟨rfl, rfl⟩
abbrev IdentityCompositions := @p034_l21

theorem p034_l59 [Finite A] (e : A ≃ B) : Finite B ∧ Nat.card A = Nat.card B :=
  ⟨Finite.of_equiv A e, Nat.card_congr e⟩
abbrev TransportFiniteSize := @p034_l59

theorem proposition_1_2_1 [Nonempty A] (f : A → B) :
    (Function.HasLeftInverse f ↔ Function.Injective f) ∧
    (Function.HasRightInverse f ↔ Function.Surjective f) :=
  ⟨Function.injective_iff_hasLeftInverse.symm, Function.surjective_iff_hasRightInverse.symm⟩
abbrev InverseCriteria := @proposition_1_2_1

theorem corollary_1_2_2 (f : A → B) : Function.Bijective f ↔
    ∃ g : B → A, Function.LeftInverse g f ∧ Function.RightInverse g f :=
  Function.bijective_iff_has_inverse
abbrev BijectionCriterion := @corollary_1_2_2

theorem proposition_1_2_3 (f : A → B) : Function.Injective f ↔
    ∀ (Z : Type) (u v : Z → A), f ∘ u = f ∘ v → u = v := by
  constructor
  · intro h Z u v he
    exact funext fun z => h (congrFun he z)
  · intro h a b hab
    exact congrFun (h Unit (fun _ => a) (fun _ => b) (funext fun _ => hab)) ()
abbrev InjectionCancellation := @proposition_1_2_3

theorem exercise_1_2_1 (S : Type*) [DecidableEq S] [Fintype S] :
    Fintype.card (Equiv.Perm S) = Nat.factorial (Fintype.card S) := Fintype.card_perm
abbrev CountPermutations := @exercise_1_2_1

theorem exercise_1_2_2 [Nonempty A] (f : A → B) : Function.HasRightInverse f ↔ Function.Surjective f :=
  (proposition_1_2_1 f).2
abbrev RightInverseCriterion := @exercise_1_2_2

theorem exercise_1_2_3 (e : A ≃ B) (d : B ≃ D) : Function.Bijective e.symm ∧ Function.Bijective (d ∘ e) :=
  ⟨e.symm.bijective, d.bijective.comp e.bijective⟩
abbrev InverseAndCompositeBijections := @exercise_1_2_3

theorem exercise_1_2_6 (f : A → B) : Function.RightInverse (fun a => (a, f a)) Prod.fst := fun _ => rfl
abbrev GraphSection := @exercise_1_2_6

theorem exercise_1_2_10 (S T : Type*) [DecidableEq S] [Fintype S] [Fintype T] :
    Fintype.card (S → T) = Fintype.card T ^ Fintype.card S := Fintype.card_fun
abbrev CountFunctions := @exercise_1_2_10

theorem exercise_1_3_2 (S : Type*) [DecidableEq S] [Fintype S] :
    Fintype.card (S → S) = Fintype.card S ^ Fintype.card S := exercise_1_2_10 S S

variable {C : Type*} [Category C] {X Y : C}
abbrev CountEndomorphisms := @exercise_1_3_2

abbrev definition_1_4_7 (f : X ⟶ Y) := Mono f
abbrev Monomorphism := @definition_1_4_7

abbrev definition_1_4_8 (f : X ⟶ Y) := Epi f
abbrev Epimorphism := @definition_1_4_8

theorem proposition_1_4_2 (f : X ⟶ Y) (g h : Y ⟶ X) (hl : f ≫ g = 𝟙 X) (hr : h ≫ f = 𝟙 Y) : g = h := by
  calc
    g = 𝟙 Y ≫ g := (Category.id_comp g).symm
    _ = h ≫ f ≫ g := by rw [← hr, Category.assoc]
    _ = h := by rw [hl, Category.comp_id]
abbrev InverseUniqueness := @proposition_1_4_2

theorem proposition_1_5_4 (U V : C) :
    (IsInitial U → IsInitial V → ∃! _e : U ≅ V, True) ∧
    (IsTerminal U → IsTerminal V → ∃! _e : U ≅ V, True) := by
  constructor
  · intro u v
    exact ⟨u.uniqueUpToIso v, trivial, fun e _ => Iso.ext (u.hom_ext e.hom _)⟩
  · intro u v
    exact ⟨u.uniqueUpToIso v, trivial, fun e _ => Iso.ext (v.hom_ext e.hom _)⟩
abbrev UniversalObjectUniqueness := @proposition_1_5_4

theorem exercise_1_5_3 (u : IsTerminal X) (v : IsTerminal Y) : Nonempty (X ≅ Y) :=
  ⟨u.uniqueUpToIso v⟩
abbrev TerminalObjectIsomorphism := @exercise_1_5_3

end Aluffi.AlgebraChapter0.Chapter01
