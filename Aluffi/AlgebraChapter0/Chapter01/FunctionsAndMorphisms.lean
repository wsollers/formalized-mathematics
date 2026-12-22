import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Setoid.Partition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

noncomputable section
open CategoryTheory CategoryTheory.Limits
variable {A B D E : Type*}
namespace Aluffi.AlgebraChapter0.Chapter01

theorem p024_l18 (S T : Set A) : S = T ↔ ∀ a, a ∈ S ↔ a ∈ T := Set.ext_iff
abbrev MembershipExtensionality := @p024_l18

theorem p026_l05 (a : ℤ) : (∃ n : ℤ, a = 2 * n) ↔ ∃! n : ℤ, a = 2 * n := by
  refine ⟨?_, fun h => h.exists⟩
  rintro ⟨n, rfl⟩
  exact ⟨n, rfl, fun y hy => by omega⟩
abbrev UniqueIntegerHalf := @p026_l05

theorem p026_l16 : (∀ a : ℤ, ∃ b : ℤ, b = 2 * a) ∧ ¬ (∃ b : ℤ, ∀ a : ℤ, b = 2 * a) := by
  refine ⟨fun a => ⟨2 * a, rfl⟩, ?_⟩
  rintro ⟨b, h⟩
  exact (show (2 : ℤ) * 0 ≠ 2 * 1 by decide) ((h 0).symm.trans (h 1))
abbrev QuantifierOrderMatters := @p026_l16

theorem p026_l43 (S T : Set A) : ∅ ⊆ S ∧ S ⊆ S ∧ (S ⊆ T → T ⊆ S → S = T) :=
  ⟨Set.empty_subset S, Set.Subset.refl S, Set.Subset.antisymm⟩
abbrev InclusionLaws := @p026_l43

abbrev definition_1_1_1 (r : A → A → Prop) := Equivalence r
abbrev EquivalenceRelation := @definition_1_1_1

theorem p030_l21 (P : Set (Set A)) : Setoid.IsPartition P ↔
    ∅ ∉ P ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ := by
  refine ⟨fun h => ⟨h.1, h.pairwiseDisjoint, h.sUnion_eq_univ⟩, ?_⟩
  rintro ⟨hne, hd, hu⟩
  refine hd.isPartition_of_exists_of_ne_empty ?_ hne
  intro a
  exact Set.mem_sUnion.mp (show a ∈ ⋃₀ P from hu.symm ▸ Set.mem_univ a)
abbrev PartitionCharacterization := @p030_l21

abbrev definition_1_1_2 (s : Setoid A) := s.classes
abbrev QuotientAsClasses := @definition_1_1_2

theorem p030_l33 (s : Setoid A) : ∃ e : Quotient s ≃ ↥(QuotientAsClasses s),
    ∀ a, (e (Quotient.mk s a) : Set A) = {x | s.r x a} :=
  ⟨Setoid.quotientEquivClasses s, Setoid.quotientEquivClasses_mk_eq s⟩
abbrev QuotientClassCorrespondence := @p030_l33

theorem p031_l06 (s : Setoid A) (a b : A) : Quotient.mk s a = Quotient.mk s b ↔ s.r a b :=
  Quotient.eq
abbrev ClassesCoincide := @p031_l06

theorem p031_l16 (E : A → A → Prop) : ¬ ∃ r, ∀ x, E x r ↔ ¬ E x x := by
  rintro ⟨r, h⟩
  have hn : ¬ E r r := fun e => (h r).mp e e
  exact hn ((h r).mpr hn)
abbrev RussellObstruction := @p031_l16

theorem exercise_1_1_2 (s : Setoid A) : ∅ ∉ s.classes ∧ s.classes.PairwiseDisjoint id ∧
    ⋃₀ s.classes = Set.univ := (p030_l21 s.classes).mp (Setoid.isPartition_classes s)
abbrev ClassesPartitionCarrier := @exercise_1_1_2

theorem exercise_1_1_3 (P : Set (Set A)) (h : Setoid.IsPartition P) : ∃! s : Setoid A, s.classes = P := by
  refine ⟨Setoid.mkClasses P h.2, Setoid.classes_mkClasses P h, ?_⟩
  intro s hs
  exact Setoid.classes_inj.mpr (hs.trans (Setoid.classes_mkClasses P h).symm)
abbrev RecoverRelationFromPartition := @exercise_1_1_3

theorem exercise_1_1_5 : ∃ r : ℕ → ℕ → Prop, (∀ x, r x x) ∧ (∀ x y, r x y → r y x) ∧
    (r 0 1 ∧ r 1 2 ∧ ¬ r 0 2) ∧ ¬ Setoid.IsPartition (Set.range fun x => {y | r y x}) := by
  let r : ℕ → ℕ → Prop := fun x y => x = y ∨ x = 1 ∨ y = 1
  refine ⟨r, fun _ => Or.inl rfl, ?_, by simp [r], ?_⟩
  · rintro x y (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro h
    have he : {y | r y 1} = {y | r y 2} :=
      (h.2 1).unique ⟨⟨1, rfl⟩, by simp [r]⟩ ⟨⟨2, rfl⟩, by simp [r]⟩
    have hz : 0 ∈ {y | r y 1} := by simp [r]
    rw [he] at hz
    simpa [r] using hz
abbrev OverlappingClasses := @exercise_1_1_5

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
