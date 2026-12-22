import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Logic.Equiv.List
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter08

abbrev item_8_1_1 := List (ℕ × Bool)
abbrev GroupWord := @item_8_1_1

abbrev item_8_1_1_reduced (w : item_8_1_1) := FreeGroup.IsReduced w
abbrev ReducedWord := @item_8_1_1_reduced

theorem item_8_1_1_normal (g : FreeGroup ℕ) : ∃! w : item_8_1_1, item_8_1_1_reduced w ∧ FreeGroup.mk w = g := by
  refine ⟨g.toWord, ⟨FreeGroup.isReduced_toWord, FreeGroup.mk_toWord⟩, ?_⟩
  rintro w ⟨hw, rfl⟩
  rw [FreeGroup.toWord_mk]
  exact (FreeGroup.IsReduced.reduce_eq hw).symm
abbrev UniqueReducedRepresentative := @item_8_1_1_normal

theorem item_8_1_1_mul (g h : FreeGroup ℕ) : (g*h).toWord = FreeGroup.reduce (g.toWord ++ h.toWord) :=
  FreeGroup.toWord_mul g h
abbrev JoinAndReduce := @item_8_1_1_mul

theorem item_8_1_1_unit : (1 : FreeGroup ℕ).toWord = [] := FreeGroup.toWord_one
abbrev EmptyWordIdentity := @item_8_1_1_unit

theorem item_8_1_1_free {G : Type} [Group G] (s : ℕ → G) : ∃! f : FreeGroup ℕ →* G, ∀ n, f (.of n) = s n := by
  refine ⟨FreeGroup.lift s, fun n => FreeGroup.lift_apply_of s, ?_⟩
  intro f hf
  exact FreeGroup.ext_hom _ _ (fun n => (hf n).trans (FreeGroup.lift_apply_of s).symm)
abbrev FreeGenerators := @item_8_1_1_free

def item_8_1_1_code (s : ℕ × Bool) := if s.2 then 2*s.1+1 else 2*s.1
abbrev LetterCode := @item_8_1_1_code

theorem item_8_1_1_inj : Function.Injective item_8_1_1_code := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  cases a <;> cases b <;> simp [item_8_1_1_code] at h ⊢ <;> omega
abbrev LetterCodeInjective := @item_8_1_1_inj

def item_8_1_3 (H : Type) [Group H] := ∃ (G : Subgroup (FreeGroup ℕ)) (π : G →* H),
  Function.Surjective π ∧
  REPred (fun w : item_8_1_1 => item_8_1_1_reduced w ∧ FreeGroup.mk w ∈ G) ∧
  REPred (fun w : item_8_1_1 => item_8_1_1_reduced w ∧ ∃ g : G, g ∈ π.ker ∧ g.val = FreeGroup.mk w)
abbrev RecursiveGroup := @item_8_1_3

theorem item_8_1_4_a {H : Type} [Group H] (h : item_8_1_3 H) : Countable H := by
  obtain ⟨G, π, hs, _, _⟩ := h
  have ht : Function.Injective (FreeGroup.toWord : FreeGroup ℕ → item_8_1_1) := FreeGroup.toWord_injective
  letI : Countable (FreeGroup ℕ) := ht.countable
  exact hs.countable
abbrev RecursiveGroupCountable := @item_8_1_4_a

theorem item_8_2_1_trivial {G H K : Type} [Group G] [Group H] [Group K] (f : G →* K) (g : H →* K) :
    ∃! h : Monoid.Coprod G H →* K,
      h.comp Monoid.Coprod.inl = f ∧ h.comp Monoid.Coprod.inr = g := by
  refine ⟨Monoid.Coprod.lift f g,
    ⟨Monoid.Coprod.lift_comp_inl f g, Monoid.Coprod.lift_comp_inr f g⟩, ?_⟩
  rintro h ⟨h₁, h₂⟩
  exact Monoid.Coprod.hom_ext (h₁.trans (Monoid.Coprod.lift_comp_inl f g).symm)
    (h₂.trans (Monoid.Coprod.lift_comp_inr f g).symm)
abbrev BinaryFreeProduct := @item_8_2_1_trivial

theorem item_8_2_3_a_trivial (G H : Type) [Group G] [Group H] :
    Function.Injective (Monoid.Coprod.inl : G →* Monoid.Coprod G H) ∧
    Function.Injective (Monoid.Coprod.inr : H →* Monoid.Coprod G H) :=
  ⟨Monoid.Coprod.inl_injective, Monoid.Coprod.inr_injective⟩
abbrev BinaryFreeProductEmbeddings := @item_8_2_3_a_trivial

abbrev item_8_2_5 {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) := HNNExtension G A B φ
abbrev HnnGroup := @item_8_2_5

def item_8_2_5_letter {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) : item_8_2_5 φ := HNNExtension.t⁻¹
abbrev StableLetter := @item_8_2_5_letter

theorem item_8_2_5_rel {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) (a : A) :
    (item_8_2_5_letter φ)⁻¹ * HNNExtension.of (a : G) * item_8_2_5_letter φ =
      HNNExtension.of (φ a : G) := by
  unfold item_8_2_5_letter
  rw [inv_inv]
  exact (HNNExtension.equiv_eq_conj a).symm
abbrev StableLetterRelation := @item_8_2_5_rel

theorem item_8_2_6_a {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    Function.Injective (HNNExtension.of : G →* item_8_2_5 φ) := HNNExtension.of_injective
abbrev BaseGroupEmbedding := @item_8_2_6_a

def item_8_4_1_a {G : Type} [Group G] (H : Subgroup G) :=
  ∃ (K : Type) (_ : Group K) (i : G →* K) (L : Subgroup K),
    Group.IsFinitelyPresented K ∧ Function.Injective i ∧ L.FG ∧ L.comap i = H
abbrev BenignSubgroup := @item_8_4_1_a

theorem item_8_4_1_finite {G : Type} [Group G] [Group.IsFinitelyPresented G] {H : Subgroup G}
    (h : H.FG) : item_8_4_1_a H :=
  ⟨G, inferInstance, MonoidHom.id G, H, inferInstance, fun _ _ e => e, h, Subgroup.comap_id H⟩
abbrev FinitelyGeneratedBenign := @item_8_4_1_finite

def item_8_5_1 {n : ℕ} (S : Set (FreeGroup (Fin n))) := ∃ r : ℕ, 1 < r ∧ ∀ g ∈ S,
  ∃ (i : Fin r → Fin n) (x : Fin r → ℤ), g = (List.ofFn (fun j => (FreeGroup.of (i j)) ^ (x j))).prod
abbrev BoundedSystem := @item_8_5_1

end Manin.ACourseInLogicForMathematicians.Chapter08
