import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory SimplexCategory Simplicial
universe u v

abbrev definition_11_1_1 := SimplexCategory
abbrev CategoryOfNonemptyOrdinals := definition_11_1_1

def remark_11_1_2 (m n : ℕ) :
    (Fin (m + 1) ⥤ Fin (n + 1)) ≃ (Fin (m + 1) →o Fin (n + 1)) :=
  OrderHom.equivFunctor.symm
abbrev OrdinalFunctorsAreMonotone := remark_11_1_2

abbrev p225_l04 : Limits.IsTerminal (⦋0⦌ : SimplexCategory) := isTerminalZero
abbrev TerminalOrdinal := p225_l04

def p225_l05 (n : ℕ) : (⦋0⦌ ⟶ ⦋n⦌) ≃ Fin (n + 1) where
  toFun arrow := arrow.toOrderHom 0
  invFun vertex := SimplexCategory.const _ _ vertex
  left_inv arrow := (eq_const_of_zero arrow).symm
  right_inv _ := rfl
abbrev ArrowsOutOfZero := p225_l05

def increasingRanges (length bound : ℕ) :
    (Fin length ↪o Fin bound) ≃ {s : Finset (Fin bound) // s.card = length} where
  toFun chain := ⟨Finset.univ.image chain, by
    rw [Finset.card_image_of_injective _ chain.injective]; simp⟩
  invFun positions := positions.val.orderEmbOfFin positions.property
  left_inv chain := (Finset.orderEmbOfFin_unique' _ (fun index =>
    Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩)).symm
  right_inv positions := Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)

private theorem spacing {length bound : ℕ} (chain : Fin (length + 1) ↪o Fin bound)
    (first last : Fin (length + 1)) (ordered : first ≤ last) :
    (chain first).val + last.val ≤ (chain last).val + first.val := by
  induction last using Fin.induction with
  | zero =>
    have : first = 0 := le_antisymm ordered (Fin.zero_le _)
    subst first; exact le_rfl
  | succ previous inductionStep =>
    by_cases equal : first = previous.succ
    · subst first; exact le_rfl
    have lt : first < previous.succ := lt_of_le_of_ne ordered equal
    change first.val < previous.val + 1 at lt
    have gap := inductionStep (show first ≤ previous.castSucc from Nat.le_of_lt_succ lt)
    have step : (chain previous.castSucc).val < (chain previous.succ).val :=
      chain.strictMono (show previous.castSucc < previous.succ from Fin.castSucc_lt_succ)
    change (chain first).val + previous.val ≤ (chain previous.castSucc).val + first.val at gap
    change (chain first).val + (previous.val + 1) ≤ (chain previous.succ).val + first.val
    omega

private def removeOffsets {m n : ℕ} (chain : Fin (m + 1) ↪o Fin (m + n + 1)) :
    Fin (m + 1) →o Fin (n + 1) where
  toFun index := ⟨(chain index).val - index.val, by
    have gap := spacing chain index (Fin.last m) (Fin.le_last _)
    have bound := (chain (Fin.last m)).isLt
    simp only [Fin.val_last] at gap
    omega⟩
  monotone' := by
    intro first last ordered
    have gap := spacing chain first last ordered
    simp only [Fin.mk_le_mk]; omega

def offsetPositions (m n : ℕ) :
    (Fin (m + 1) →o Fin (n + 1)) ≃ (Fin (m + 1) ↪o Fin (m + n + 1)) where
  toFun values := OrderEmbedding.ofStrictMono
    (fun index => ⟨(values index).val + index.val, by omega⟩) (by
      intro first last ordered
      have weak := values.monotone ordered.le
      simp only [Fin.mk_lt_mk]; omega)
  invFun := removeOffsets
  left_inv values := by ext index; simp [removeOffsets]
  right_inv chain := by
    ext index
    have gap := spacing chain 0 index (Fin.zero_le _)
    rw [Fin.val_zero] at gap
    change (chain index).val - index.val + index.val = _
    omega

theorem p225_l06 (m n : ℕ) :
    Nat.card (⦋m⦌ ⟶ ⦋n⦌) = (m + n + 1).choose (m + 1) := by
  rw [Nat.card_congr ((homEquivOrderHom (a := ⦋m⦌) (b := ⦋n⦌)).trans
    ((offsetPositions m n).trans (increasingRanges _ _)))]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset_len]
abbrev NumberOfOrdinalMaps := p225_l06

abbrev p225_l11 {n : ℕ} (index : Fin (n + 2)) := δ index
abbrev SkipVertex := @p225_l11
abbrev p225_l18 {n : ℕ} (index : Fin (n + 1)) := σ index
abbrev RepeatVertex := @p225_l18

theorem p225_l25 (n : ℕ) :
    (∀ i j : Fin (n + 2), i ≤ j → δ i ≫ δ j.succ = δ j ≫ δ i.castSucc) ∧
    (∀ i j : Fin (n + 1), i ≤ j → σ i.castSucc ≫ σ j = σ j.succ ≫ σ i) ∧
    (∀ (i : Fin (n + 2)) (j : Fin (n + 1)), i ≤ j.castSucc →
      δ i.castSucc ≫ σ j.succ = σ j ≫ δ i) ∧
    (∀ i : Fin (n + 1), δ i.castSucc ≫ σ i = 𝟙 _ ∧ δ i.succ ≫ σ i = 𝟙 _) ∧
    (∀ (i : Fin (n + 2)) (j : Fin (n + 1)), j.castSucc < i →
      δ i.succ ≫ σ j.castSucc = σ j ≫ δ i) :=
  ⟨fun _ _ => δ_comp_δ, fun _ _ => σ_comp_σ, fun _ _ => δ_comp_σ_of_le,
    fun _ => ⟨δ_comp_σ_self, δ_comp_σ_succ⟩, fun _ _ => δ_comp_σ_of_gt⟩
abbrev CosimplicialRelations := p225_l25

end Laures.ABasicCourseInTopology.Chapter11
