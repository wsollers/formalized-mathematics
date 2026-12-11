import Kaplansky.SetTheoryAndMetricSpaces.Appendix2.AlgebraDefinitions
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.Order

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u

theorem ulmFiltrationStabilizes (p : ℕ) (G : Type u) [AddCommGroup G] :
    ∃ α : Ordinal.{u}, ulmFiltration p G α =
      (ulmFiltration p G α).map (p • AddMonoidHom.id G) := by
  let φ : OrderDual (AddSubgroup G) → OrderDual (AddSubgroup G) :=
    fun H => H.map (p • AddMonoidHom.id G)
  have hφ : ∀ H, H ≤ φ H := by
    intro H x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact H.nsmul_mem hy p
  have hm : Antitone (ulmFiltration p G) := monotone_transfiniteIterate φ ⊥ hφ
  have hs (α : Ordinal.{u}) : ulmFiltration p G (Order.succ α) = φ (ulmFiltration p G α) :=
    transfiniteIterate_succ φ ⊥ α (not_isMax α)
  have hn := not_injective_of_ordinal (ulmFiltration p G)
  rw [Function.not_injective_iff] at hn
  obtain ⟨α,β,he,hne⟩ := hn
  have hfix : ∀ a b : Ordinal.{u}, a < b → ulmFiltration p G a = ulmFiltration p G b →
      ulmFiltration p G a = φ (ulmFiltration p G a) := by
    intro a b hab heq
    rw [← hs]
    exact le_antisymm (heq ▸ hm (Order.succ_le_of_lt hab)) (hm (Order.le_succ a))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨α,hfix α β h he⟩
  · exact ⟨β,hfix β α h he.symm⟩
abbrev UlmFiltrationStabilizes := ulmFiltrationStabilizes

theorem ulmQuotientVectorSpace (p : ℕ) (G : Type u) [AddCommGroup G] [Fact p.Prime]
    (α : Ordinal.{u}) :
    let A := pTorsionSubgroup p G ⊓ ulmFiltration p G α
    let B := (pTorsionSubgroup p G ⊓ ulmFiltration p G (α+1)).comap A.subtype
    Nonempty (Module (ZMod p) (A ⧸ B)) ∧ ∀ x : A ⧸ B, p • x = 0 := by
  dsimp only
  let A := pTorsionSubgroup p G ⊓ ulmFiltration p G α
  let B := (pTorsionSubgroup p G ⊓ ulmFiltration p G (α+1)).comap A.subtype
  have hB : ∀ x : A, p • x ∈ B := by
    intro x
    have hx : p • x = (0 : A) := Subtype.ext x.property.1
    rw [hx]
    exact B.zero_mem
  refine ⟨⟨QuotientAddGroup.zmodModule hB⟩,?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with | H x =>
    rw [← QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff]
    exact hB x
abbrev UlmQuotientVectorSpace := ulmQuotientVectorSpace
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
