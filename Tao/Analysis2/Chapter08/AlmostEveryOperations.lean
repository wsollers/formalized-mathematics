import Tao.Analysis2.Chapter08.UpperEstimate

/-! The exceptional sets in the reductions of §8.5 are finite or
countable unions of null sets. No measurability of an exceptional
section is required to discard it. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {P Q : Coordinates n → Prop}

theorem aeEverywhere (h : ∀ x ∈ Ω, P x) : AlmostEvery Ω P := by
  have he : {x ∈ Ω | ¬ P x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hx.2 (h x hx.1)
  exact (congrArg outer he).trans lemma_7_2_5_v

theorem aeConsequence (hp : AlmostEvery Ω P) (h : ∀ x ∈ Ω, P x → Q x) :
    AlmostEvery Ω Q := by
  have hs : {x ∈ Ω | ¬ Q x} ⊆ {x ∈ Ω | ¬ P x} :=
    fun x hx => ⟨hx.1,fun p => hx.2 (h x hx.1 p)⟩
  exact le_antisymm ((lemma_7_2_5_vii hs).trans_eq hp) bot_le

theorem aeExtend (hp : AlmostEvery Ω P) (h : ∀ x ∈ Ω, P x → Q x)
    (h' : ∀ x ∉ Ω, Q x) : AlmostEvery univ Q := by
  have hs : {x ∈ univ | ¬ Q x} ⊆ {x ∈ Ω | ¬ P x} := by
    intro x hx
    have hΩ : x ∈ Ω := Classical.byContradiction fun he => hx.2 (h' x he)
    exact ⟨hΩ,fun p => hx.2 (h x hΩ p)⟩
  exact le_antisymm ((lemma_7_2_5_vii hs).trans_eq hp) bot_le

theorem aeAnd (hp : AlmostEvery Ω P) (hq : AlmostEvery Ω Q) :
    AlmostEvery Ω (fun x => P x ∧ Q x) := by
  have hs : {x ∈ Ω | ¬ (P x ∧ Q x)} ⊆ {x ∈ Ω | ¬ P x} ∪ {x ∈ Ω | ¬ Q x} := by
    intro x hx
    by_cases p : P x
    · exact .inr ⟨hx.1,fun q => hx.2 ⟨p,q⟩⟩
    exact .inl ⟨hx.1,p⟩
  exact le_antisymm ((lemma_7_2_5_vii hs).trans ((outer_union _ _).trans_eq
    ((congrArg₂ (· + ·) hp hq).trans (zero_add _)))) bot_le

theorem aeAll {R : ℕ → Coordinates n → Prop} (h : ∀ k, AlmostEvery Ω (R k)) :
    AlmostEvery Ω (fun x => ∀ k, R k x) := by
  let A (k : ℕ) := {x ∈ Ω | ¬ R k x}
  have hs : {x ∈ Ω | ¬ ∀ k, R k x} ⊆ ⋃ k, A k := by
    intro x hx
    obtain ⟨k,hk⟩ := not_forall.mp hx.2
    exact mem_iUnion.mpr ⟨k,hx.1,hk⟩
  exact le_antisymm ((lemma_7_2_5_vii hs).trans ((lemma_7_2_5_x A).trans_eq
    ((tsum_congr h).trans tsum_zero))) bot_le

theorem transferNonnegative {f g : Coordinates n → ℝ≥0∞} (hf : NonnegativeMeasurable Ω f)
    (h : AlmostEvery Ω (fun x => f x = g x)) :
    NonnegativeMeasurable Ω g ∧ nonnegativeIntegral Ω g = nonnegativeIntegral Ω f := by
  have he : EqOn f g (Ω \ {x ∈ Ω | f x ≠ g x}) :=
    fun _ hx => Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩
  exact ⟨nullModificationMeasurable hf h he,(proposition_8_2_6_d (nonnegativeDomain hf) h).symm⟩

end

end Tao.Analysis2.Chapter08
