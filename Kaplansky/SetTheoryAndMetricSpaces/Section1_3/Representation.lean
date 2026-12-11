import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Data.Fintype.Order
import Mathlib.Order.PrimeSeparator
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Data.Set.Countable

/-! # Section 1.3: Boolean algebra representations -/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

theorem finiteBooleanAlgebraRepresentation [BooleanAlgebra α] [Finite α] :
    ∃ β : Type u, Finite β ∧ Nonempty (α ≃o Set β) := by
  letI := Fintype.ofFinite α
  letI := Fintype.toCompleteAtomicBooleanAlgebra α
  exact ⟨{a : α // IsAtom a}, inferInstance, ⟨CompleteAtomicBooleanAlgebra.toSetOfIsAtom⟩⟩
abbrev FiniteBooleanAlgebraRepresentation := @finiteBooleanAlgebraRepresentation

theorem booleanAlgebraSetRepresentation [BooleanAlgebra α] :
    ∃ (β : Type u) (f : α → Set β), Function.Injective f ∧
      f ⊥ = ∅ ∧ f ⊤ = Set.univ ∧
      (∀ a b, f (a ⊔ b) = f a ∪ f b) ∧
      (∀ a b, f (a ⊓ b) = f a ∩ f b) ∧
      (∀ a, f aᶜ = (f a)ᶜ) := by
  classical
  let β := {I : Order.Ideal α // I.IsPrime}
  let f : α → Set β := fun a => {I | a ∉ I.val}
  have reflect {a b : α} (h : f a ⊆ f b) : a ≤ b := by
    by_contra hab
    have hd : Disjoint (Order.PFilter.principal a : Set α)
        (Order.Ideal.principal b : Set α) := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact hab (le_trans hx hy)
    obtain ⟨J, hJ, hbJ, hdJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
    have haJ : a ∉ J := Set.disjoint_left.mp hdJ le_rfl
    have hbJ' : b ∈ J := hbJ Order.Ideal.mem_principal_self
    exact h (show (⟨J, hJ⟩ : β) ∈ f a from haJ) hbJ'
  refine ⟨β, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact le_antisymm (reflect h.subset) (reflect h.symm.subset)
  · ext I
    simp [f]
  · ext I
    have h := I.property.toIsProper.top_notMem
    simp [f, h]
  · intro a b
    ext I
    change ¬ (a ⊔ b ∈ I.val) ↔ _
    rw [Order.Ideal.sup_mem_iff]
    exact not_and_or
  · intro a b
    ext I
    change (a ⊓ b ∉ I.val) ↔ (a ∉ I.val ∧ b ∉ I.val)
    constructor
    · intro h
      exact ⟨fun ha => h (I.val.lower inf_le_left ha),
        fun hb => h (I.val.lower inf_le_right hb)⟩
    · rintro ⟨ha, hb⟩ hab
      exact (I.property.mem_or_mem hab).elim ha hb
  · intro a
    ext I
    change (aᶜ ∉ I.val) ↔ ¬ (a ∉ I.val)
    constructor
    · intro h ha
      exact h (I.property.compl_mem_of_notMem ha)
    · intro ha hc
      have ha' : a ∈ I.val := not_not.mp ha
      have ht := Order.Ideal.sup_mem ha' hc
      rw [sup_compl_eq_top] at ht
      exact I.property.toIsProper.top_notMem ht
abbrev BooleanAlgebraSetRepresentation := @booleanAlgebraSetRepresentation

/-- The finite/cofinite algebra on the naturals is infinite and countable,
so cannot be the full powerset of any type. -/
theorem infiniteBooleanAlgebraNeedNotBePowerSet :
    ∃ B : BooleanSubalgebra (Set ℕ), Infinite B ∧
      ∀ β : Type u, ¬ Nonempty (B ≃o Set β) := by
  classical
  let B : BooleanSubalgebra (Set ℕ) := {
    carrier := {s | s.Finite ∨ sᶜ.Finite}
    supClosed' := by
      intro s hs t ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact Or.inl (hs.union ht)
      · exact Or.inr (ht.subset (by intro x hx; exact hx ∘ Or.inr))
      · exact Or.inr (hs.subset (by intro x hx; exact hx ∘ Or.inl))
      · exact Or.inr (hs.subset (by intro x hx; exact hx ∘ Or.inl))
    infClosed' := by
      intro s hs t ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact Or.inl (hs.subset Set.inter_subset_left)
      · exact Or.inl (hs.subset Set.inter_subset_left)
      · exact Or.inl (ht.subset Set.inter_subset_right)
      · exact Or.inr (by simpa only [Set.inf_eq_inter, Set.compl_inter] using hs.union ht)
    compl_mem' := by intro s hs; simpa only [Set.mem_setOf_eq, compl_compl, or_comm] using hs
    bot_mem' := Or.inl Set.finite_empty }
  have hc : Countable B := by
    have h : {s : Set ℕ | s.Finite ∨ sᶜ.Finite} =
        {s : Set ℕ | s.Finite} ∪ compl '' {s : Set ℕ | s.Finite} := by
      ext s
      constructor
      · rintro (hs | hs)
        · exact Or.inl hs
        · exact Or.inr ⟨sᶜ, hs, compl_compl s⟩
      · rintro (hs | ⟨t, ht, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr (by simpa using ht)
    change Set.Countable {s : Set ℕ | s.Finite ∨ sᶜ.Finite}
    rw [h]
    exact Set.Countable.setOf_finite.union (Set.Countable.setOf_finite.image compl)
  let g : ℕ → B := fun n => ⟨{n}, Or.inl (Set.finite_singleton n)⟩
  have hg : Function.Injective g := by
    intro m n h
    exact Set.singleton_injective (congrArg Subtype.val h)
  have hi : Infinite B := Infinite.of_injective g hg
  refine ⟨B, hi, ?_⟩
  intro β ⟨e⟩
  letI := hc
  by_cases hβ : Finite β
  · letI := hβ
    haveI : Finite B := Finite.of_injective e e.injective
    exact hi.false
  · letI : Infinite β := not_finite_iff_infinite.mp hβ
    let j := Infinite.natEmbedding β
    obtain ⟨k, hk⟩ := Countable.exists_injective_nat B
    exact Function.cantor_injective (fun s : Set ℕ => k (e.symm (j '' s)))
      (hk.comp (e.symm.injective.comp j.injective.image_injective))
abbrev InfiniteBooleanAlgebraNeedNotBePowerSet := @infiniteBooleanAlgebraNeedNotBePowerSet

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
