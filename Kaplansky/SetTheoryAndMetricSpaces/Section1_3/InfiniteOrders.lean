import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.KrullDimension

/-! # Section 1.3: Infinite chains, antichains, and finite height -/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

theorem exercise_14 [PartialOrder α] [Infinite α] :
    ∃ S : Set α, S.Infinite ∧ (IsChain (· ≤ ·) S ∨ IsAntichain (· ≤ ·) S) := by
  classical
  let f := Infinite.natEmbedding α
  have chainRange (g : ℕ → α) (h : ∀ m n, m < n → g m ≤ g n) :
      IsChain (· ≤ ·) (Set.range g) := by
    rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h => hne (congrArg g h)
    rcases lt_or_gt_of_ne hmn with hmn | hnm
    · exact Or.inl (h m n hmn)
    · exact Or.inr (h n m hnm)
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (α := α) (· ≤ ·) f
  · exact ⟨Set.range (f ∘ g), Set.infinite_range_of_injective (f.injective.comp g.injective),
      Or.inl (chainRange _ hg)⟩
  · obtain ⟨k, hk | hk⟩ := exists_increasing_or_nonincreasing_subseq (α := α) (· ≥ ·) (f ∘ g)
    · refine ⟨Set.range (f ∘ g ∘ k), Set.infinite_range_of_injective
        (f.injective.comp (g.injective.comp k.injective)), Or.inl ?_⟩
      rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩ hne
      rcases lt_or_gt_of_ne (show m ≠ n from fun h => hne (congrArg (f ∘ g ∘ k) h)) with h | h
      · exact Or.inr (hk m n h)
      · exact Or.inl (hk n m h)
    · refine ⟨Set.range (f ∘ g ∘ k), Set.infinite_range_of_injective
        (f.injective.comp (g.injective.comp k.injective)), Or.inr ?_⟩
      rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩ hne hab
      rcases lt_or_gt_of_ne (show m ≠ n from fun h => hne (congrArg (f ∘ g ∘ k) h)) with h | h
      · exact hg (k m) (k n) (k.strictMono h) hab
      · exact hk n m h hab
abbrev InfiniteChainOrAntichain := @exercise_14

theorem exercise_15 [PartialOrder α] (n : ℕ)
    (hw : ∀ A : Finset α, IsChain (· ≤ ·) (A : Set α) → A.card ≤ n)
    (hattain : ∃ A : Finset α, IsChain (· ≤ ·) (A : Set α) ∧ A.card = n) :
    (∃ c : α → Fin n, Function.Surjective c ∧
      ∀ i, IsAntichain (· ≤ ·) {a | c a = i}) ∧
    (∀ (m : ℕ) (d : α → Fin m),
      (∀ i, IsAntichain (· ≤ ·) {a | d a = i}) → n ≤ m) := by
  classical
  have hlen (p : LTSeries α) : p.length + 1 ≤ n := by
    let A := Finset.univ.image p
    have hchain : IsChain (· ≤ ·) (A : Set α) := by
      simpa [A] using p.monotone.isChain_range
    have h := hw A hchain
    simpa [A, Finset.card_image_of_injective _ p.strictMono.injective] using h
  have hh (a : α) : Order.height a ≤ (n - 1 : ℕ) := by
    apply Order.height_le_iff.mpr
    intro p _
    have hp : p.length ≤ n - 1 := by have := hlen p; omega
    exact_mod_cast hp
  have hfin (a : α) : Order.height a ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (hh a)
  have hpos (a : α) : 0 < n := by
    have := hlen (RelSeries.singleton _ a)
    have hn : 1 ≤ n := by simpa using this
    omega
  let c : α → Fin n := fun a => ⟨(Order.height a).toNat,
    lt_of_le_of_lt (ENat.toNat_le_of_le_coe (hh a)) (Nat.sub_lt (hpos a) (by decide))⟩
  have hc : ∀ i, IsAntichain (· ≤ ·) {a | c a = i} := by
    intro i a ha b hb hne hab
    have heq : Order.height a = Order.height b := by
      rw [← ENat.coe_toNat (hfin a), ← ENat.coe_toNat (hfin b)]
      exact_mod_cast congrArg Fin.val (ha.trans hb.symm)
    exact (Order.height_strictMono (lt_of_le_of_ne hab hne)
      (lt_top_iff_ne_top.mpr (hfin a))).ne heq
  obtain ⟨A, hA, hcard⟩ := hattain
  have inj (m : ℕ) (d : α → Fin m)
      (hd : ∀ i, IsAntichain (· ≤ ·) {a | d a = i}) :
      Function.Injective (fun a : A => d a.val) := by
    intro a b heq
    apply Subtype.ext
    by_contra hne
    rcases hA a.property b.property hne with hab | hba
    · exact hd (d a) rfl heq.symm hne hab
    · exact hd (d a) heq.symm rfl (Ne.symm hne) hba
  constructor
  · have hsur : Function.Surjective (fun a : A => c a.val) := by
      by_contra h
      have hlt := Fintype.card_lt_of_injective_not_surjective _ (inj n c hc) h
      simp [hcard] at hlt
    exact ⟨c, fun i => by obtain ⟨a, ha⟩ := hsur i; exact ⟨a.val, ha⟩, hc⟩
  · intro m d hd
    have h := Fintype.card_le_of_injective _ (inj m d hd)
    simpa [hcard] using h
abbrev FiniteHeightAntichainDecomposition := @exercise_15

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
