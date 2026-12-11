import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fintype.Order
import Mathlib.Order.WellFounded

/-! # Section 1.3: Chain partitions from Hall and Rado -/
noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

/-- Hall's theorem gives injective successors or one of n terminal labels.
Their paths to terminal labels are chains. -/
theorem finiteChainColoring [PartialOrder α] [Fintype α] (n : ℕ)
    (hw : ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ n) :
    ∃ c : α → Fin n, ∀ i, IsChain (· ≤ ·) {a | c a = i} := by
  classical
  let R : α → α ⊕ Fin n → Prop := fun a b =>
    match b with
    | Sum.inl b => a < b
    | Sum.inr _ => True
  have hall : ∀ A : Finset α, A.card ≤ (Finset.univ.filter fun b => ∃ a ∈ A, R a b).card := by
    intro A
    by_cases hA : A.Nonempty
    · let U : Finset α := Finset.univ.filter fun b => ∃ a ∈ A, a < b
      have hant : IsAntichain (· ≤ ·) ((A \ U : Finset α) : Set α) := by
        intro a ha b hb hab hle
        have haA := (Finset.mem_sdiff.mp ha).1
        have hbU := (Finset.mem_sdiff.mp hb).2
        exact hbU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haA, lt_of_le_of_ne hle hab⟩)
      have hnbr : (Finset.univ.filter fun b => ∃ a ∈ A, R a b) = U.disjSum Finset.univ := by
        ext b
        cases b <;> simp [R, U]
        exact hA
      rw [hnbr, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
      have hcard := Finset.card_le_card (Finset.inter_subset_right : A ∩ U ⊆ U)
      have hsplit := Finset.card_sdiff_add_card_inter A U
      have hbound := hw (A \ U) hant
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  obtain ⟨f, hf, hfR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  let E : (α ⊕ Fin n) → (α ⊕ Fin n) → Prop := fun a b => ∃ x, a = Sum.inl x ∧ f x = b
  have unique : Relator.RightUnique (Function.swap E) := by
    rintro a b d ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact congrArg Sum.inl (hf (hx.trans hy.symm))
  have reach : ∀ x : α, ∃ i : Fin n, Relation.ReflTransGen E (Sum.inl x) (Sum.inr i) := by
    intro x
    induction x using (wellFounded_gt (α := α)).induction with
    | h x ih =>
      cases hfx : f x with
      | inl y =>
        have hxy : x < y := by simpa [R, hfx] using hfR x
        obtain ⟨i, hi⟩ := ih y hxy
        exact ⟨i, hi.head ⟨x, rfl, hfx⟩⟩
      | inr i => exact ⟨i, Relation.ReflTransGen.single ⟨x, rfl, hfx⟩⟩
  choose c hc using reach
  let v : α ⊕ Fin n → WithTop α := Sum.elim (fun x => ↑x) (fun _ => ⊤)
  have path_le : ∀ {a b}, Relation.ReflTransGen E a b → v a ≤ v b := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | @tail b d h hbd ih =>
      rcases hbd with ⟨x, rfl, rfl⟩
      apply ih.trans
      cases hfx : f x with
      | inl y =>
        have hxy : x < y := by simpa [R, hfx] using hfR x
        exact WithTop.coe_le_coe.mpr hxy.le
      | inr i => exact le_top
  refine ⟨c, ?_⟩
  intro i a ha b hb _
  have hca : Relation.ReflTransGen E (Sum.inl a) (Sum.inr i) := by simpa only [show c a = i from ha] using hc a
  have hcb : Relation.ReflTransGen E (Sum.inl b) (Sum.inr i) := by simpa only [show c b = i from hb] using hc b
  rcases Relation.ReflTransGen.total_of_right_unique unique
    (Relation.reflTransGen_swap.mpr hca) (Relation.reflTransGen_swap.mpr hcb) with hab | hba
  · exact Or.inr (WithTop.coe_le_coe.mp (path_le (Relation.reflTransGen_swap.mp hab)))
  · exact Or.inl (WithTop.coe_le_coe.mp (path_le (Relation.reflTransGen_swap.mp hba)))

abbrev FiniteChainColoring := @finiteChainColoring

theorem infiniteFiniteWidthChainDecomposition [PartialOrder α] (n : ℕ)
    (hw : ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ n) :
    ∃ c : α → Fin n, ∀ i, IsChain (· ≤ ·) {a | c a = i} := by
  classical
  have localColor (s : Finset α) :
      ∃ c : s → Fin n, ∀ i, IsChain (· ≤ ·) {a | c a = i} := by
    apply finiteChainColoring n
    intro A hA
    let e : s ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : IsAntichain (· ≤ ·) ((A.map e : Finset α) : Set α) := by
      intro a ha b hb hne hab
      obtain ⟨aa, haa, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨bb, hbb, rfl⟩ := Finset.mem_map.mp hb
      exact hA haa hbb (fun h => hne (congrArg e h)) hab
    simpa using hw (A.map e) hmap
  choose f hf using localColor
  obtain ⟨c, hc⟩ := Finset.rado_selection_subtype (β := fun _ : α => Fin n) f
  refine ⟨c, ?_⟩
  intro i a ha b hb hne
  obtain ⟨t, ht, he⟩ := hc {a, b}
  have hat : a ∈ t := ht (by simp)
  have hbt : b ∈ t := ht (by simp)
  have hea : f t ⟨a, hat⟩ = i := (he ⟨a, by simp⟩).symm.trans ha
  have heb : f t ⟨b, hbt⟩ = i := (he ⟨b, by simp⟩).symm.trans hb
  exact hf t i hea heb (fun h => hne (congrArg Subtype.val h))
abbrev InfiniteFiniteWidthChainDecomposition := @infiniteFiniteWidthChainDecomposition

/-- Attaining width n forces all n chains of the partition to be nonempty. -/
theorem exercise_16 [PartialOrder α] [Fintype α] (n : ℕ)
    (hw : ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ n)
    (hattain : ∃ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) ∧ A.card = n) :
    ∃ c : α → Fin n, Function.Surjective c ∧
      ∀ i, IsChain (· ≤ ·) {a | c a = i} := by
  classical
  obtain ⟨c, hc⟩ := finiteChainColoring n hw
  obtain ⟨A, hA, hcard⟩ := hattain
  have hinj : Function.Injective (fun a : A => c a.val) := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    rcases hc (c a) (show c a = c a from rfl) hab.symm hne with h | h
    · exact hA a.property b.property hne h
    · exact hA b.property a.property (Ne.symm hne) h
  have hsur : Function.Surjective (fun a : A => c a.val) := by
    by_contra h
    have hlt := Fintype.card_lt_of_injective_not_surjective _ hinj h
    simp [hcard] at hlt
  exact ⟨c, fun i => by obtain ⟨a, ha⟩ := hsur i; exact ⟨a.val, ha⟩, hc⟩
abbrev FiniteWidthChainDecomposition := @exercise_16

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
