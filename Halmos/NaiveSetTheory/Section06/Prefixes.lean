import Mathlib.Data.Set.Lattice
import Mathlib.Order.RelClasses

/-! Recovering orders from families of principal prefixes. -/
namespace Halmos.NaiveSetTheory.Section06

universe u
variable {α : Type u}

abbrev definition_P030L011 (a b c d : α) : Set (Set α) :=
  {{c}, {c, b}, {c, b, d}, {c, b, d, a}}
abbrev FourPointPrefixFamily := @definition_P030L011

theorem theorem_P030L029 (a b c d a' b' c' d' : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
    (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d')
    (h : FourPointPrefixFamily a b c d = FourPointPrefixFamily a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hc : c = c' := by
    have hm : ({c'} : Set α) ∈ FourPointPrefixFamily a b c d := by rw [h]; simp [FourPointPrefixFamily, definition_P030L011]
    have hall : ∀ S ∈ FourPointPrefixFamily a b c d, c ∈ S := by
      intro S hs
      simp only [FourPointPrefixFamily, definition_P030L011, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    exact Set.mem_singleton_iff.mp (hall _ hm)
  subst c'
  have hbmem : b' ∈ ({c, b} : Set α) := by
    have hm : ({c, b} : Set α) ∈ FourPointPrefixFamily a' b' c d' := by rw [← h]; simp [FourPointPrefixFamily, definition_P030L011]
    simp only [FourPointPrefixFamily, definition_P030L011, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · have he' := Set.ext_iff.mp he b
      simp [hbc] at he'
    · rw [he]; simp
    · rw [he]; simp
    · rw [he]; simp
  have hb : b = b' := by simpa [hbc', eq_comm] using hbmem
  subst b'
  have hdmem : d' ∈ ({c, b, d} : Set α) := by
    have hm : ({c, b, d} : Set α) ∈ FourPointPrefixFamily a' b c d' := by rw [← h]; simp [FourPointPrefixFamily, definition_P030L011]
    simp only [FourPointPrefixFamily, definition_P030L011, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · have he' := Set.ext_iff.mp he d
      simp [hcd.symm] at he'
    · have he' := Set.ext_iff.mp he d
      simp [hcd.symm, hbd.symm] at he'
    · rw [he]; simp
    · rw [he]; simp
  have hd : d = d' := by simpa [hcd', hbd', eq_comm] using hdmem
  subst d'
  have hamem : a' ∈ ({c, b, d, a} : Set α) := by
    have hm : ({c, b, d, a} : Set α) ∈ FourPointPrefixFamily a' b c d := by rw [← h]; simp [FourPointPrefixFamily, definition_P030L011]
    simp only [FourPointPrefixFamily, definition_P030L011, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · have he' := Set.ext_iff.mp he a
      simp [hac] at he'
    · have he' := Set.ext_iff.mp he a
      simp [hac, hab] at he'
    · have he' := Set.ext_iff.mp he a
      simp [hac, hab, had] at he'
    · rw [he]; simp
  have ha : a = a' := by simpa [hac', hab', had', eq_comm] using hamem
  exact ⟨ha, rfl, rfl, rfl⟩
abbrev FourPointOrderRecoveredFromPrefixes := @theorem_P030L029

theorem exercise_P031L014 (F : Set (Set α)) :
    (∃ r : α → α → Prop, IsLinearOrder α r ∧ F = Set.range (fun a => {b | r b a})) ↔
    (∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S) ∧ ⋃₀ F = Set.univ ∧
      ∃ P : α → F, Function.Bijective P ∧
        ∀ a, a ∈ (P a).val ∧ ∀ S ∈ F, a ∈ S → (P a).val ⊆ S := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    letI := hr
    let P : α → Set.range (fun a => {b | r b a}) := fun a => ⟨{b | r b a}, ⟨a, rfl⟩⟩
    refine ⟨?_, ?_, P, ⟨?_, ?_⟩, ?_⟩
    · rintro S ⟨a, rfl⟩ T ⟨b, rfl⟩
      rcases total_of r a b with h | h
      · exact Or.inl (fun _ hx => trans_of r hx h)
      · exact Or.inr (fun _ hx => trans_of r hx h)
    · apply Set.eq_univ_of_forall
      intro a
      exact ⟨{b | r b a}, ⟨a, rfl⟩, refl_of r a⟩
    · intro a b h
      have he : {x | r x a} = {x | r x b} := congrArg Subtype.val h
      exact antisymm_of r ((Set.ext_iff.mp he a).mp (refl_of r a))
        ((Set.ext_iff.mp he b).mpr (refl_of r b))
    · rintro ⟨S, a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    · intro a
      refine ⟨refl_of r a, ?_⟩
      rintro S ⟨b, rfl⟩ hab x hxa
      exact trans_of r hxa hab
  · rintro ⟨hchain, _hcover, P, hP, hleast⟩
    have hmem (a b : α) : a ∈ (P b).val ↔ (P a).val ⊆ (P b).val :=
      ⟨fun h => (hleast a).2 _ (P b).property h, fun h => h (hleast a).1⟩
    refine ⟨fun a b => (P a).val ⊆ (P b).val, ?_, ?_⟩
    · exact {
        refl := fun a => Set.Subset.refl _
        trans := fun _ _ _ h k => h.trans k
        antisymm := fun a b h k => hP.1 (Subtype.ext (h.antisymm k))
        total := fun a b => hchain _ (P a).property _ (P b).property }
    · ext S
      constructor
      · intro hS
        obtain ⟨a, ha⟩ := hP.2 ⟨S, hS⟩
        refine ⟨a, ?_⟩
        have he : (P a).val = S := congrArg Subtype.val ha
        rw [← he]
        exact Set.ext fun b => (hmem b a).symm
      · rintro ⟨a, rfl⟩
        change {b | (P b).val ⊆ (P a).val} ∈ F
        have he : {b | (P b).val ⊆ (P a).val} = (P a).val :=
          Set.ext fun b => (hmem b a).symm
        rw [he]
        exact (P a).property
abbrev CharacterizeOrderPrefixFamilies := @exercise_P031L014

end Halmos.NaiveSetTheory.Section06
