import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.ChainCoverInductionTools

/-! Exercise 16, printed 14 (PDF 28): finite Dilworth decomposition.
Strong induction on the size of an exhaustive list gives a cover with as many
chains as the width. The earlier lower bound proves minimality.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u

theorem finiteChainCoverBoundAux (N : Nat) :
    ∀ (α : Type u) (P : PartialOrderData α) (xs : List α), xs.length = N →
      (∀ x, x ∈ xs) → ∀ n, (∀ ys, antichainList P ys → ys.length ≤ n) →
      ∃ C : Fin n → SetOf α, chainCover P C := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro α P xs hlen hall n hwidth
    have hproperCover : ∀ S : SetOf α, (∃ x, ¬ S x) → ∀ k,
        (∀ ys : List {x : α // S x}, antichainList (inducedPartialOrder P S) ys → ys.length ≤ k) →
        ∃ C : Fin k → SetOf {x : α // S x}, chainCover (inducedPartialOrder P S) C := by
      intro S hp k hbound
      have hshort : (subtypeEnumeration S xs).length < N := by
        rw [← hlen]
        obtain ⟨x, hx⟩ := hp
        exact subtypeEnumerationShorter S xs ⟨x, hall x, hx⟩
      exact ih _ hshort _ (inducedPartialOrder P S) (subtypeEnumeration S xs) rfl
        (fun x => (subtypeEnumerationMem S xs x).mpr (hall x.val)) k hbound
    by_cases hinh : Nonempty α
    · obtain ⟨a⟩ := hinh
      obtain ⟨m, ⟨zs, hzs, hzlen⟩, hmax⟩ := maximumFiniteAntichain P xs hall
      have hmn : m ≤ n := hzlen ▸ hwidth zs hzs
      have hmpos : 0 < m := by
        have h := hmax [a] (by simp [antichainList])
        simp only [List.length_singleton] at h
        omega
      have hex : ∃ C : Fin m → SetOf α, chainCover P C := by
        by_cases hsplit : ∃ ws : List α, antichainList P ws ∧ ws.length = m ∧
            (∃ x, ¬ antichainLowerHull P (fun a => a ∈ ws) x) ∧
            (∃ x, ¬ antichainUpperHull P (fun a => a ∈ ws) x)
        · obtain ⟨ws, hws, hwlen, hpL, hpU⟩ := hsplit
          have hL := hproperCover (antichainLowerHull P (fun a => a ∈ ws)) hpL ws.length
            (by
              intro ys hy
              have h := hmax (ys.map Subtype.val) (subtypeAntichainMap P _ ys hy)
              simp only [List.length_map] at h
              omega)
          have hU := hproperCover (antichainUpperHull P (fun a => a ∈ ws)) hpU ws.length
            (by
              intro ys hy
              have h := hmax (ys.map Subtype.val) (subtypeAntichainMap P _ ys hy)
              simp only [List.length_map] at h
              omega)
          have hc := combineHullSubtypeCovers P ws hws
            (fun ys hy => by have h := hmax ys hy; omega) hL hU
          exact Eq.mp (congrArg (fun k => ∃ C : Fin k → SetOf α, chainCover P C) hwlen) hc
        · have hboundary : ∀ ws, antichainList P ws → ws.length = m →
              (∀ x, antichainLowerHull P (fun a => a ∈ ws) x) ∨
              (∀ x, antichainUpperHull P (fun a => a ∈ ws) x) := by
            intro ws hw he
            by_cases hL : ∀ x, antichainLowerHull P (fun a => a ∈ ws) x
            · exact Or.inl hL
            · by_cases hU : ∀ x, antichainUpperHull P (fun a => a ∈ ws) x
              · exact Or.inr hU
              · exact False.elim (hsplit ⟨ws, hw, he, Classical.not_forall.mp hL,
                  Classical.not_forall.mp hU⟩)
          obtain ⟨b, t, hb, ht, hbt⟩ := finiteComparableEndpoints P xs hall a
          let S : SetOf α := fun x => x = b ∨ x = t
          have hS : subchain P S := by
            intro x y
            change P.le x.val y.val ∨ P.le y.val x.val
            rcases x.property with hx | hx <;> rcases y.property with hy | hy
            · rw [hx, hy]; exact Or.inl (P.refl b)
            · rw [hx, hy]; exact Or.inl hbt
            · rw [hx, hy]; exact Or.inr hbt
            · rw [hx, hy]; exact Or.inl (P.refl t)
          obtain ⟨C, hC⟩ := hproperCover (fun x => ¬ S x) ⟨b, by simp [S]⟩ (m - 1)
            (by
              intro ys hy
              have h := boundaryAntichainRemoval P m hmax hboundary b t hb ht ys hy
              omega)
          have hc := appendComplementChain P S hS C hC
          have he : m - 1 + 1 = m := by omega
          exact Eq.mp (congrArg (fun k => ∃ C : Fin k → SetOf α, chainCover P C) he) hc
      obtain ⟨C, hC⟩ := hex
      exact padChainCover P hmn C hC
    · have hempty : ∀ x : α, False := fun x => hinh ⟨x⟩
      refine ⟨fun _ _ => False, ?_, ?_⟩
      · intro i x y
        exact False.elim (hempty x.val)
      · intro x
        exact False.elim (hempty x)

theorem finiteChainCoverBound {α : Type u} (P : PartialOrderData α)
    (xs : List α) (hall : ∀ x, x ∈ xs) (n : Nat)
    (hwidth : ∀ ys, antichainList P ys → ys.length ≤ n) :
    ∃ C : Fin n → SetOf α, chainCover P C :=
  finiteChainCoverBoundAux xs.length α P xs rfl hall n hwidth

theorem exercise_16 {α : Type u} (P : PartialOrderData α)
    (xs : List α) (hall : ∀ x, x ∈ xs) (n : Nat)
    (hwidth : ∀ ys, antichainList P ys → ys.length ≤ n)
    (hattain : ∃ ys, antichainList P ys ∧ ys.length = n) :
    (∃ C : Fin n → SetOf α, chainCover P C ∧
      ∀ i j x, C i x → C j x → i = j) ∧
    (∀ m, ∀ D : Fin m → SetOf α, chainCover P D → n ≤ m) := by
  obtain ⟨C, hC⟩ := finiteChainCoverBound P xs hall n hwidth
  obtain ⟨D, hD, _, hdisjoint⟩ := chainCoverDisjointRefinement P C hC
  refine ⟨⟨D, hD, hdisjoint⟩, ?_⟩
  intro m E hE
  obtain ⟨ys, hy, he⟩ := hattain
  rw [← he]
  exact chainCoverAntichainBound P E hE ys hy
abbrev FiniteWidthChainDecomposition := @exercise_16

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
