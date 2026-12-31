import Kinsey.TopologyOfSurfaces.Chapter06.Betti
import Kinsey.TopologyOfSurfaces.Chapter06.Examples

namespace Kinsey.TopologyOfSurfaces.Chapter06
open Chapter05

-- Compare at a common top degree, padding the shorter list by empty levels.
theorem p097_l16 :
    (∀ (I J : ℕ → Type) [∀ k, Fintype (I k)] [∀ k, Fintype (J k)] (n : ℕ)
      [IsEmpty (I (n+1))] [IsEmpty (J (n+1))]
      (D : ∀ k, Chain (I k) →ₗ[ℤ] Chain (I (k-1)))
      (B : ∀ k, Chain (J k) →ₗ[ℤ] Chain (J (k-1))),
      D 0 = 0 → B 0 = 0 → (∀ k x, D k (D (k+1) x) = 0) → (∀ k x, B k (B (k+1) x) = 0) →
      (∀ k ≤ n, Nonempty (Homology (D k) (D (k+1)) ≃ₗ[ℤ] Homology (B k) (B (k+1)))) →
      alternatingRanks n (fun k => Fintype.card (I k)) =
        alternatingRanks n (fun k => Fintype.card (J k))) ∧
    Classes [(0,3),(1,2),(1,0),(2,3)] ![0,0,0,0] ∧
    Classes [(0,2),(1,3),(1,0),(2,3)] ![0,0,0,0] ∧
    (squareCensus ![0,1,0,1] ![0,0,0,0]).chi = 0 ∧
    ¬ Nonempty (Homology (0 : ℤ →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] ℤ) ≃ₗ[ℤ]
      Homology (klein 0) (0 : Null →ₗ[ℤ] ℤ)) := by
  refine ⟨?_,figure_6_1.1,figure_6_1.2.1,figure_6_1.2.2.1,p142_l15⟩
  intro I J _ _ n _ _ D B d₀ b₀ dSq bSq iso
  rw [theorem_6_24 I n D d₀ dSq,theorem_6_24 J n B b₀ bSq]
  unfold alternatingRanks
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨e⟩ := iso k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  exact congrArg (fun r : ℕ => (-1 : ℤ)^k * (r : ℤ))
    (p148_l30 (D k) (D (k+1)) (B k) (B (k+1)) e)
abbrev HomologyRefinesEulerCharacteristic := p097_l16

end Kinsey.TopologyOfSurfaces.Chapter06
