import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Hom.Instances

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u

theorem powerSubgroupsDescending (p : ℕ) (G : Type u) [AddCommGroup G] :
    Antitone (fun n : ℕ => ((p^n) • AddMonoidHom.id G).range) ∧
    ((∃ n : ℕ, ((p^n) • AddMonoidHom.id G).range = ⊥) ↔
      ∃ n : ℕ, ∀ x : G, (p^n) • x = 0) := by
  constructor
  · intro m n hmn x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨y,rfl⟩ := hx
    refine ⟨(p^k) • y,?_⟩
    change (p^m) • (p^k) • y = (p^(m+k)) • y
    rw [Nat.pow_add,mul_nsmul']
  · constructor
    · rintro ⟨n,hn⟩
      refine ⟨n,fun x => ?_⟩
      have hx : ((p^n) • AddMonoidHom.id G) x ∈ ((p^n) • AddMonoidHom.id G).range := ⟨x,rfl⟩
      rw [hn] at hx
      exact hx
    · rintro ⟨n,hn⟩
      refine ⟨n,le_antisymm ?_ bot_le⟩
      rintro x ⟨y,rfl⟩
      change (p^n) • y = 0
      exact hn y
abbrev PowerSubgroupsDescending := powerSubgroupsDescending
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
