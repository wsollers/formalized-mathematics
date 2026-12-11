import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u

/-- Every subgroup of a free abelian group is free, with no rank restriction. -/
theorem subgroupOfFreeAbelianIsFree (G : Type u) [AddCommGroup G]
    [Module.Free ℤ G] (H : AddSubgroup G) : Module.Free ℤ H := by
  classical
  let b := Module.Free.chooseBasis ℤ G
  let ι := Module.Free.ChooseBasisIndex ℤ G
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  letI : WellFoundedLT ι := WellOrderingRel.isWellOrder.toIsWellFounded
  let f : H →ₗ[ℤ] (ι →₀ ℤ) := b.repr.toLinearMap.comp H.toIntSubmodule.subtype
  have hf : Function.Injective f := b.repr.injective.comp Subtype.val_injective
  let V (i : ι) : Submodule ℤ H := ⨅ j, ⨅ (_ : i < j), (Finsupp.lapply j ∘ₗ f).ker
  have hV (i : ι) (x : H) : x ∈ V i ↔ ∀ j, i < j → f x j = 0 := by
    simp [V]
  let g (i : ι) : V i →ₗ[ℤ] ℤ := (Finsupp.lapply i ∘ₗ f).comp (V i).subtype
  let a (i : ι) : ℤ := Submodule.IsPrincipal.generator (LinearMap.range (g i))
  have hv (i : ι) : ∃ x : H, (∀ j, i < j → f x j = 0) ∧ f x i = a i := by
    obtain ⟨x,hx⟩ := Submodule.IsPrincipal.generator_mem (LinearMap.range (g i))
    exact ⟨x, (hV i x).mp x.property, hx⟩
  choose v hv hvdiag using hv
  let J := {i : ι // a i ≠ 0}
  let w : J → H := fun i => v i
  have hind : LinearIndependent ℤ w := by
    rw [linearIndependent_iff]
    intro c hc
    by_contra hcz
    have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcz
    let k := c.support.max' hs
    have hk : k ∈ c.support := Finset.max'_mem _ _
    have hcoeff : c k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have he := congrArg (fun x : H => f x k.val) hc
    have hsum : f (Finsupp.linearCombination ℤ w c) k.val = c k * a k.val := by
      rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      change (∑ j ∈ c.support, c j * f (w j) k.val) = _
      rw [Finset.sum_eq_single k]
      · rw [hvdiag]
      · intro j hj hjk
        have hjlt : j < k := lt_of_le_of_ne (Finset.le_max' _ _ hj) hjk
        rw [hv j.val k.val hjlt, mul_zero]
      · exact fun h => (h hk).elim
    rw [hsum, map_zero, Finsupp.zero_apply] at he
    exact (mul_ne_zero hcoeff k.property) he
  let S := Submodule.span ℤ (Set.range w)
  have hspan : ∀ i : ι, ∀ x : H, (∀ j, i < j → f x j = 0) → x ∈ S := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx
      have hxi : f x i ∈ LinearMap.range (g i) := ⟨⟨x,(hV i x).mpr hx⟩,rfl⟩
      obtain ⟨z,hz⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator
        (LinearMap.range (g i))).mp hxi
      have hrem : ∀ j, i ≤ j → f (x - z • v i) j = 0 := by
        intro j hj
        rcases hj.eq_or_lt with rfl | hij
        · simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
            smul_eq_mul, hvdiag]
          exact sub_eq_zero.mpr hz
        · simp [hx j hij, hv i j hij]
      have hsmall : x - z • v i ∈ S := by
        by_cases he : f (x - z • v i) = 0
        · have hz' : x - z • v i = 0 := hf (he.trans (map_zero f).symm)
          rw [hz']; exact S.zero_mem
        · have hne := Finsupp.support_nonempty_iff.mpr he
          let k := (f (x - z • v i)).support.max' hne
          have hk : k ∈ (f (x - z • v i)).support := Finset.max'_mem _ _
          have hki : k < i := by
            by_contra hn
            exact Finsupp.mem_support_iff.mp hk (hrem k (le_of_not_gt hn))
          apply ih k hki
          intro j hj
          apply Finsupp.notMem_support_iff.mp
          intro hjmem
          exact (not_le_of_gt hj) (Finset.le_max' _ _ hjmem)
      have hvS : z • v i ∈ S := by
        by_cases ha : a i = 0
        · have hvzero : v i ∈ S := by
            by_cases he : f (v i) = 0
            · have he' : v i = 0 := hf (he.trans (map_zero f).symm)
              rw [he']; exact S.zero_mem
            · have hne := Finsupp.support_nonempty_iff.mpr he
              let k := (f (v i)).support.max' hne
              have hk : k ∈ (f (v i)).support := Finset.max'_mem _ _
              have hki : k < i := by
                by_contra hn
                rcases (le_of_not_gt hn).eq_or_lt with heq | hlt
                · exact Finsupp.mem_support_iff.mp hk (heq ▸ (hvdiag i).trans ha)
                · exact Finsupp.mem_support_iff.mp hk (hv i k hlt)
              apply ih k hki
              intro j hj
              apply Finsupp.notMem_support_iff.mp
              intro hjmem
              exact (not_le_of_gt hj) (Finset.le_max' _ _ hjmem)
          exact S.smul_mem z hvzero
        · exact S.smul_mem z (Submodule.subset_span ⟨⟨i,ha⟩,rfl⟩)
      simpa only [sub_add_cancel] using S.add_mem hsmall hvS
  have htop : S = ⊤ := by
    apply top_unique
    intro x _
    by_cases he : f x = 0
    · have hx : x = 0 := hf (he.trans (map_zero f).symm)
      rw [hx]; exact S.zero_mem
    · have hne := Finsupp.support_nonempty_iff.mpr he
      let i := (f x).support.max' hne
      apply hspan i x
      intro j hj
      apply Finsupp.notMem_support_iff.mp
      intro hjmem
      exact (not_le_of_gt hj) (Finset.le_max' _ _ hjmem)
  exact Module.Free.of_basis (Module.Basis.mk hind (by rw [← htop]))
abbrev SubgroupOfFreeAbelianIsFree := subgroupOfFreeAbelianIsFree
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
