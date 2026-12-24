import Tao.Analysis2.Chapter08.IteratedOperations

/-! PDF 200. Only nonzero level coefficients matter, so all
level sets retained in the finite sum lie inside the square.
The increasing dyadic approximants share the same support bound. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {N : ℕ} {s : Plane → ℝ} {f : Plane → ℝ≥0∞}

theorem p200_l24 (rev : Bool) (hs : SimpleOn univ s) (hn : ∀ p, 0 ≤ s p)
    (hb : ∀ p ∉ squareSet N, s p = 0) : Iterates rev (clamp s) := by
  let S := hs.2.toFinset.filter (fun a => a ≠ 0)
  have ha (a) (h : a ∈ S) : 0 ≤ a := by
    have hx : a ∈ s '' univ := hs.2.mem_toFinset.mp (Finset.mem_filter.mp h).1
    obtain ⟨p,_,rfl⟩ := hx
    exact hn p
  have hsub (a) (h : a ∈ S) : level univ s a ⊆ squareSet N := by
    intro p hp
    by_contra h'
    exact (Finset.mem_filter.mp h).2 (hp.2.symm.trans (hb p h'))
  let u (a : ℝ) (p : Plane) := ENNReal.ofReal a * indicatorValue (level univ s a) p
  have he : clamp s = fun p => ∑ a ∈ S, u a p := by
    funext p
    have h₁ (a) (h : a ∈ S) : 0 ≤ a * characteristic (level univ s a) p :=
      mul_nonneg (ha a h) (indicatorNonneg _ _)
    refine (congrArg ENNReal.ofReal (p183_l33 hs p (mem_univ _))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg h₁]
    refine Finset.sum_congr rfl fun a h => ?_
    rw [ENNReal.ofReal_mul (ha a h)]
    by_cases hp : p ∈ level univ s a <;> simp [u,characteristic,indicatorValue,hp]
  rw [he]
  exact Iterates.sum S fun a h =>
    (p200_l28 rev (measurableLevel hs.1 a) (hsub a h)).scale (ha a h)

abbrev FubiniBoundedSimple := @p200_l24

theorem p200_l18 (rev : Bool) (hf : NonnegativeMeasurable univ f)
    (hb : ∀ p ∉ squareSet N, f p = 0) : Iterates rev f := by
  obtain ⟨s,hs,h⟩ := lemma_8_1_5 hf
  have hn (k) (p) := (h p (mem_univ _)).1 k
  have hsub (k) (p) (hp : p ∉ squareSet N) : s k p = 0 := by
    have he := (h p (mem_univ _)).2.2.1 k
    rw [hb p hp] at he
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm he bot_le)) (hn k p)
  have hi (k) := p200_l24 rev (hs k) (hn k) (hsub k)
  have he : (fun p => ⨆ k, clamp (s k) p) = f :=
    funext fun p => (h p (mem_univ _)).2.2.2.1
  exact he ▸ p200_l15 hi (fun p _ _ hle =>
    ENNReal.ofReal_le_ofReal ((h p (mem_univ _)).2.1 hle))

abbrev FubiniBoundedSupport := @p200_l18

end

end Tao.Analysis2.Chapter08
