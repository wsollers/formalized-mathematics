import Tao.Analysis2.Chapter08.NonnegativeProperties
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exercise 8.2.8, PDF 191. The exceptional sets use the
threshold 1/(ε 2ⁿ). The geometric estimate on their union
will also be used for the uniform-convergence exercise. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {n : ℕ} {ε : ℝ}

theorem geometricUnion {A : ℕ → Set (Coordinates n)} (he : 0 < ε)
    (h : ∀ k, outer (A k) ≤ ENNReal.ofReal (ε / 2^(k+1))) :
    outer (⋃ k, A k) ≤ ENNReal.ofReal ε := by
  refine (lemma_7_2_5_x A).trans ((ENNReal.tsum_le_tsum h).trans_eq ?_)
  have hv (k : ℕ) : ε / 2^(k+1) = ε / 2 / 2^k := by rw [pow_succ]; field_simp
  simp_rw [hv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_two' ε),
    tsum_geometric_two']

def threshold (ε : ℝ) (k : ℕ) := 1 / (ε * 2^(k+1))

theorem p191_l56 {f : ℕ → Coordinates 1 → ℝ} (hm : ∀ k, MeasurableOnDomain univ (f k))
    (hi : ∀ k, nonnegativeIntegral univ (fun x => ENNReal.ofReal (f k x)) ≤
      ENNReal.ofReal (1 / 4^(k+1))) (he : 0 < ε) (k : ℕ) :
    outer {x | threshold ε k < f k x} ≤ ENNReal.ofReal (ε / 2^(k+1)) := by
  let E := {x | threshold ε k < f k x}
  have hE : Lebesgue E := by
    have h := hm k (Ioi (threshold ε k)) isOpen_Ioi
    rw [univ_inter] at h
    exact h
  have ht : 0 < threshold ε k := by unfold threshold; positivity
  have hb := levelBound p171_l33.2 hE (subset_univ _) ht.le
    (f := fun x => ENNReal.ofReal (f k x)) (fun _ hx => ENNReal.ofReal_le_ofReal (le_of_lt hx))
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul ht.le]
  have heq : threshold ε k * (ε / 2^(k+1)) = 1 / 4^(k+1) := by
    unfold threshold
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    field_simp
  rw [heq]
  exact hb.trans (hi k)

abbrev GeometricSuperlevelBound := @p191_l56

theorem exercise_8_2_8 {f : ℕ → Coordinates 1 → ℝ} (hm : ∀ k, MeasurableOnDomain univ (f k))
    (hn : ∀ k x, 0 ≤ f k x) (hi : ∀ k, nonnegativeIntegral univ
      (fun x => ENNReal.ofReal (f k x)) ≤ ENNReal.ofReal (1 / 4^(k+1))) (he : 0 < ε) :
    ∃ E : Set (Coordinates 1), Lebesgue E ∧ outer E ≤ ENNReal.ofReal ε ∧
      ∀ x ∉ E, Tendsto (fun k => f k x) atTop (𝓝 0) := by
  let A (k : ℕ) := {x | threshold ε k < f k x}
  have h (k) : Lebesgue (A k) := by
    have ht := hm k (Ioi (threshold ε k)) isOpen_Ioi
    rwa [univ_inter] at ht
  refine ⟨⋃ k, A k,(lemma_7_4_9 h).1,geometricUnion he (p191_l56 hm hi he),?_⟩
  intro x hx
  have ht : Tendsto (threshold ε) atTop (𝓝 0) := by
    refine (summable_geometric_two' (1 / ε)).tendsto_atTop_zero.congr' (.of_forall ?_)
    intro k
    unfold threshold
    rw [pow_succ]
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => hn k x) (fun k => le_of_not_gt fun h => hx (mem_iUnion.mpr ⟨k,h⟩))

abbrev GeometricIntegralDecay := @exercise_8_2_8

end

end Tao.Analysis2.Chapter08
