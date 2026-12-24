import Tao.Analysis2.Chapter08.DyadicGrid
import Mathlib.Topology.Order.MonotoneConvergence

/-! Density of the capped dyadic grid. An argument between two
finite levels suffices even when the target is infinite. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Filter Topology
open scoped ENNReal NNReal

theorem existsDyadicBetween {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ k : ℕ, ∃ r ∈ grid (k+1), a < r ∧ r ≤ b := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max b (1 / (b-a))) (by norm_num : (1:ℝ) < 2)
  let D : ℝ := 2^(k+1)
  have hd : 0 < D := by unfold D; positivity
  have hd' : max b (1 / (b-a)) < D :=
    hk.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  have hd₁ : b < D := (max_lt_iff.mp hd').1
  have hd₂ := (div_lt_iff₀ (sub_pos.mpr hab)).mp (max_lt_iff.mp hd').2
  let j := ⌊a * D⌋₊ + 1
  have hj : a < (j:ℝ) / D := by
    rw [lt_div_iff₀ hd]
    simpa [j] using Nat.lt_floor_add_one (a * D)
  have hj' : (j:ℝ) / D ≤ b := by
    rw [div_le_iff₀ hd]
    unfold j
    push_cast
    nlinarith [Nat.floor_le (mul_nonneg ha hd.le)]
  exact ⟨k,_,grid_iff.mpr ⟨hj'.trans hd₁.le,j,rfl⟩,hj,hj'⟩

theorem dyadicSup (t : ℝ≥0∞) :
    (⨆ k : ℕ, ENNReal.ofReal (dyadicApprox (k+1) t)) = t := by
  refine le_antisymm (iSup_le fun k => (dyadicBounds _ t).2) (le_of_not_gt ?_)
  intro h
  obtain ⟨a,ha,hat⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨b,hb,hbt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hat
  obtain ⟨k,r,hr,har,hrb⟩ := existsDyadicBetween a.property
    (show (a:ℝ) < b by exact_mod_cast hb)
  have ht : ENNReal.ofReal r ≤ t :=
    (ENNReal.ofReal_le_ofReal hrb).trans (by simpa using hbt.le)
  have ha' : (a:ℝ≥0∞) < ENNReal.ofReal r := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg a.property).mpr har
  exact ha.not_ge ((ha'.le.trans (ENNReal.ofReal_le_ofReal
    (dyadicGreatest hr ht))).trans (le_iSup (fun j => ENNReal.ofReal
      (dyadicApprox (j+1) t)) k))

theorem p185_l07 (t : ℝ≥0∞) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (dyadicApprox (k+1) t)) atTop (𝓝 t) := by
  have hm : Monotone (fun k : ℕ => ENNReal.ofReal (dyadicApprox (k+1) t)) :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (dyadicIncreasing t (Nat.succ_le_succ h))
  simpa only [dyadicSup t] using tendsto_atTop_iSup hm

abbrev DyadicConvergence := p185_l07

end

end Tao.Analysis2.Chapter08
