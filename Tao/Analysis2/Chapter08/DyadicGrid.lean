import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exercise 8.1.3, numerical part of the hint on PDF 185. At mesh
2⁻ᵏ use the greatest multiple below the argument and the cap 2ᵏ. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal

def grid (k : ℕ) : Finset ℝ :=
  (Finset.range (2^k * 2^k + 1)).image fun j : ℕ => (j:ℝ) / 2^k

theorem grid_iff {k : ℕ} {r : ℝ} :
    r ∈ grid k ↔ r ≤ 2^k ∧ ∃ j : ℕ, (j:ℝ) / 2^k = r := by
  rw [grid,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [Finset.mem_range,Nat.lt_succ_iff] at hj
    exact ⟨(div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr (by exact_mod_cast hj),j,rfl⟩
  · rintro ⟨hr,j,rfl⟩
    refine ⟨j,?_,rfl⟩
    rw [Finset.mem_range,Nat.lt_succ_iff]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^k)] at hr
    exact_mod_cast hr

theorem gridNonnegative {k : ℕ} {r : ℝ} (hr : r ∈ grid k) : 0 ≤ r := by
  obtain ⟨j,rfl⟩ := (grid_iff.mp hr).2
  positivity

theorem gridStep (k : ℕ) : grid k ⊆ grid (k+1) := by
  intro r hr
  obtain ⟨h,j,rfl⟩ := grid_iff.mp hr
  apply grid_iff.mpr
  refine ⟨h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)),2*j,?_⟩
  push_cast
  rw [pow_succ]
  field_simp

def candidates (k : ℕ) (t : ℝ≥0∞) :=
  (grid k).filter fun r => ENNReal.ofReal r ≤ t

theorem candidatesNonempty (k : ℕ) (t : ℝ≥0∞) : (candidates k t).Nonempty := by
  refine ⟨0,Finset.mem_filter.mpr ⟨grid_iff.mpr ⟨by positivity,0,by simp⟩,by simp⟩⟩

def dyadicApprox (k : ℕ) (t : ℝ≥0∞) : ℝ :=
  (candidates k t).max' (candidatesNonempty k t)

theorem dyadicBounds (k : ℕ) (t : ℝ≥0∞) :
    dyadicApprox k t ∈ grid k ∧ ENNReal.ofReal (dyadicApprox k t) ≤ t :=
  Finset.mem_filter.mp (Finset.max'_mem _ (candidatesNonempty k t))

theorem dyadicGreatest {k : ℕ} {t : ℝ≥0∞} {r : ℝ}
    (hr : r ∈ grid k) (ht : ENNReal.ofReal r ≤ t) : r ≤ dyadicApprox k t :=
  Finset.le_max' (candidates k t) _ (Finset.mem_filter.mpr ⟨hr,ht⟩)

theorem p185_l04 (k : ℕ) (t : ℝ≥0∞) :
    IsGreatest {r : ℝ | (∃ j : ℤ, (j:ℝ) / 2^k = r) ∧
      ENNReal.ofReal r ≤ t ∧ r ≤ 2^k} (dyadicApprox k t) := by
  obtain ⟨hr,ht⟩ := dyadicBounds k t
  obtain ⟨hb,j,hj⟩ := grid_iff.mp hr
  refine ⟨⟨⟨j,by simpa using hj⟩,ht,hb⟩,?_⟩
  rintro r ⟨⟨i,rfl⟩,hi,hle⟩
  rcases le_total i 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h)
      (by positivity)).trans (gridNonnegative hr)
  · exact dyadicGreatest (grid_iff.mpr ⟨hle,i.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg h]⟩) hi

abbrev GreatestCappedDyadic := p185_l04

theorem dyadicIncreasing (t : ℝ≥0∞) : Monotone (fun k => dyadicApprox k t) :=
  monotone_nat_of_le_succ fun k =>
    dyadicGreatest (gridStep k (dyadicBounds k t).1) (dyadicBounds k t).2

end

end Tao.Analysis2.Chapter08
