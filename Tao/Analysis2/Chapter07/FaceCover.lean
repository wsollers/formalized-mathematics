import Tao.Analysis2.Chapter07.GridBounds
import Mathlib.Tactic.FieldSimp

/-! PDF 168, the boundary step of Exercise 7.2.4. To cover a
coordinate face of the unit cube, use a single layer of cells
of side 1/(2q). Enlarge each to an open cube of side 1/q. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

variable {n q : ℕ}

def zeroFace (i : Fin n) := {x : Coordinates n | x ∈ Icc 0 1 ∧ x i = 0}

theorem faceClosed (i : Fin n) : IsClosed (zeroFace i) :=
  isClosed_Icc.inter (isClosed_eq (continuous_apply i) continuous_const)

def faceWidths (i : Fin n) (q : ℕ) (j : Fin n) : ℕ := if j = i then 1 else 2*q

theorem faceCard (i : Fin n) (q : ℕ) :
    Fintype.card (GridIndex (faceWidths i q)) * (2*q) = (2*q)^n := by
  rw [gridIndexCard,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have eq : (∏ j ∈ Finset.univ.erase i, faceWidths i q j) =
      ∏ _j ∈ Finset.univ.erase i, 2*q :=
    Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
  rw [eq,show faceWidths i q i = 1 by simp [faceWidths],one_mul,
    Finset.prod_erase_mul _ (fun _ => 2*q) (Finset.mem_univ i)]
  simp

theorem faceCover (i : Fin n) (hq : 0 < q) :
    ∃ t : GridIndex (faceWidths i q) → Coordinates n,
      zeroFace i ⊆ ⋃ j, translate (t j) (inside (cube n (reciprocalPositive hq))) := by
  let r := (q : ℝ)⁻¹
  have hr : 0 < r := reciprocalPositive hq
  have hh : 0 < r/2 := half_pos hr
  have hw (j : Fin n) : 0 < faceWidths i q j := by unfold faceWidths; split <;> omega
  have hs : zeroFace i ⊆ closedBox (grid (faceWidths i q) hh) := by
    intro x hx
    refine ⟨hx.1.1,fun j => ?_⟩
    change x j ≤ faceWidths i q j * (r / 2)
    by_cases he : j = i
    · rw [he,hx.2]
      exact mul_nonneg (Nat.cast_nonneg _) hh.le
    · have hu : x j ≤ 1 := hx.1.2 j
      rw [faceWidths,if_neg he]
      push_cast
      have ht : 2 * (q : ℝ) * (r/2) = 1 := by
        unfold r
        field_simp
      rwa [ht]
  refine ⟨fun j k => corner (r/2) j k - r/4,fun x hx => ?_⟩
  obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp (closedGridCover hw hh (hs hx))
  refine mem_iUnion.mpr ⟨j,(fun k => y k + r/4),?_,?_⟩
  · intro k
    have hb : 0 ≤ y k := hy.1 k
    have ht : y k ≤ r/2 := hy.2 k
    change 0 < y k + r/4 ∧ y k + r/4 < r
    constructor <;> linarith
  · funext k
    change (corner (r/2) j k - r/4) + (y k + r/4) = x k
    rw [← he]
    change _ = corner (r/2) j k + y k
    ring

theorem facePrice (i : Fin n) (hq : 0 < q) :
    (Fintype.card (GridIndex (faceWidths i q)) : ℝ≥0∞) * ((q : ℝ≥0∞)^n)⁻¹ ≤
    ENNReal.ofReal ((2:ℝ)^n / q) := by
  have ht : (Fintype.card (GridIndex (faceWidths i q)) : ℝ) * (2*q) = ((2:ℝ)*q)^n := by
    exact_mod_cast faceCard i q
  have h : (Fintype.card (GridIndex (faceWidths i q)) : ℝ) / (q:ℝ)^n ≤ (2:ℝ)^n / q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_pow,← ht]
    nlinarith [show 0 ≤ (Fintype.card (GridIndex (faceWidths i q)) : ℝ) * q from by positivity]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,div_eq_mul_inv] at he
  exact he

end

end Tao.Analysis2.Chapter07
