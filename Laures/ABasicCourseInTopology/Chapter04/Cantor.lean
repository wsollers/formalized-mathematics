import Laures.ABasicCourseInTopology.Chapter04.Digits
import Mathlib.Topology.Instances.CantorSet

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Chapter02

def p075_l28 := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
  ∀ n : ℕ, Int.fract (3 ^ n * x) ∉ Ioo (1/3) (2/3)}
abbrev TernaryAvoidance := p075_l28

private theorem splitThird {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : Int.fract x ∉ Ioo (1/3) (2/3)) : x ≤ 1/3 ∨ 2/3 ≤ x := by
  by_contra! h'
  rw [Int.fract_eq_self.mpr ⟨hx.1, by linarith [h'.2]⟩] at h
  exact h h'

private theorem shiftThird (x : ℝ) (n : ℕ) :
    Int.fract (3 ^ n * (3*x - 2)) = Int.fract (3 ^ (n+1) * x) := by
  apply Int.fract_eq_fract.mpr
  exact ⟨-(3^n*2 : ℤ), by push_cast; ring⟩

private theorem avoid_pre (n : ℕ) : p075_l28 ⊆ preCantorSet n := by
  induction n with
  | zero => exact fun _ h => h.1
  | succ n ih =>
    rintro x ⟨hx, h⟩
    rw [preCantorSet_succ]
    rcases splitThird hx (by simpa using h 0) with hl | hr
    · refine Or.inl ⟨3*x, ih ⟨⟨by linarith [hx.1], by linarith⟩, ?_⟩, by ring⟩
      intro m
      rw [← mul_assoc, ← pow_succ]
      exact h _
    · refine Or.inr ⟨3*x-2, ih ⟨⟨by linarith, by linarith [hx.2]⟩, ?_⟩, by ring⟩
      intro m
      rw [shiftThird]
      exact h _

private theorem cantor_avoid (n : ℕ) (x : ℝ) (hx : x ∈ cantorSet) :
    Int.fract (3 ^ n * x) ∉ Ioo (1/3) (2/3) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_mul]
    have hi := cantorSet_subset_unitInterval hx
    rcases hi.2.eq_or_lt with rfl | hl
    · norm_num [Int.fract]
    rw [Int.fract_eq_self.mpr ⟨hi.1, hl⟩]
    rw [cantorSet_eq_union_halves] at hx
    rintro ⟨h1,h2⟩
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · linarith [(cantorSet_subset_unitInterval hy).2]
    · linarith [(cantorSet_subset_unitInterval hy).1]
  | succ n ih =>
    have h := ih _ (cantorStep_mem_cantorSet hx)
    unfold cantorStep at h
    split at h
    · rwa [← mul_assoc, ← pow_succ] at h
    · rwa [shiftThird] at h

theorem p075_l29 : p075_l28 = cantorSet := by
  exact Subset.antisymm (subset_iInter avoid_pre)
    (fun x hx => ⟨cantorSet_subset_unitInterval hx, fun n => cantor_avoid n x hx⟩)
abbrev TernaryAvoidanceCriterion := p075_l29

theorem exercise_4_2_77_compact : IsCompact p075_l28 := p075_l29.symm ▸ isCompact_cantorSet
abbrev CompactTernarySet := exercise_4_2_77_compact

def exercise_4_2_77_product : ↥p075_l28 ≃ₜ (ℕ → ↥(UnitSphere 0)) :=
  (Homeomorph.setCongr p075_l29).trans
    (cantorSetHomeomorphNatToBool.trans (Homeomorph.piCongrRight fun _ => twoPoles))
abbrev TernarySetAsProduct := exercise_4_2_77_product

end Laures.ABasicCourseInTopology.Chapter04
