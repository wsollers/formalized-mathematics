import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exercises A.2.9–11. First construct the inverse branches, then classify the full maps. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

open Set Real

private theorem inverseBranch {f g : ℝ → ℝ} {A B : Set ℝ}
    (hf : MapsTo f A B) (hg : MapsTo g B A) (h : InvOn g f A B) :
    BijOn f A B ∧ InvOn g f A B := by
  exact ⟨h.bijOn hf hg, h⟩

theorem exercise_A_2_11_a :
    BijOn id (Icc (0 : ℝ) 1) (Icc 0 1) ∧ InvOn id id (Icc (0 : ℝ) 1) (Icc 0 1) := by
  exact ⟨Set.bijOn_id _, Set.invOn_id _⟩
abbrev InverseOfIdentity := exercise_A_2_11_a

theorem exercise_A_2_11_b :
    BijOn (fun x : ℝ => x ^ 2) (Icc 0 1) (Icc 0 1) ∧
    InvOn Real.sqrt (fun x : ℝ => x ^ 2) (Icc 0 1) (Icc 0 1) := by
  apply inverseBranch
  · exact fun x hx => ⟨sq_nonneg x, pow_le_one₀ hx.1 hx.2⟩
  · exact fun y hy => ⟨Real.sqrt_nonneg y, Real.sqrt_le_one.mpr hy.2⟩
  · exact ⟨fun _ hx => Real.sqrt_sq hx.1, fun _ hy => Real.sq_sqrt hy.1⟩
abbrev InverseOfSquare := exercise_A_2_11_b

theorem exercise_A_2_11_c :
    BijOn (fun x : ℝ => x ^ 3) (Icc 0 1) (Icc 0 1) ∧
    InvOn (fun y : ℝ => y ^ ((3 : ℝ)⁻¹)) (fun x : ℝ => x ^ 3) (Icc 0 1) (Icc 0 1) := by
  apply inverseBranch
  · exact fun _ hx => ⟨pow_nonneg hx.1 3, pow_le_one₀ hx.1 hx.2⟩
  · exact fun _ hy =>
      ⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_one hy.1 hy.2 (by norm_num)⟩
  · constructor
    · intro x hx
      simpa using Real.pow_rpow_inv_natCast hx.1 (show (3 : ℕ) ≠ 0 by decide)
    · intro y hy
      simpa using Real.rpow_inv_natCast_pow hy.1 (show (3 : ℕ) ≠ 0 by decide)
abbrev InverseOfCube := exercise_A_2_11_c

theorem exercise_A_2_11_d :
    BijOn (fun x : ℝ => 2 * |x - 1 / 2|) (Icc (1 / 2) 1) (Icc 0 1) ∧
    InvOn (fun y : ℝ => (y + 1) / 2) (fun x : ℝ => 2 * |x - 1 / 2|)
      (Icc (1 / 2) 1) (Icc 0 1) := by
  apply inverseBranch
  · rintro x ⟨hl, hu⟩
    change 2 * |x - 1 / 2| ∈ Icc (0 : ℝ) 1
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    constructor <;> linarith
  · rintro y ⟨hl, hu⟩
    change (y + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1
    constructor <;> linarith
  · constructor
    · intro x hx
      change (2 * |x - 1 / 2| + 1) / 2 = x
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith
    · intro y hy
      change 2 * |(y + 1) / 2 - 1 / 2| = y
      rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ (y + 1) / 2 - 1 / 2)]
      linarith
abbrev InverseOfRightAbsoluteValueBranch := exercise_A_2_11_d

theorem exercise_A_2_11_e :
    BijOn (fun x : ℝ => Real.sin (π * x)) (Icc 0 (1 / 2)) (Icc 0 1) ∧
    InvOn (fun y : ℝ => Real.arcsin y / π) (fun x : ℝ => Real.sin (π * x))
      (Icc 0 (1 / 2)) (Icc 0 1) := by
  have hp := Real.pi_pos
  have harg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ π * x ∧ π * x ≤ π / 2 := by
    exact ⟨mul_nonneg hp.le hx.1, by linarith [mul_le_mul_of_nonneg_left hx.2 hp.le]⟩
  apply inverseBranch
  · intro x hx
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (harg x hx).1 (by linarith [(harg x hx).2]),
      Real.sin_le_one _⟩
  · intro y hy
    exact ⟨div_nonneg (Real.arcsin_nonneg.mpr hy.1) hp.le,
      (div_le_iff₀ hp).mpr (by linarith [Real.arcsin_le_pi_div_two y])⟩
  · constructor
    · intro x hx
      change Real.arcsin (Real.sin (π * x)) / π = x
      rw [Real.arcsin_sin (by linarith [(harg x hx).1]) (harg x hx).2,
        mul_div_cancel_left₀ _ hp.ne']
    · intro y hy
      change Real.sin (π * (Real.arcsin y / π)) = y
      rw [mul_div_cancel₀ _ hp.ne', Real.sin_arcsin (by linarith [hy.1]) hy.2]
abbrev InverseOfScaledSineBranch := exercise_A_2_11_e

theorem exercise_A_2_11_f :
    BijOn Real.sin (Icc (-(π / 2)) (π / 2)) (Icc (-1) 1) ∧
    InvOn Real.arcsin Real.sin (Icc (-(π / 2)) (π / 2)) (Icc (-1) 1) := by
  exact ⟨Real.bijOn_sin, ⟨fun _ hx => Real.arcsin_sin' hx, fun _ hy => Real.sin_arcsin' hy⟩⟩
abbrev InverseOfPrincipalSineBranch := exercise_A_2_11_f

theorem exercise_A_2_9_a : id '' Icc (0 : ℝ) 1 = Icc 0 1 := by
  exact Set.image_id _
abbrev IdentityUnitImage := exercise_A_2_9_a

theorem exercise_A_2_9_b : (fun x : ℝ => x ^ 2) '' Icc 0 1 = Icc 0 1 := by
  exact exercise_A_2_11_b.1.image_eq
abbrev SquareUnitImage := exercise_A_2_9_b

theorem exercise_A_2_9_c : (fun x : ℝ => x ^ 3) '' Icc 0 1 = Icc 0 1 := by
  exact exercise_A_2_11_c.1.image_eq
abbrev CubeUnitImage := exercise_A_2_9_c

theorem exercise_A_2_9_d : (fun x : ℝ => 2 * |x - 1 / 2|) '' Icc 0 1 = Icc 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hl, hu⟩, rfl⟩
    have hb : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨mul_nonneg (by norm_num) (abs_nonneg _), by linarith⟩
  · exact Set.Subset.trans exercise_A_2_11_d.1.surjOn (Set.image_mono
      (Set.Icc_subset_Icc (by norm_num) le_rfl))
abbrev ScaledAbsoluteValueUnitImage := exercise_A_2_9_d

theorem exercise_A_2_9_e : (fun x : ℝ => Real.sin (π * x)) '' Icc 0 1 = Icc 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hl, hu⟩, rfl⟩
    have hπ := Real.pi_pos.le
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ hl)
      (mul_le_of_le_one_right hπ hu), Real.sin_le_one _⟩
  · exact Set.Subset.trans exercise_A_2_11_e.1.surjOn (Set.image_mono
      (Set.Icc_subset_Icc le_rfl (by norm_num)))
abbrev ScaledSineUnitImage := exercise_A_2_9_e

theorem exercise_A_2_9_f :
    MapsTo Real.sin (Icc 0 1) (Icc 0 1) ∧ 1 ∉ Real.sin '' Icc 0 1 ∧
    ¬ SurjOn Real.sin (Icc 0 1) (Icc 0 1) := by
  have hπ := Real.sin_lt (half_pos Real.pi_pos)
  rw [Real.sin_pi_div_two] at hπ
  have hmiss : 1 ∉ Real.sin '' Icc 0 1 := by
    rintro ⟨x, ⟨hl, hu⟩, h⟩
    have hpos : 0 < x := by
      rcases hl.eq_or_lt with he | hp
      · rw [← he, Real.sin_zero] at h
        exact (zero_ne_one h).elim
      · exact hp
    linarith [Real.sin_lt hpos]
  refine ⟨?_, hmiss, fun h => hmiss (h (by norm_num))⟩
  intro x hx
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2]), Real.sin_le_one x⟩
abbrev SineMissesOneOnUnitInterval := exercise_A_2_9_f

theorem exercise_A_2_10_a :
    BijOn id (Icc (0 : ℝ) 1) (Icc 0 1) ∧
    BijOn (fun x : ℝ => x ^ 2) (Icc 0 1) (Icc 0 1) ∧
    BijOn (fun x : ℝ => x ^ 3) (Icc 0 1) (Icc 0 1) ∧
    ¬ BijOn (fun x : ℝ => 2 * |x - 1 / 2|) (Icc 0 1) (Icc 0 1) ∧
    ¬ BijOn (fun x : ℝ => Real.sin (π * x)) (Icc 0 1) (Icc 0 1) ∧
    ¬ BijOn Real.sin (Icc 0 1) (Icc 0 1) := by
  refine ⟨exercise_A_2_11_a.1, exercise_A_2_11_b.1, exercise_A_2_11_c.1, ?_, ?_,
    fun h => exercise_A_2_9_f.2.2 h.surjOn⟩
  · intro h
    exact zero_ne_one (h.injOn (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num))
  · intro h
    exact zero_ne_one (h.injOn (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by simp))
abbrev UnitIntervalBijectionClassification := exercise_A_2_10_a

theorem exercise_A_2_10_b :
    ¬ BijOn (fun x : ℝ => x ^ 2) (Icc (-1) 1) (Icc 0 1) := by
  intro h
  have he := h.injOn (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num) (by norm_num)
  norm_num at he
abbrev SquareFailsOnSymmetricInterval := exercise_A_2_10_b

-- "Linear" in these two parts means affine, allowing a nonzero intercept.
theorem exercise_A_2_10_c :
    BijOn (fun x : ℝ => 3 * x + 3) (Icc 0 1) (Icc 3 6) := by
  refine Set.BijOn.mk ?_ ?_ ?_
  · rintro x ⟨hl, hu⟩
    change 3 * x + 3 ∈ Icc (3 : ℝ) 6
    constructor <;> linarith
  · intro x _ y _ h
    change 3 * x + 3 = 3 * y + 3 at h
    linarith
  · rintro y ⟨hl, hu⟩
    refine ⟨(y - 3) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    change 3 * ((y - 3) / 3) + 3 = y
    linarith
abbrev AffineBijectionToThreeSix := exercise_A_2_10_c

theorem exercise_A_2_10_d :
    BijOn (fun x : ℝ => 3 * x ^ 2 + 3) (Icc 0 1) (Icc 3 6) ∧
    ¬ ∃ a b : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, 3 * x ^ 2 + 3 = a * x + b := by
  refine ⟨exercise_A_2_10_c.comp exercise_A_2_11_b.1, ?_⟩
  rintro ⟨a, b, h⟩
  linarith [h 0 (by norm_num), h 1 (by norm_num), h (1 / 2) (by norm_num)]
abbrev NonaffineBijectionToThreeSix := exercise_A_2_10_d

theorem exercise_A_2_10_e :
    Function.Bijective (Equiv.pnatEquivNat.trans Equiv.intEquivNat.symm : ℕ+ → ℤ) := by
  exact (Equiv.pnatEquivNat.trans Equiv.intEquivNat.symm).bijective
abbrev CountingNumbersBijectionToIntegers := exercise_A_2_10_e

end Bruckner.ElementaryRealAnalysis.AppendixA
