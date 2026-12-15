import Bartle.RealAnalysis.Chapter07.Kernels

namespace Bartle.RealAnalysis.AppendixD
noncomputable section
open Chapter05 Chapter06 Chapter07 Set

variable {a b c h t L K q z : ℝ} {f g : ℝ → ℝ} {m n : ℕ}

theorem relativeContinuous {I : Set ℝ} (d : Relative f g I) : ContinuousOn f I :=
  fun x i => (d x i).continuousWithinAt

theorem movingRight (d : Relative f g (Icc a b)) (u : a ≤ c) (v : c + h ≤ b) :
    Relative (fun x => f (c + x)) (fun x => g (c + x)) (Icc 0 h) := by
  have M : MapsTo (fun x => c + x) (Icc 0 h) (Icc a b) := by
    intro x i
    exact ⟨u.trans (le_add_of_nonneg_right i.1), (add_le_add_right i.2 c).trans v⟩
  intro x i
  have X := (hasDerivAt_id' x).hasDerivWithinAt (s := Icc 0 h)
  exact (theorem_6_1_6 M (X.const_add c) (d _ (M i))).congr_deriv (mul_one _)

abbrev lowerTrace (f : ℝ → ℝ) (a b : ℝ) := sInf (f '' Icc a b)
abbrev upperTrace (f : ℝ → ℝ) (a b : ℝ) := sSup (f '' Icc a b)

theorem p363_l32 (l : a < b) (C : ContinuousOn g (Icc a b)) :
    lowerTrace g a b ∈ g '' Icc a b ∧ upperTrace g a b ∈ g '' Icc a b ∧
    Band (lowerTrace g a b) (upperTrace g a b) g a b := by
  have E := p143_l33 l.le C
  have T := isCompact_Icc.image_of_continuousOn C
  exact ⟨E.1, E.2.1, fun x i =>
    ⟨csInf_le T.bddBelow (mem_image_of_mem g i), le_csSup T.bddAbove (mem_image_of_mem g i)⟩⟩

-- Each integration starts with zero data. Do not apply the strict-interval
-- fundamental theorem at the collapsed left endpoint.
theorem integrateBand (d : Relative f g (Icc 0 h)) (C : ContinuousOn g (Icc 0 h))
    (init : f 0 = 0) (B : ∀ x ∈ Icc 0 h, Encloses L K (g x) (q * x ^ m))
    (i : t ∈ Icc 0 h) : Encloses L K (f t) (q * (t ^ (m+1) / (m+1 : ℝ))) := by
  rcases i.1.eq_or_lt with e | p
  · subst t
    simp [Encloses, init]
  have S : Icc 0 t ⊆ Icc 0 h := Icc_subset_Icc le_rfl i.2
  have U := noExceptions p (C.mono S) (F := f) (fun x j => (d x (S j)).mono S)
  rw [init, sub_zero] at U
  have W : HasR (fun x => q * x ^ m) 0 t (q * (t ^ (m+1) / (m+1 : ℝ))) := by
    have P := exercise_7_3_2 p m
    rw [zero_pow (by omega : m+1 ≠ 0), sub_zero] at P
    exact theorem_7_1_4_a P q
  exact ⟨theorem_7_1_4_c p (theorem_7_1_4_a W L) U (fun x j => (B x (S j)).1),
    theorem_7_1_4_c p U (theorem_7_1_4_a W K) (fun x j => (B x (S j)).2)⟩

theorem sumBand {F : ℕ → ℝ} (H : ∀ i < n, Encloses L K (F i) q) :
    Encloses L K (∑ i ∈ Finset.range n, F i) (n * q) := by
  constructor
  · simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm] using
      Finset.sum_le_sum (s := Finset.range n) (fun i j => (H i (Finset.mem_range.mp j)).1)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm] using
    Finset.sum_le_sum (s := Finset.range n) (fun i j => (H i (Finset.mem_range.mp j)).2)

theorem pitchPositive (l : a < b) (p : 0 < n) : 0 < pitch a b n :=
  div_pos (sub_pos.mpr l) (by positivity)

theorem pitchLength (a b : ℝ) (p : 0 < n) : (n : ℝ) * pitch a b n = b - a := by
  unfold pitch
  exact mul_div_cancel₀ _ (by positivity)

theorem extremalWitness (l : a < b) (C : ContinuousOn g (Icc a b)) (p : 0 < q)
    (H : ∀ L K, Band L K g a b → Encloses L K z q) :
    Encloses (lowerTrace g a b) (upperTrace g a b) z q ∧
      ∃ c ∈ Icc a b, z = q * g c :=
  ⟨H _ _ (p363_l32 l C).2.2, realize l C p H⟩

abbrev AttainedDerivativeBand := @p363_l32

end
end Bartle.RealAnalysis.AppendixD
