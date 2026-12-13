import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaCantor

/-! §7.5, Exercise 3(e). A quartic cap is flat at both ends and stays
below the square of the distance from every Cantor point. Damping all
but the first cap also preserves the unique absolute maximum, regardless
of the order of the listing. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology
open Chapter04 (CantorGapOpenSet)

noncomputable section
variable (D : CantorGapListing cantorSet)

namespace CantorPeakProof

private def cap (n : ℕ) (x : ℝ) := ((x - D.a n) * (D.b n - x)) ^ 2

private theorem capBound (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (D.a n) (D.b n)) :
    0 < cap D n x ∧ cap D n x ≤ 1 ∧
      cap D n x ≤ (x - D.a n) ^ 2 ∧ cap D n x ≤ (D.b n - x) ^ 2 := by
  have ha := (bounds D n (left_mem_Icc.mpr (D.lt n).le)).1
  have hb := (bounds D n (right_mem_Icc.mpr (D.lt n).le)).2
  have hl : (x - D.a n) ^ 2 ≤ 1 := by
    simpa using (show (x - D.a n) ^ 2 ≤ (1 : ℝ) ^ 2 by
      apply sq_le_sq' <;> linarith [hx.1, hx.2])
  have hr : (D.b n - x) ^ 2 ≤ 1 := by
    simpa using (show (D.b n - x) ^ 2 ≤ (1 : ℝ) ^ 2 by
      apply sq_le_sq' <;> linarith [hx.1, hx.2])
  refine ⟨pow_pos (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) 2, ?_⟩
  rw [cap, mul_pow]
  have h := mul_le_of_le_one_right (sq_nonneg (x - D.a n)) hr
  exact ⟨h.trans hl, h, mul_le_of_le_one_left (sq_nonneg _) hl⟩

private def weight (n : ℕ) : ℝ :=
  if n = 0 then 1 else cap D 0 (CantorPeakCenter D 0) / 2

private theorem weightBounds (n : ℕ) : 0 < weight D n ∧ weight D n ≤ 1 := by
  obtain ⟨hp, hu, _⟩ := capBound D 0 (center D 0)
  unfold weight
  split <;> constructor <;> linarith

def rounded (n : ℕ) (x : ℝ) := weight D n * cap D n x

private theorem closedFormula {n : ℕ} {x : ℝ} (hx : x ∈ Icc (D.a n) (D.b n)) :
    patch D (rounded D) x = weight D n * ((x - D.a n) * (D.b n - x)) ^ 2 := by
  refine onClosedGap (rounded D) ?_ ?_ hx <;> simp [rounded, cap]

theorem roundedShape : Shape D (patch D (rounded D)) where
  zero _ hx := offGap D _ hx
  rise n := by
    intro x hx y hy h
    have hc := (center D n).2.le
    rw [closedFormula D (n := n) (x := x) ⟨hx.1, hx.2.trans hc⟩,
      closedFormula D (n := n) (x := y) ⟨hy.1, hy.2.trans hc⟩]
    apply mul_lt_mul_of_pos_left _ (weightBounds D n).1
    have hsum : 0 < D.a n + D.b n - (x + y) := by
      have hh := hy.2
      unfold CantorPeakCenter cantorPeakCenter at hh
      linarith
    have hlt : (x - D.a n) * (D.b n - x) < (y - D.a n) * (D.b n - y) := by
      nlinarith [mul_pos (sub_pos.mpr h) hsum]
    exact pow_lt_pow_left₀ hlt
      (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr (hx.2.trans hc))) (by decide)
  fall n := by
    intro x hx y hy h
    have hc := (center D n).1.le
    rw [closedFormula D (n := n) (x := x) ⟨hc.trans hx.1, hx.2⟩,
      closedFormula D (n := n) (x := y) ⟨hc.trans hy.1, hy.2⟩]
    apply mul_lt_mul_of_pos_left _ (weightBounds D n).1
    have hsum : 0 < x + y - (D.a n + D.b n) := by
      have hh := hx.1
      unfold CantorPeakCenter cantorPeakCenter at hh
      linarith
    have hlt : (y - D.a n) * (D.b n - y) < (x - D.a n) * (D.b n - x) := by
      nlinarith [mul_pos (sub_pos.mpr h) hsum]
    exact pow_lt_pow_left₀ hlt
      (mul_nonneg (sub_nonneg.mpr (hc.trans hy.1)) (sub_nonneg.mpr hy.2)) (by decide)

private theorem trap {x : ℝ} (hx : x ∉ CantorGapOpenSet) (t : ℝ) :
    |patch D (rounded D) t| ≤ (t - x) ^ 2 := by
  rw [abs_of_nonneg ((roundedShape D).nonneg t)]
  by_cases ht : t ∈ CantorGapOpenSet
  · obtain ⟨n, hn⟩ := (cover D).mp ht
    obtain ⟨hp, _, hl, hr⟩ := capBound D n hn
    rw [onGap (rounded D) hn, rounded]
    refine (mul_le_of_le_one_left hp.le (weightBounds D n).2).trans ?_
    rcases outside D hx n with h | h
    · exact hl.trans (pow_le_pow_left₀ (sub_nonneg.mpr hn.1.le) (by linarith) 2)
    · rw [show (t - x) ^ 2 = (x - t) ^ 2 by ring]
      exact hr.trans (pow_le_pow_left₀ (sub_nonneg.mpr hn.2.le) (by linarith) 2)
  · rw [offGap D _ ht]
    exact sq_nonneg _

theorem flat {x : ℝ} (hx : x ∉ CantorGapOpenSet) :
    HasDerivAt (patch D (rounded D)) 0 x := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), |patch D (rounded D) (t + x)| ≤ t ^ 2 :=
    Eventually.of_forall fun t => by simpa using trap D hx (t + x)
  have hd : HasDerivAt (fun t => patch D (rounded D) (t + x)) 0 (x - x) := by
    rw [sub_self]
    exact (example_7_5 (f := fun t => patch D (rounded D) (t + x)) h).2
  simpa only [Function.comp_def, sub_add_cancel, zero_mul] using
    hd.comp (h := fun y : ℝ => y - x) x ((hasDerivAt_id' x).sub_const x)

theorem smooth : Differentiable ℝ (patch D (rounded D)) := by
  intro x
  by_cases hx : x ∈ CantorGapOpenSet
  · obtain ⟨n, hn⟩ := (cover D).mp hx
    have hi := hasDerivAt_id' x
    have hd := (((hi.sub_const (D.a n)).fun_mul (hi.const_sub (D.b n))).fun_pow 2).const_mul
      (weight D n)
    exact (hd.congr_of_eventuallyEq (nearGap (rounded D) hn)).differentiableAt
  · exact (flat D hx).differentiableAt

private theorem firstPeak {f : ℝ → ℝ} (h : Shape D f)
    (ht : ∀ n : ℕ, n ≠ 0 → f (CantorPeakCenter D n) < f (CantorPeakCenter D 0)) (x : ℝ) :
    IsMaxOn f (Icc 0 1) x ↔ x = CantorPeakCenter D 0 := by
  have h0 := (cover D).mpr ⟨0, center D 0⟩
  have hs (t : ℝ) (hne : t ≠ CantorPeakCenter D 0) : f t < f (CantorPeakCenter D 0) := by
    by_cases hg : t ∈ CantorGapOpenSet
    · obtain ⟨i, hi⟩ := (cover D).mp hg
      rcases eq_or_ne i 0 with rfl | hn
      · exact h.below hi hne
      rcases eq_or_ne t (CantorPeakCenter D i) with rfl | he
      · exact ht i hn
      · exact (h.below hi he).trans (ht i hn)
    · rw [h.zero t hg]
      exact h.positive h0
  constructor
  · intro hm
    by_contra hn
    exact (hs x hn).not_ge (isMaxOn_iff.mp hm _ (Ioo_subset_Icc_self h0.1))
  · rintro rfl
    apply isMaxOn_iff.mpr
    intro t _
    rcases eq_or_ne t (CantorPeakCenter D 0) with rfl | hn
    · exact le_rfl
    · exact (hs t hn).le

theorem absolute (x : ℝ) :
    IsMaxOn (patch D (rounded D)) (Icc 0 1) x ↔ IsMaxOn (CantorTents D) (Icc 0 1) x := by
  refine (firstPeak D (roundedShape D) ?_ x).trans (firstPeak D (tentShape D) ?_ x).symm
  · intro n hn
    obtain ⟨hp, hu, _⟩ := capBound D n (center D n)
    have h0 := (capBound D 0 (center D 0)).1
    rw [onGap (rounded D) (center D n), onGap (rounded D) (center D 0),
      rounded, rounded, weight, weight, if_neg hn, if_pos rfl, one_mul]
    exact (mul_le_of_le_one_right (half_pos h0).le hu).trans_lt (half_lt_self h0)
  · intro n hn
    rw [(exercise_7_5_3_a D n).2.2, (exercise_7_5_3_a D 0).2.2]
    apply one_div_lt_one_div_of_lt (by norm_num)
    have h : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simpa using h

end CantorPeakProof

open CantorPeakProof

theorem exercise_7_5_3_e :
    ∃ g : ℝ → ℝ, DifferentiableOn ℝ g (Icc 0 1) ∧
      (∀ x ∈ cantorSet, g x = 0 ∧ HasDerivWithinAt g 0 (Icc 0 1) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, (IsLocalMax g x ↔ IsLocalMax (CantorTents D) x) ∧
        (IsLocalMin g x ↔ IsLocalMin (CantorTents D) x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (IsMaxOn g (Icc 0 1) x ↔ IsMaxOn (CantorTents D) (Icc 0 1) x) ∧
        (IsMinOn g (Icc 0 1) x ↔ IsMinOn (CantorTents D) (Icc 0 1) x)) := by
  have h := roundedShape D
  have ht := tentShape D
  refine ⟨patch D (rounded D), (smooth D).differentiableOn, ?_, ?_, ?_⟩
  · intro x hx
    have hn : x ∉ CantorGapOpenSet := fun hg => hg.2 hx
    exact ⟨h.zero x hn, (flat D hn).hasDerivWithinAt⟩
  · intro x hx
    have hi := Ioo_subset_Icc_self hx
    exact ⟨(h.maximal hi).trans (ht.maximal hi).symm, (h.minimal hi).trans (ht.minimal hi).symm⟩
  · intro x hx
    refine ⟨absolute D x, Iff.trans ?_ (exercise_7_5_3_c D x hx).2.2.symm⟩
    constructor
    · intro hm
      rw [Chapter06.p386_l32.1]
      refine ⟨hx, fun hg => ?_⟩
      have hz := h.zero 0 (fun hg => hg.2 zero_mem_cantorSet)
      exact (h.positive hg).not_ge ((isMinOn_iff.mp hm 0 (left_mem_Icc.mpr zero_le_one)).trans hz.le)
    · intro hk
      exact isMinOn_iff.mpr fun t _ => (h.zero x (fun hg => hg.2 hk)).le.trans (h.nonneg t)

abbrev DifferentiableCapsPreservingLocalAndAbsoluteExtrema := exercise_7_5_3_e

end
end Bruckner.ElementaryRealAnalysis.Chapter07
