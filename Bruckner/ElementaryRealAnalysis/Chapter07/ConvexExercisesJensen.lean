import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! §7.10, Exercises 15–16 and Note 212. Index `k : Fin n` represents
term `k.val + 1`. Only the first and last positions of the sorted family
are used, so we select those indices without permuting the sums. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

variable {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x α : Fin n → ℝ}

private theorem weightedAffine (hα : ∑ k, α k = 1) (x : Fin n → ℝ) (m c : ℝ) :
    ∑ k, α k * (m * x k + c) = m * (∑ k, α k * x k) + c := by
  have he (k) : α k * (m * x k + c) = m * (α k * x k) + α k * c := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hα, one_mul]

private theorem supportAtMean {p m : ℝ} (hf : ConvexOn ℝ I f) (hp : p ∈ interior I)
    (hl : derivWithin f (Iio p) p ≤ m) (hr : m ≤ derivWithin f (Ioi p) p) :
    ∀ t ∈ I, m * (t - p) + f p ≤ f t := by
  intro t ht
  rcases lt_trichotomy t p with h | rfl | h
  · have h' := (hf.slope_le_leftDeriv_of_mem_interior ht hp h).trans hl
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h'
    linarith
  · simp
  · have h' := hr.trans (hf.rightDeriv_le_slope_of_mem_interior hp ht h)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h'
    linarith

theorem note_212 (hf : ConvexOn ℝ I f) (hx : ∀ k, x k ∈ I)
    (hpos : ∀ k, 0 < α k) (hα : ∑ k, α k = 1) :
    let p := ∑ k, α k * x k
    ∃ i j : Fin n, ∃ m : ℝ, (∀ k, x k ∈ Icc (x i) (x j)) ∧ p ∈ Icc (x i) (x j) ∧
      (x i < x j → p ∈ Ioo (x i) (x j) ∧
        HasDerivWithinAt f (derivWithin f (Iio p) p) (Iio p) p ∧
        HasDerivWithinAt f (derivWithin f (Ioi p) p) (Ioi p) p ∧
        m ∈ Icc (derivWithin f (Iio p) p) (derivWithin f (Ioi p) p)) ∧
      ∀ t ∈ Icc (x i) (x j), m * (t - p) + f p ≤ f t := by
  intro p
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hα
    exact zero_ne_one hα
  obtain ⟨i, hi, hmin⟩ := Finset.univ.exists_min_image x hne
  obtain ⟨j, hj, hmax⟩ := Finset.univ.exists_max_image x hne
  have hbounds (k) : x k ∈ Icc (x i) (x j) :=
    ⟨hmin k (Finset.mem_univ _), hmax k (Finset.mem_univ _)⟩
  have hsum (t : ℝ) : ∑ k, α k * t = t := by rw [← Finset.sum_mul, hα, one_mul]
  rcases (hmin j hj).eq_or_lt with h | h
  · have he (k) : x k = x i := le_antisymm ((hbounds k).2.trans_eq h.symm) (hbounds k).1
    have hp : p = x i := by
      unfold p
      exact (Finset.sum_congr rfl (fun k _ => congrArg (α k * ·) (he k))).trans (hsum _)
    refine ⟨i, j, 0, hbounds, by rw [hp]; exact hbounds i, fun h' => (h'.ne h).elim, ?_⟩
    intro t ht
    have ht' := le_antisymm (ht.2.trans_eq h.symm) ht.1
    simp [ht', hp]
  have hl : x i < p := calc
    x i = ∑ k, α k * x i := (hsum _).symm
    _ < p := Finset.sum_lt_sum
      (fun k _ => mul_le_mul_of_nonneg_left (hbounds k).1 (hpos k).le)
      ⟨j, hj, mul_lt_mul_of_pos_left h (hpos j)⟩
  have hr : p < x j := calc
    p < ∑ k, α k * x j := Finset.sum_lt_sum
      (fun k _ => mul_le_mul_of_nonneg_left (hbounds k).2 (hpos k).le)
      ⟨i, hi, mul_lt_mul_of_pos_left h (hpos i)⟩
    _ = x j := hsum _
  have hsub := hf.1.ordConnected.out (hx i) (hx j)
  have hp : p ∈ interior I := interior_mono hsub (by rw [interior_Icc]; exact ⟨hl, hr⟩)
  have hle := hf.leftDeriv_le_rightDeriv_of_mem_interior hp
  refine ⟨i, j, derivWithin f (Iio p) p, hbounds, ⟨hl.le, hr.le⟩, fun _ =>
    ⟨⟨hl, hr⟩, hf.hasDerivWithinAt_leftDeriv_of_mem_interior hp,
      hf.hasDerivWithinAt_rightDeriv_of_mem_interior hp, le_rfl, hle⟩, ?_⟩
  exact fun t ht => supportAtMean hf hp le_rfl hle t (hsub ht)

abbrev JensenSupportingLineAtWeightedMean := @note_212

theorem exercise_7_10_15 (hf : ConvexOn ℝ I f) (hx : ∀ k, x k ∈ I)
    (hpos : ∀ k, 0 < α k) (hα : ∑ k, α k = 1) :
    f (∑ k, α k * x k) ≤ ∑ k, α k * f (x k) := by
  let p := ∑ k, α k * x k
  obtain ⟨i, j, m, hb, _, _, hs⟩ := note_212 hf hx hpos hα
  calc
    f p = m * p + (f p - m * p) := by ring
    _ = ∑ k, α k * (m * x k + (f p - m * p)) := (weightedAffine hα x m _).symm
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (by have h : m * (x k - p) + f p ≤ f (x k) := hs _ (hb k); linarith) (hpos k).le

abbrev JensenInequalityForPositiveWeights := @exercise_7_10_15

theorem exercise_7_10_16 (hf : ConvexOn ℝ I f) (hx : ∀ k, x k ∈ I)
    (hpos : ∀ k, 0 < α k) (hα : ∑ k, α k = 1) :
    f (∑ k, α k * x k) < ∑ k, α k * f (x k) ↔
      ¬ ∃ a b m c : ℝ, Icc a b ⊆ I ∧ (∀ k, x k ∈ Icc a b) ∧
        ∀ t ∈ Icc a b, f t = m * t + c := by
  let p := ∑ k, α k * x k
  obtain ⟨i, j, m, hb, hp, _, hs⟩ := note_212 hf hx hpos hα
  constructor
  · rintro h ⟨a, b, r, d, _, hmem, hline⟩
    have hp' : p ∈ Icc a b := ⟨(hmem i).1.trans hp.1, hp.2.trans (hmem j).2⟩
    apply h.ne
    calc
      f p = r * p + d := hline p hp'
      _ = ∑ k, α k * (r * x k + d) := (weightedAffine hα x r d).symm
      _ = _ := Finset.sum_congr rfl fun k _ => congrArg (α k * ·) (hline _ (hmem k)).symm
  · intro h
    by_contra! hle
    let c := f p - m * p
    have hsupport (t) (ht : t ∈ Icc (x i) (x j)) : m * t + c ≤ f t := by
      have h' : m * (t - p) + f p ≤ f t := hs _ ht
      unfold c
      linarith
    have he (k) : f (x k) = m * x k + c := by
      refine le_antisymm ?_ (hsupport _ (hb k))
      by_contra! hgt
      have hh : (∑ l, α l * (m * x l + c)) < ∑ l, α l * f (x l) :=
        Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left
          (hsupport _ (hb l)) (hpos l).le)
          ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_left hgt (hpos k)⟩
      rw [weightedAffine hα] at hh
      change m * p + (f p - m * p) < _ at hh
      change _ ≤ f p at hle
      linarith
    apply h
    refine ⟨x i, x j, m, c, hf.1.ordConnected.out (hx i) (hx j), hb, ?_⟩
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hl
    · exact he i
    rcases ht.2.eq_or_lt with rfl | hr
    · exact he j
    refine le_antisymm ?_ (hsupport _ ht)
    have h' := hf.slope_mono_adjacent (hx i) (hx j) hl hr
    rw [he i, he j, div_le_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hr)] at h'
    by_contra! hgt
    nlinarith [mul_pos (sub_pos.mpr (hl.trans hr)) (sub_pos.mpr hgt)]

abbrev JensenStrictExactlyOutsideAffineIntervals := @exercise_7_10_16

end Bruckner.ElementaryRealAnalysis.Chapter07
