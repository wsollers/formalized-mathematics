import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeDarboux
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Sequences

/-! §7.9, Exercises 5–6. Closed level sets prevent intermediate values from
accumulating at a point of a different level. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {I : Set ℝ} {D : ℝ → ℝ} {z : ℝ}

/-- Keep both possible directions of a discontinuity. The level can be chosen
strictly between the point value and every term, by moving it inward. -/
theorem note_206 (hd : ¬ ContinuousWithinAt D I z) :
    ∃ (β : ℝ) (u : ℕ → ℝ), (∀ n, u n ∈ I) ∧ Tendsto u atTop (𝓝 z) ∧
      ((D z < β ∧ ∀ n, β < D (u n)) ∨ (β < D z ∧ ∀ n, D (u n) < β)) := by
  by_contra hn
  apply hd
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_contra he
    have hm : z ∈ closure {y | (¬ c < D y) ∧ y ∈ I} :=
      mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp (not_eventually.mp he))
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hm
    obtain ⟨β, h₁, h₂⟩ := exists_between hc
    exact hn ⟨β, u, fun n => (hu n).2, ht, .inr ⟨h₂, fun n =>
      (le_of_not_gt (hu n).1).trans_lt h₁⟩⟩
  · intro c hc
    by_contra he
    have hm : z ∈ closure {y | (¬ D y < c) ∧ y ∈ I} :=
      mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp (not_eventually.mp he))
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hm
    obtain ⟨β, h₁, h₂⟩ := exists_between hc
    exact hn ⟨β, u, fun n => (hu n).2, ht, .inl ⟨h₁, fun n =>
      h₂.trans_le (le_of_not_gt (hu n).1)⟩⟩

abbrev DiscontinuityGivesSequenceAcrossFixedLevel := @note_206

theorem note_206_crossing (hI : I.OrdConnected) (hD : Chapter05.IntermediateValueOn D I)
    (hz : z ∈ I) (hd : ¬ ContinuousWithinAt D I z) :
    ∃ β : ℝ, D z ≠ β ∧ z ∈ closure {x ∈ I | D x = β} := by
  obtain ⟨β, u, hu, ht, hs⟩ := note_206 hd
  have he : D z ≠ β := hs.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have cross (n : ℕ) : ∃ x ∈ uIoo z (u n), D x = β := by
    have hb : β ∈ uIoo (D z) (D (u n)) := by
      rcases hs with ⟨hz', hu'⟩ | ⟨hz', hu'⟩
      · exact Ioo_subset_uIoo ⟨hz', hu' n⟩
      · exact Ioo_subset_uIoo' ⟨hu' n, hz'⟩
    exact Chapter05.note_5_8_8_a.mp hD z hz (u n) (hu n)
      (nonempty_uIoo.mp ⟨β, hb⟩) β hb
  choose v hv hv' using cross
  refine ⟨β, he, mem_closure_iff_seq_limit.mpr ⟨v, fun n =>
    ⟨hI.uIcc_subset hz (hu n) (uIoo_subset_uIcc_self (hv n)), hv' n⟩, ?_⟩⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp ht)
  intro n
  rw [dist_comm (v n), dist_comm (u n)]
  exact Real.dist_left_le_of_mem_uIcc (uIoo_subset_uIcc_self (hv n))

abbrev IntermediateValueDiscontinuityAccumulatesAnotherLevel := @note_206_crossing

theorem exercise_7_9_5 {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x) :
    ContinuousOn D (Icc a b) ↔ ∀ α : ℝ, IsClosed {x ∈ Icc a b | D x = α} := by
  constructor
  · intro hc α
    exact isClosed_Icc.isClosed_eq hc (continuousOn_const (c := α))
  · intro hc x hx
    by_contra hn
    obtain ⟨β, he, hm⟩ := note_206_crossing ordConnected_Icc (Chapter05.p328_l11 ordConnected_Icc h)
      hx hn
    rw [(hc β).closure_eq] at hm
    exact he hm.2

abbrev ContinuousDerivativeExactlyWhenAllLevelsClosed := @exercise_7_9_5

private theorem reciprocalPair {S : Set ℝ} (hs : S.OrdConnected)
    {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (he : u + v = 2) (h : 1 < v) :
    ∃ w ∈ S, w ≠ v ∧ w * v = 1 := by
  have hp : 0 < v := zero_lt_one.trans h
  have hl : u < 1 / v := by
    apply (lt_div_iff₀ hp).mpr
    rw [show u = 2 - v by linarith]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
  have hr : 1 / v < v := (div_lt_iff₀ hp).mpr (by nlinarith)
  exact ⟨1 / v, hs.out hu hv ⟨hl.le, hr.le⟩, hr.ne, div_mul_cancel₀ _ hp.ne'⟩

theorem exercise_7_9_6 {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : DifferentiableOn ℝ f (Ioo 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1, x ≠ y ∧ deriv f x * deriv f y = 1 := by
  have hs : (deriv f '' Ioo 0 1).OrdConnected :=
    ordConnected_Ioo.image_deriv fun _ hx => hd.differentiableAt (isOpen_Ioo.mem_nhds hx)
  have mvt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :=
    exists_deriv_eq_slope f hab (hc.mono (Icc_subset_Icc ha hb)) (hd.mono (Ioo_subset_Ioo ha hb))
  obtain ⟨x, hx, hx'⟩ := mvt (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
  obtain ⟨y, hy, hy'⟩ := mvt (a := 1 / 2) (b := 1) (by norm_num) le_rfl (by norm_num)
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hy.1, hy.2⟩
  have he : deriv f x + deriv f y = 2 := by rw [hx', hy', h₀, h₁]; ring
  have hxS := mem_image_of_mem (deriv f) hxI
  have hyS := mem_image_of_mem (deriv f) hyI
  rcases lt_trichotomy (deriv f x) 1 with h | h | h
  · obtain ⟨_, ⟨w, hw, rfl⟩, hn, hp⟩ := reciprocalPair hs hxS hyS he (by linarith)
    exact ⟨w, hw, y, hyI, ne_of_apply_ne (deriv f) hn, hp⟩
  · refine ⟨x, hxI, y, hyI, (hx.2.trans hy.1).ne, ?_⟩
    rw [h, one_mul]
    linarith
  · obtain ⟨_, ⟨w, hw, rfl⟩, hn, hp⟩ := reciprocalPair hs hyS hxS (by linarith) h
    exact ⟨w, hw, x, hxI, ne_of_apply_ne (deriv f) hn, hp⟩

abbrev DistinctPointsWithReciprocalDerivatives := @exercise_7_9_6

end Bruckner.ElementaryRealAnalysis.Chapter07
