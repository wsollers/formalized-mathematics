import Bartle.RealAnalysis.AppendixC.FiniteCovers

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 MeasureTheory Set
open scoped Classical

variable {a b ε x : ℝ} {P : Panels} {I : Panel} {f : ℝ → ℝ} {k : ℕ}

abbrev dyad (k : ℕ) : ℝ := 1 / 2 ^ k
def p361_l21 (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :=
  {x ∈ Icc a b | dyad k < pointOsc f (Icc a b) x}

theorem p361_l25 (l : a < b) (B : Bnd f a b) (h : R f a b) (he : 0 < ε) (k : ℕ) :
    ∃ P, Chain a b P ∧ weighted (spread f) P < ε / 4 ^ k := by
  obtain ⟨P, p, t, _⟩ := p360_l34 l B h (show 0 < ε / 4 ^ k by positivity)
  exact ⟨P, p, t⟩

theorem p361_l32 (B : Bnd f a b) (p : Chain a b P) (i : I ∈ P)
    (h : x ∈ p361_l21 f a b k ∩ core I) :
    ∃ r > 0, V (Icc a b) x r ⊆ core I ∧
      dyad k < pointOsc f (Icc a b) x ∧
      pointOsc f (Icc a b) x ≤ W f (V (Icc a b) x r) ∧
      W f (V (Icc a b) x r) ≤ spread f I := by
  obtain ⟨r, hr, t⟩ := Metric.isOpen_iff.mp isOpen_Ioo x h.2
  have s : V (Icc a b) x r ⊆ core I := inter_subset_left.trans t
  refine ⟨r, hr, s, h.1.2, pointLe _ _ _ hr, ?_⟩
  rw [← panelOsc B p i]
  exact oscMono B (s.trans Ioo_subset_Icc_self) (panelIn p I i).2.2

theorem p361_l36 (B : Bnd f a b) (p : Chain a b P) (k : ℕ) :
    dyad k * lengths (meets (p361_l21 f a b k)) P ≤ weighted (spread f) P := by
  rw [lengths, ← weightedScale]
  apply weightedMono p
  intro I i
  unfold flag
  split
  · rename_i h
    obtain ⟨x, hx⟩ := h
    obtain ⟨_, _, _, l, u, v⟩ := p361_l32 B p i hx
    rw [mul_one]
    exact l.le.trans (u.trans v)
  rw [mul_zero]
  exact spreadNonneg B p i

theorem p361_l43 (B : Bnd f a b) (p : Chain a b P)
    (h : weighted (spread f) P < ε / 4 ^ k) :
    lengths (meets (p361_l21 f a b k)) P < ε / 2 ^ k := by
  have e : ε / 4 ^ k = dyad k * (ε / 2 ^ k) := by
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    unfold dyad
    field_simp
  rw [e] at h
  exact lt_of_mul_lt_mul_left ((p361_l36 B p k).trans_lt h) (by unfold dyad; positivity)

theorem p361_l22 (l : a < b) (B : Bnd f a b) (h : R f a b) (he : 0 < ε) (k : ℕ) :
    ∃ L, proper L ∧ p361_l21 f a b k ⊆ unionOf L ∧ cost L < ε / 2 ^ k := by
  obtain ⟨P, p, m⟩ := p361_l25 l B h he k
  exact p361_l47 p (fun _ hx => hx.1) (p361_l43 B p m)

def exceptions (f : ℝ → ℝ) (a b : ℝ) :=
  {x ∈ Icc a b | ¬ContinuousWithinAt f (Icc a b) x}

theorem p361_l50 (B : Bnd f a b) :
    exceptions f a b = {x ∈ Icc a b | 0 < pointOsc f (Icc a b) x} ∧
    {x ∈ Icc a b | 0 < pointOsc f (Icc a b) x} = ⋃ n : ℕ, p361_l21 f a b (n + 1) := by
  constructor
  · ext x
    simp only [exceptions, mem_setOf_eq]
    apply and_congr_right
    intro hx
    rw [lemma_c_4 B hx]
    exact ⟨fun n => lt_of_le_of_ne (pointNonneg f (Icc a b) x) (Ne.symm n),
      fun p => p.ne'⟩
  ext x
  constructor
  · rintro ⟨hx, t⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one t (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine mem_iUnion.mpr ⟨n, hx, ?_⟩
    rw [dyad, one_div, ← inv_pow, pow_succ]
    exact (mul_le_of_le_one_right (show 0 ≤ (2 : ℝ)⁻¹ ^ n by positivity)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1)).trans_lt hn
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  exact ⟨hn.1, (show 0 < dyad (n + 1) by unfold dyad; positivity).trans hn.2⟩

theorem p361_l51 (l : a < b) (B : Bnd f a b) (h : R f a b) :
    Null (exceptions f a b) := by
  rw [(p361_l50 B).1, (p361_l50 B).2]
  apply exercise_7_3_20_b
  intro n
  apply coverNull.mpr
  by_contra e
  obtain ⟨r, _, u, v⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr e)
  have hr := ENNReal.ofReal_pos.mp u
  obtain ⟨L, j, s, m⟩ := p361_l22 l B h (show 0 < r * 2 ^ (n + 1) by positivity) (n + 1)
  rw [mul_div_cancel_right₀ _ (show (2 : ℝ) ^ (n + 1) ≠ 0 by positivity)] at m
  exact v.not_ge ((measure_mono s).trans
    ((finiteVolume L j).2.trans (ENNReal.ofReal_le_ofReal m.le)))

abbrev StrictDyadicLevel := @p361_l21
abbrev FiniteDyadicCover := @p361_l22
abbrev FourthPowerSpreadBudget := @p361_l25
abbrev InteriorLevelForcesSpread := @p361_l32
abbrev ChargeSelectedWidths := @p361_l36
abbrev StrictDyadicWidthBudget := @p361_l43
abbrev DiscontinuitiesAsPositiveLevels := @p361_l50
abbrev NecessityByFiniteCovers := @p361_l51

end
end Bartle.RealAnalysis.AppendixC
