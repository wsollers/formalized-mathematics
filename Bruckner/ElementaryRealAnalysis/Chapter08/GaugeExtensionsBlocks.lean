import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeExtensionsPartitions
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The block estimates for Exercise 8.9.4. With `F u` the integral from
`u` to `b`, a block from `u` to `v` should contribute `F u - F v`. We
control such errors by completing partitions, without assuming that an
indefinite integral has a derivative or bounded variation. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08.GaugeBlocks

open Set

variable {f F δ γ : ℝ → ℝ} {a b d e u v S ε : ℝ}

private theorem Block.weaken (h : Block f δ u v S)
    (hle : ∀ z ∈ Icc u v, δ z ≤ γ z) : Block f γ u v S := by
  induction h with
  | nil => exact .nil _
  | cons huv ht hw rest ih =>
    exact .cons huv ht (hw.trans_le (hle _ ⟨ht.1, ht.2.trans rest.le⟩))
      (ih fun z hz => hle z ⟨huv.le.trans hz.1, hz.2⟩)

/-- A single gauge on `[d,b]` controls every contiguous sub-block.
Compare two prefixes starting at `d`, completing each by a suffix
simultaneously fine for the gauge at `d` and the one at the prefix end. -/
private theorem partialEstimate (hF : ∀ x ∈ Ioo a b, HasGaugeIntegral f x b (F x))
    (hb : F b = 0) (hd : d ∈ Ioo a b) (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ z ∈ Icc d b, 0 < δ z) ∧
      ∀ u v S, d ≤ u → v ≤ b → Block f δ u v S → |S + F v - F u| < ε := by
  have hq : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ, bound⟩ := (blockCriterion.mp (hF d hd)).2 _ hq
  have prefixBound (x P : ℝ) (hx : x ≤ b) (hp : Block f δ d x P) :
      |P + F x - F d| < ε / 2 := by
    rcases hx.eq_or_lt with he | hl
    · subst x
      rw [hb, add_zero]
      exact (bound P hp).trans (by linarith)
    obtain ⟨γ, hγ, tail⟩ := (blockCriterion.mp (hF x ⟨hd.1.trans_le hp.le, hl⟩)).2 _ hq
    obtain ⟨R, hr⟩ := existsBlock (f := f) (δ := fun z => min (δ z) (γ z))
      hl.le (fun z hz => lt_min (hδ z ⟨hp.le.trans hz.1, hz.2⟩) (hγ z hz))
    have h₁ := abs_lt.mp (bound _ (hp.append (hr.weaken (γ := δ) fun _ _ => min_le_left _ _)))
    have h₂ := abs_lt.mp (tail _ (hr.weaken (γ := γ) fun _ _ => min_le_right _ _))
    rw [abs_lt]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  refine ⟨δ, hδ, fun u v S hu hv hs => ?_⟩
  have hub := hs.le.trans hv
  obtain ⟨P, hp⟩ := existsBlock (f := f) (δ := δ) hu
    (fun z hz => hδ z ⟨hz.1, hz.2.trans hub⟩)
  have h₁ := abs_lt.mp (prefixBound u P hub hp)
  have h₂ := abs_lt.mp (prefixBound v _ hv (hp.append hs))
  rw [abs_lt]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem geometricCuts (hab : a < b) :
    ∃ c : ℕ → ℝ, c 0 = b ∧ StrictAnti c ∧ (∀ n, a < c n) ∧
      ∀ z ∈ Ioc a b, ∃ n, c (n + 1) < z ∧ z ≤ c n := by
  let c (n : ℕ) := a + (1 / 2 : ℝ) ^ n * (b - a)
  have hp := sub_pos.mpr hab
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hmul (n : ℕ) := mul_pos (pow_pos hq n) hp
  refine ⟨c, by unfold c; rw [pow_zero, one_mul]; ring, strictAnti_nat_of_succ_lt ?_, fun n =>
    lt_add_of_pos_right _ (hmul n), ?_⟩
  · intro n
    unfold c
    have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
      pow_lt_pow_right_of_lt_one₀ hq (by norm_num) (Nat.lt_succ_self n)
    linarith only [mul_lt_mul_of_pos_right hlt hp]
  · intro z hz
    obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one
      (div_pos (sub_pos.mpr hz.1) hp) ((div_le_one hp).mpr (sub_le_sub_right hz.2 a))
      hq (by norm_num)
    refine ⟨n, ?_, ?_⟩
    · unfold c
      linarith only [(lt_div_iff₀ hp).mp h₁]
    · unfold c
      linarith only [(div_le_iff₀ hp).mp h₂]

/-- Each cell starting in `(c (n+1), c n]` must have its tag in that
same band: the gauge at a tag is no larger than the distance to the
lower cut of its own band. The right endpoint can cross the upper cut. -/
private theorem bandGauge {c : ℕ → ℝ} (hc : StrictAnti c) (ha : ∀ n, a < c n)
    (cover : ∀ z ∈ Ioc a b, ∃ n, c (n + 1) < z ∧ z ≤ c n)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, ∀ z ∈ Icc (c (n + 1)) b, 0 < g n z)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ → ℝ, (∀ z ∈ Icc a b, 0 < δ z) ∧ δ a = r ∧
      (∀ z ∈ Ioc a b, δ z ≤ z - a) ∧
      ∀ (n : ℕ) (x y t : ℝ), c (n + 1) < x → x ≤ c n → y ≤ b →
        t ∈ Icc x y → y - x < δ t → y - x < g n t := by
  choose! j hj hk using cover
  let δ (z : ℝ) := if z = a then r else min (z - c (j z + 1)) (g (j z) z)
  have hval (z : ℝ) (hz : z ∈ Ioc a b) :
      δ z = min (z - c (j z + 1)) (g (j z) z) := if_neg hz.1.ne'
  refine ⟨δ, ?_, by simp [δ], ?_, ?_⟩
  · intro z hz
    rcases hz.1.eq_or_lt with he | hl
    · subst z
      simpa [δ] using hr
    · have hz' : z ∈ Ioc a b := ⟨hl, hz.2⟩
      rw [hval z hz']
      exact lt_min (sub_pos.mpr (hj z hz')) (hg _ z ⟨(hj z hz').le, hz.2⟩)
  · intro z hz
    rw [hval z hz]
    exact (min_le_left _ _).trans (sub_le_sub_left (ha _).le _)
  · intro n x y t hx hx' hy ht hw
    have ht' : t ∈ Ioc a b := ⟨((ha _).trans hx).trans_le ht.1, ht.2.trans hy⟩
    rw [hval t ht', lt_min_iff] at hw
    have hlow : c (j t + 1) < x := by linarith only [hw.1, ht.2]
    have he : j t = n := by
      rcases lt_trichotomy (j t) n with h | h | h
      · exact (hlow.not_ge (hx'.trans (hc.antitone (Nat.succ_le_of_lt h)))).elim
      · exact h
      · exact (hx.not_ge (ht.1.trans ((hk t ht').trans
          (hc.antitone (Nat.succ_le_of_lt h))))).elim
    rw [← he]
    exact hw.2

/-- Stop at the first vertex above `e`, or at the end. -/
private theorem peel (h : Block f δ u v S)
    (step : ∀ x y t, d < x → x ≤ e → y ≤ b → t ∈ Icc x y →
      y - x < δ t → y - x < γ t) (hu : d < u) (hv : v ≤ b) :
    ∃ w P R, (e < w ∨ w = v) ∧ Block f γ u w P ∧ Block f δ w v R ∧ S = P + R := by
  revert hu hv
  induction h with
  | nil => exact fun _ _ => ⟨_, _, _, Or.inr rfl, .nil _, .nil _, (zero_add _).symm⟩
  | @cons u x v t R hux ht hw rest ih =>
    intro hu hv
    rcases lt_or_ge e u with he | he
    · exact ⟨u, 0, _, Or.inl he, .nil _, .cons hux ht hw rest, (zero_add _).symm⟩
    obtain ⟨w, P, Q, hstop, hp, hq, hR⟩ := ih (hu.trans hux) hv
    refine ⟨w, _, Q, hstop, .cons hux ht (step u x t hu he (rest.le.trans hv) ht hw) hp,
      hq, ?_⟩
    rw [hR, add_assoc]

/-- One gauge works for *all* suffixes above `a`. The budget remaining
after the first `n` bands is `ε / 2^n`, independently of the number of
cells in any band. -/
theorem suffixGauge (hab : a < b) (hF : ∀ x ∈ Ioo a b, HasGaugeIntegral f x b (F x))
    (hb : F b = 0) (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ → ℝ, (∀ z ∈ Icc a b, 0 < δ z) ∧ δ a = r ∧
      (∀ z ∈ Ioc a b, δ z ≤ z - a) ∧
      ∀ u S, a < u → Block f δ u b S → |S - F u| ≤ ε := by
  obtain ⟨c, h₀, hc, ha, cover⟩ := geometricCuts hab
  let E (n : ℕ) := ε * (1 / 2 : ℝ) ^ n
  have hE (n : ℕ) : 0 < E n := mul_pos hε (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
  have hdiff (n : ℕ) : 0 < E n - E (n + 1) := by
    have he : E (n + 1) = E n / 2 := by unfold E; rw [pow_succ]; ring
    rw [he]
    linarith only [hE n]
  have hd (n : ℕ) : c (n + 1) ∈ Ioo a b :=
    ⟨ha _, (hc (Nat.succ_pos n)).trans_eq h₀⟩
  choose g hg bound using fun n => partialEstimate hF hb (hd n) (hdiff n)
  obtain ⟨δ, hδ, hδa, hnear, step⟩ := bandGauge hc ha cover hg hr
  refine ⟨δ, hδ, hδa, hnear, ?_⟩
  have estimate (n : ℕ) : ∀ u S, c n < u ∨ u = b → Block f δ u b S →
      |S - F u| ≤ ε - E n := by
    induction n with
    | zero =>
      intro u S hu hs
      have he : u = b := hu.resolve_left (by rw [h₀]; exact hs.le.not_gt)
      subst u
      rw [hs.eqZero rfl, hb]
      simp [E]
    | succ n ih =>
      intro u S hu hs
      rcases hu with hu | he
      · obtain ⟨v, P, R, stop, hp, hrest, hsum⟩ := peel hs (step n) hu le_rfl
        have h₁ := abs_lt.mp (bound n u v P hu.le hrest.le hp)
        have h₂ := abs_le.mp (ih v R stop hrest)
        rw [hsum, abs_le]
        constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
      · exact (ih u S (Or.inr he) hs).trans (by linarith only [hdiff n])
  intro u S hu hs
  obtain ⟨n, hn, _⟩ := cover u ⟨hu, hs.le⟩
  exact (estimate (n + 1) u S (Or.inl hn) hs).trans (sub_le_self _ (hE _).le)

end Bruckner.ElementaryRealAnalysis.Chapter08.GaugeBlocks
