import Bruckner.ElementaryRealAnalysis.Chapter06.Density
import Bruckner.ElementaryRealAnalysis.Chapter06.OscillationCore
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Instances.Irrational

/-! Example 6.23 and its oscillation on p. 380. The enumeration is arbitrary
and repetition-free; position `k : ℕ` represents the book's `q_{k+1}`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set OscillationBounds
open scoped ENNReal Topology

noncomputable section

def example_6_23_function (q : ℕ ≃ ℚ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, (q k : ℝ) = x then 1 / ((h.choose : ℝ) + 1) else 0

abbrev EnumeratedRationalSpikes := example_6_23_function

theorem example_6_23_rational (q : ℕ ≃ ℚ) (k : ℕ) :
    EnumeratedRationalSpikes q (q k) = 1 / ((k : ℝ) + 1) := by
  have h : ∃ j : ℕ, (q j : ℝ) = (q k : ℝ) := ⟨k, rfl⟩
  have he : h.choose = k := q.injective (Rat.cast_injective h.choose_spec)
  simp only [EnumeratedRationalSpikes, example_6_23_function, dif_pos h, he]

abbrev SpikeHeightAtEnumeratedRational := example_6_23_rational

theorem example_6_23_irrational (q : ℕ ≃ ℚ) {x : ℝ} (hx : Irrational x) :
    EnumeratedRationalSpikes q x = 0 := by
  have h : ¬ ∃ k : ℕ, (q k : ℝ) = x := fun ⟨k, hk⟩ => hx ⟨q k, hk⟩
  simp only [EnumeratedRationalSpikes, example_6_23_function, dif_neg h]

abbrev SpikeHeightAtIrrational := @example_6_23_irrational

theorem p399_l36_density : DenseIn {x : ℝ | Irrational x} univ :=
  (p375_l04 _).1.mp dense_irrational

abbrev IrrationalsDenseInTheRealLine := p399_l36_density

theorem p399_l36 {f : ℝ → ℝ} {x : ℝ} (hf : ∀ y : ℝ, Irrational y → f y = 0)
    (hc : ContinuousAt f x) : f x = 0 := by
  by_contra h
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc (dist 0 (f x)) (dist_pos.mpr (Ne.symm h))
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (p399_l36_density (mem_univ x)) δ hδ
  rw [dist_comm] at hd
  have ht := hb hd
  rw [hf y hy] at ht
  exact lt_irrefl _ ht

abbrev VanishingOnIrrationalsForcesZeroAtContinuityPoints := @p399_l36

theorem p399_l37 (q : ℕ ≃ ℚ) (r : ℚ) : ¬ ContinuousAt (EnumeratedRationalSpikes q) (r : ℝ) := by
  obtain ⟨k, rfl⟩ := q.surjective r
  intro hc
  have hz := p399_l36 (fun _ hy => example_6_23_irrational q hy) hc
  rw [example_6_23_rational] at hz
  have hp : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  exact (one_div_pos.mpr hp).ne' hz

abbrev RationalSpikesDiscontinuousAtEveryRational := p399_l37

/-- A point outside the first `n` positions has a neighborhood missing
that prefix. This also applies to the rational in position `n` itself. -/
theorem p399_l38 (q : ℕ ≃ ℚ) (n : ℕ) {x : ℝ} (hx : ∀ i < n, (q i : ℝ) ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i < n, δ ≤ |(q i : ℝ) - x|) ∧
      ∀ y ∈ Ioo (x - δ) (x + δ),
        (Irrational y ∨ ∃ j : ℕ, n ≤ j ∧ y = (q j : ℝ)) ∧
        EnumeratedRationalSpikes q y ∈ Icc 0 (1 / ((n : ℝ) + 1)) := by
  let A := (fun i : ℕ => (q i : ℝ)) '' {i | i < n}
  have ha : A.Finite := (finite_lt_nat n).image _
  have hxa : x ∈ Aᶜ := by
    rintro ⟨i, hi, h⟩
    exact hx i hi h
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (ha.isClosed.isOpen_compl.mem_nhds hxa)
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro i hi
    rw [← Real.dist_eq]
    exact le_of_not_gt fun hd => hs (Metric.mem_ball.mpr hd) ⟨i, hi, rfl⟩
  · intro y hy
    rw [← Real.ball_eq_Ioo] at hy
    have hp : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    by_cases h : Irrational y
    · rw [example_6_23_irrational q h]
      exact ⟨Or.inl h, le_rfl, (one_div_pos.mpr hp).le⟩
    obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational h
    obtain ⟨j, rfl⟩ := q.surjective r
    have hj : n ≤ j := le_of_not_gt fun hlt => hs hy ⟨j, hlt, rfl⟩
    have hle : (n : ℝ) + 1 ≤ (j : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hj) _
    rw [example_6_23_rational]
    exact ⟨Or.inr ⟨j, hj, rfl⟩, (one_div_pos.mpr (hp.trans_le hle)).le,
      one_div_le_one_div_of_le hp hle⟩

abbrev RationalPrefixAvoidanceAndTailHeightBound := @p399_l38

theorem p399_l40 (q : ℕ ≃ ℚ) {x : ℝ} (hx : Irrational x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Ioo (x - δ) (x + δ),
        |EnumeratedRationalSpikes q y - EnumeratedRationalSpikes q x| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, _, hb⟩ := p399_l38 q (n + 1) (x := x) (fun i _ hi => hx ⟨q i, hi⟩)
  refine ⟨n, hn, δ, hδ, fun y hy => ?_⟩
  obtain ⟨hl, hr⟩ := (hb y hy).2
  rw [example_6_23_irrational q hx, sub_zero, abs_of_nonneg hl]
  exact hr.trans (one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (add_le_add_left (Nat.cast_le.mpr (Nat.le_succ n)) _))

abbrev SmallRationalSpikeDifferencesNearIrrationals := @p399_l40

theorem example_6_23 (q : ℕ ≃ ℚ) (x : ℝ) :
    ContinuousAt (EnumeratedRationalSpikes q) x ↔ Irrational x := by
  constructor
  · intro hc
    rintro ⟨r, rfl⟩
    exact p399_l37 q r hc
  · intro hx
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨_, hn, δ, hδ, hb⟩ := p399_l40 q hx hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    rw [← Real.ball_eq_Ioo] at hb
    rw [Real.dist_eq]
    exact (hb y (Metric.mem_ball.mpr hy)).trans_lt hn

abbrev EnumeratedSpikesContinuousExactlyAtIrrationals := example_6_23

theorem p399_l27 : ∃ f : ℝ → ℝ, ∀ x : ℝ, ContinuousAt f x ↔ Irrational x :=
  ⟨EnumeratedRationalSpikes (Denumerable.eqv ℚ).symm, example_6_23 _⟩

abbrev IrrationalsAreAContinuitySet := p399_l27

theorem p402_l04 (q : ℕ ≃ ℚ) :
    (∀ k : ℕ, OscillationWithin (EnumeratedRationalSpikes q) univ (q k) =
      ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∧
    ∀ x : ℝ, Irrational x → OscillationWithin (EnumeratedRationalSpikes q) univ x = 0 := by
  refine ⟨fun k => le_antisymm ?_ ?_, fun x hx =>
    (theorem_6_25 (mem_univ x)).mp ((example_6_23 q x).mpr hx).continuousWithinAt⟩
  · obtain ⟨δ, hδ, _, hb⟩ := p399_l38 q k (x := (q k : ℝ))
      (fun i hi he => hi.ne (q.injective (Rat.cast_injective he)))
    refine (le_interval (EnumeratedRationalSpikes q) univ (q k) hδ).trans ?_
    have hsub : EnumeratedRationalSpikes q '' (univ ∩ Ioo ((q k : ℝ) - δ) ((q k : ℝ) + δ)) ⊆
        Icc 0 (1 / ((k : ℝ) + 1)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hb y hy.2).2
    simpa only [Real.ediam_Icc, sub_zero] using Metric.ediam_mono hsub
  · refine le_iInf₂ fun δ hδ => ?_
    have hx := center_mem (q k : ℝ) hδ
    obtain ⟨y, hy, hl, hr⟩ := exists_irrational_btwn (hx.1.trans hx.2)
    have hm : (q k : ℝ) ∈ univ ∩ Ioo ((q k : ℝ) - δ) ((q k : ℝ) + δ) :=
      ⟨mem_univ _, hx⟩
    have hb := pair_le (EnumeratedRationalSpikes q) hm
      (show y ∈ univ ∩ Ioo ((q k : ℝ) - δ) ((q k : ℝ) + δ) from ⟨mem_univ _, hl, hr⟩)
    have hp : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    rw [edist_dist, Real.dist_eq, example_6_23_rational, example_6_23_irrational q hy,
      sub_zero, abs_of_pos (one_div_pos.mpr hp)] at hb
    exact hb

abbrev OscillationOfEnumeratedRationalSpikes := p402_l04

end

end Bruckner.ElementaryRealAnalysis.Chapter06
