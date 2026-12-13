import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter02.CountableEnumeration
import Bruckner.ElementaryRealAnalysis.Chapter04.CompactSequencesExercises

/-! §5.2.6. The book's Dirichlet function has a special value at zero.
`Rat.den` is the *reduced* denominator. Its threshold sets include 1. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology
open Chapter04 (RationalPoints)

noncomputable section

def p319_l13 (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / Chapter04.note_4_5_1.choose x

abbrev DirichletOnUnitInterval := p319_l13

theorem p319_l15 :
    DirichletOnUnitInterval 0 = 0 ∧
    (∀ x : ℝ, Irrational x → DirichletOnUnitInterval x = 0) ∧
    ∀ q : ℚ, (q : ℝ) ≠ 0 → DirichletOnUnitInterval q = 1 / (q.den : ℝ) := by
  obtain ⟨hi, hq⟩ := Chapter04.note_4_5_1.choose_spec
  refine ⟨by simp [DirichletOnUnitInterval, p319_l13], ?_, ?_⟩
  · intro x hx
    simp [DirichletOnUnitInterval, p319_l13, hi x hx]
  intro q hn
  simp only [DirichletOnUnitInterval, p319_l13, if_neg hn, hq]

abbrev DirichletValuesByReducedDenominator := p319_l15

theorem p319_l20_obstruction : (0 : ℝ) ∈ RationalPoints ∩ Icc (0 : ℝ) 1 ∧
    ¬ 0 < DirichletOnUnitInterval 0 := by
  exact ⟨⟨⟨0, Rat.cast_zero⟩, le_rfl, zero_le_one⟩, not_lt.mpr p319_l15.1.le⟩

abbrev RationalZeroIsNotAPositiveSpike := p319_l20_obstruction

theorem p319_l20_corrected (x : ℝ) :
    0 ≤ DirichletOnUnitInterval x ∧
    (0 < DirichletOnUnitInterval x ↔ x ∈ RationalPoints ∧ x ≠ 0) := by
  by_cases hx : x = 0
  · subst x; simp [p319_l15.1]
  by_cases hr : x ∈ RationalPoints
  · obtain ⟨q, rfl⟩ := hr
    have hp : 0 < DirichletOnUnitInterval q := by
      rw [p319_l15.2.2 q hx]
      exact one_div_pos.mpr (Nat.cast_pos.mpr q.den_pos)
    exact ⟨hp.le, iff_of_true hp ⟨⟨q, rfl⟩, hx⟩⟩
  simp [p319_l15.2.1 x hr, hr]

abbrev PositiveSpikesExactlyAtNonzeroRationals := p319_l20_corrected

abbrev p319_l23 (q : ℕ) :=
  {x ∈ Icc (0 : ℝ) 1 | 1 / (q : ℝ) ≤ DirichletOnUnitInterval x}

abbrev DirichletThreshold := p319_l23

theorem p319_l25 (q : ℕ) (hq : 0 < q) : (DirichletThreshold q).Finite := by
  refine ((Chapter02.p060_l16 (q + q)).image ((↑) : ℚ → ℝ)).subset ?_
  intro x hx
  obtain ⟨⟨hx₀, hx₁⟩, h⟩ := hx
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨⟨r, rfl⟩, hn⟩ := (p319_l20_corrected x).2.mp ((one_div_pos.mpr hq').trans_le h)
  rw [p319_l15.2.2 r hn] at h
  have hd : r.den ≤ q := Nat.cast_le.mp (le_of_one_div_le_one_div hq' h)
  have he : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
      congrArg (fun a : ℚ => (a : ℝ)) (Rat.mul_den_eq_num r)
  have hn₀ : 0 ≤ (r.num : ℝ) := by
    rw [← he]
    exact mul_nonneg hx₀ (Nat.cast_nonneg _)
  have hn₁ : (r.num : ℝ) ≤ r.den := by
    rw [← he]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hx₁
  have h₀ : 0 ≤ r.num := by exact_mod_cast hn₀
  have h₁ : r.num ≤ (r.den : ℤ) := by exact_mod_cast hn₁
  refine ⟨r, ?_, rfl⟩
  change r.num.natAbs + r.den ≤ q + q
  omega

abbrev FiniteDirichletSuperlevelSets := p319_l25

theorem p319_l24_obstruction :
    ¬ ∀ q : ℕ, 0 < q → (DirichletThreshold q).ncard ≤ q * (q - 1) / 2 := by
  intro h
  have hm : (1 : ℝ) ∈ DirichletThreshold 1 := by
    have he := p319_l15.2.2 1 (by norm_num)
    norm_num at he
    exact ⟨⟨zero_le_one, le_rfl⟩, by norm_num [he]⟩
  have hp := (Set.ncard_pos (p319_l25 1 Nat.one_pos)).mpr ⟨1, hm⟩
  have hb := h 1 Nat.one_pos
  norm_num at hb
  omega

abbrev FirstThresholdExceedsPrintedBound := p319_l24_obstruction

theorem p319_l26 (x : ℝ) (q : ℕ) (hq : 0 < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Icc (0 : ℝ) 1, y ≠ x → |y - x| < δ →
      0 ≤ DirichletOnUnitInterval y ∧ DirichletOnUnitInterval y < 1 / (q : ℝ) := by
  have he : (DirichletThreshold q)ᶜ ∈ 𝓝[≠] x :=
    nhdsNE_le_cofinite x (p319_l25 q hq).compl_mem_cofinite
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, fun y hy hn hd => ⟨(p319_l20_corrected y).1, ?_⟩⟩
  have hu : y ∈ U := hs (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
  exact lt_of_not_ge fun h => hsub ⟨hu, hn⟩ ⟨hy, h⟩

abbrev DeletedIntervalAvoidsDirichletSpikes := p319_l26

private theorem unitAccumulation {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ∈ derivedSet (Icc (0 : ℝ) 1) := by
  rwa [(Chapter04.example_4_6_2 (zero_lt_one : (0 : ℝ) < 1)).2]

theorem p319_l30 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto DirichletOnUnitInterval (𝓝[Icc 0 1 \ {x}] x) (𝓝 0) := by
  apply (definition_5_1 (unitAccumulation hx) _ _).mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, h⟩ := p319_l26 x (n + 1) (Nat.succ_pos n)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hn' hd
  obtain ⟨h₀, h₁⟩ := h y hy hn' hd
  rw [sub_zero, abs_of_nonneg h₀]
  rw [Nat.cast_add, Nat.cast_one] at h₁
  exact h₁.trans hn

abbrev DirichletLimitZeroIncludingEndpoints := p319_l30

theorem p320_l04_corrected (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) x ↔ Irrational x ∨ x = 0 := by
  haveI := (p285_l11 _ _).mp (unitAccumulation hx)
  rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt]
  constructor
  · intro hc
    have he := tendsto_nhds_unique hc (p319_l30 x hx)
    by_cases hr : x ∈ RationalPoints
    · right
      by_contra hn
      exact ((p319_l20_corrected x).2.mpr ⟨hr, hn⟩).ne he.symm
    exact .inl hr
  · rintro (h | rfl)
    · rw [p319_l15.2.1 x h]
      exact p319_l30 x hx
    rw [p319_l15.1]
    exact p319_l30 0 hx

abbrev DirichletContinuousAtIrrationalsAndZero := p320_l04_corrected

theorem p320_l04_obstruction :
    (0 : ℝ) ∈ RationalPoints ∧ ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) 0 := by
  exact ⟨⟨0, Rat.cast_zero⟩, (p320_l04_corrected 0 ⟨le_rfl, zero_le_one⟩).mpr (.inr rfl)⟩

abbrev DirichletContinuousAtRationalEndpoint := p320_l04_obstruction

theorem p320_l06 (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∃ x ∈ Ioo a b, ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) x) ∧
    (∃ y ∈ Ioo a b, ¬ ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) y) := by
  obtain ⟨⟨y, hy, hyr⟩, ⟨x, hx, hxi⟩⟩ := Chapter04.example_4_2_5.2 a b hab
  have hsub : Ioo a b ⊆ Icc 0 1 :=
    fun _ h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩
  refine ⟨⟨x, hx, (p320_l04_corrected x (hsub hx)).mpr (.inl hxi)⟩, y, hy, ?_⟩
  intro hc
  rcases (p320_l04_corrected y (hsub hy)).mp hc with hi | he
  · exact hi hyr
  exact (ha.trans_lt hy.1).ne' he

abbrev BothContinuityBehaviorsInEveryUnitSubinterval := p320_l06

end
end Bruckner.ElementaryRealAnalysis.Chapter05
