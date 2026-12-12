import Abbott.UnderstandingAnalysis.Chapter01.Exercises13B

namespace Abbott.UnderstandingAnalysis.Chapter01

def RatiosBelowOne : Set ℝ := {x | ∃ m n : ℕ+, m < n ∧ x = (m : ℝ) / (n : ℝ)}
def SignedReciprocals : Set ℝ := {x | ∃ m n : ℕ+, x = (-1 : ℝ) ^ (m : ℕ) / (n : ℝ)}
def ThirdRatioSequence : Set ℝ := Set.range (fun n : ℕ+ => (n : ℝ) / (3 * (n : ℝ) + 1))
def PositivePairRatios : Set ℝ := {x | ∃ m n : ℕ+, x = (m : ℝ) / ((m : ℝ) + (n : ℝ))}

theorem RatioApproachesOne (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ+, 1 - ε < (n : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let n : ℕ+ := ⟨k + 1, by omega⟩
  have hn : 0 < (n : ℝ) := by positivity
  have hk' : 1 / (n : ℝ) < ε := by simpa [n] using hk
  have hh : 1 / ((n : ℝ) + 1) < ε :=
    lt_of_le_of_lt (one_div_le_one_div_of_le hn (by linarith)) hk'
  refine ⟨n, ?_⟩
  have he : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [he]; linarith

theorem exercise_1_3_8_a : IsGLB RatiosBelowOne 0 ∧ IsLUB RatiosBelowOne 1 := by
  have hlo : (0 : ℝ) ∈ lowerBounds RatiosBelowOne := by
    rintro x ⟨m, n, _, rfl⟩; positivity
  have hup : (1 : ℝ) ∈ upperBounds RatiosBelowOne := by
    rintro x ⟨m, n, hmn, rfl⟩
    apply (div_le_one (by positivity : (0 : ℝ) < n)).2
    exact_mod_cast hmn.le
  constructor
  · apply (exercise_1_3_1_b _ _ hlo).2
    intro ε hε
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall ε hε
    have hn0 : (0 : ℝ) < n := by positivity
    refine ⟨1 / ((n : ℝ) + 1), ?_, ?_⟩
    · refine ⟨1, n + 1, ?_, ?_⟩
      · have := n.pos; change 1 < (n : ℕ) + 1; omega
      · simp
    · simpa using lt_of_le_of_lt (one_div_le_one_div_of_le hn0 (by linarith)) hn
  · apply (lemma_1_3_8 _ _ hup).2
    intro ε hε
    obtain ⟨n, hn⟩ := RatioApproachesOne ε hε
    refine ⟨(n : ℝ) / ((n : ℝ) + 1), ⟨n, n + 1, ?_, ?_⟩, hn⟩
    · change (n : ℕ) < (n : ℕ) + 1; omega
    · simp
abbrev ProperPositiveRatiosInfimumAndSupremum := exercise_1_3_8_a

theorem exercise_1_3_8_b : IsGLB SignedReciprocals (-1) ∧ IsLUB SignedReciprocals 1 := by
  have hbounds (x : ℝ) (hx : x ∈ SignedReciprocals) : -1 ≤ x ∧ x ≤ 1 := by
    obtain ⟨m, n, rfl⟩ := hx
    have hn := example_P029L028 n
    have hp : 0 ≤ 1 / (n : ℝ) := by positivity
    rcases Nat.even_or_odd (m : ℕ) with hm | hm
    · rw [hm.neg_one_pow]; exact ⟨by linarith, hn⟩
    · rw [hm.neg_one_pow, neg_div]; constructor <;> linarith
  have hlo : (-1 : ℝ) ∈ SignedReciprocals := ⟨1, 1, by norm_num⟩
  have hhi : (1 : ℝ) ∈ SignedReciprocals := ⟨2, 1, by norm_num⟩
  exact ⟨⟨fun x hx => (hbounds x hx).1, fun _ hb => hb hlo⟩,
    ⟨fun x hx => (hbounds x hx).2, fun _ hb => hb hhi⟩⟩
abbrev SignedReciprocalsInfimumAndSupremum := exercise_1_3_8_b

theorem exercise_1_3_8_c : IsGLB ThirdRatioSequence (1 / 4) ∧ IsLUB ThirdRatioSequence (1 / 3) := by
  have hlow : (1 / 4 : ℝ) ∈ lowerBounds ThirdRatioSequence := by
    rintro x ⟨n, rfl⟩
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ) + 1)).2
    linarith
  have hupp : (1 / 3 : ℝ) ∈ upperBounds ThirdRatioSequence := by
    rintro x ⟨n, rfl⟩
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ) + 1)).2
    linarith
  constructor
  · exact ⟨hlow, fun b hb => hb (show (1 / 4 : ℝ) ∈ ThirdRatioSequence from ⟨1, by norm_num⟩)⟩
  · apply (lemma_1_3_8 _ _ hupp).2
    intro ε hε
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall ε hε
    have hn0 : (0 : ℝ) < n := by positivity
    have he : 1 / 3 - (n : ℝ) / (3 * (n : ℝ) + 1) = 1 / (3 * (3 * (n : ℝ) + 1)) := by
      field_simp; ring
    have hh : 1 / (3 * (3 * (n : ℝ) + 1)) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le hn0 (by linarith)) hn
    refine ⟨(n : ℝ) / (3 * (n : ℝ) + 1), Set.mem_range_self n, ?_⟩
    rw [← he] at hh
    linarith
abbrev ThirdRatioInfimumAndSupremum := exercise_1_3_8_c

theorem exercise_1_3_8_d : IsGLB PositivePairRatios 0 ∧ IsLUB PositivePairRatios 1 := by
  have hl : (0 : ℝ) ∈ lowerBounds PositivePairRatios := by
    rintro x ⟨m, n, rfl⟩; positivity
  have hu : (1 : ℝ) ∈ upperBounds PositivePairRatios := by
    rintro x ⟨m, n, rfl⟩
    apply (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + n)).2
    have hp : (0 : ℝ) < n := by positivity
    linarith
  constructor
  · apply (exercise_1_3_1_b _ _ hl).2
    intro ε hε
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall ε hε
    have hn0 : (0 : ℝ) < n := by positivity
    refine ⟨1 / (1 + (n : ℝ)), ⟨1, n, by simp⟩, ?_⟩
    simpa using lt_of_le_of_lt (one_div_le_one_div_of_le hn0 (by linarith : (n : ℝ) ≤ 1 + n)) hn
  · apply (lemma_1_3_8 _ _ hu).2
    intro ε hε
    obtain ⟨n, hn⟩ := RatioApproachesOne ε hε
    exact ⟨(n : ℝ) / ((n : ℝ) + 1), ⟨n, 1, by simp⟩, hn⟩
abbrev PositivePairRatiosInfimumAndSupremum := exercise_1_3_8_d

end Abbott.UnderstandingAnalysis.Chapter01
