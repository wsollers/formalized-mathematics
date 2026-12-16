import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.PerfectSets

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology Set
noncomputable section

theorem helper_gap_containment {a b : ℝ} {m : ℕ}
    (h : 1 / (3 : ℝ)^(m+1) < (b-a)/6) :
    ∃ k : ℤ, Ioo ((3*(k:ℝ)+1)/3^(m+1)) ((3*(k:ℝ)+2)/3^(m+1)) ⊆
      Ioo a b \ cantorSet := by
  let t : ℝ := 3^(m+1)
  have ht : 0 < t := by unfold t; positivity
  have he : 1 < (b-a)/6*t := (div_lt_iff₀ ht).mp h
  let k := ⌊a*t/3⌋ + 1
  have p : a*t/3 < (k:ℝ) := by simpa [k] using Int.lt_floor_add_one (a*t/3)
  have q : (k:ℝ) ≤ a*t/3 + 1 := by simpa [k] using add_le_add_left (Int.floor_le (a*t/3)) 1
  refine ⟨k, fun x hx => ⟨⟨lt_trans ?_ hx.1, lt_trans hx.2 ?_⟩,
    fun hc => helper_cantor_integer_gaps m x hc k hx⟩⟩
  · apply (lt_div_iff₀ ht).mpr
    linarith
  · apply (div_lt_iff₀ ht).mpr
    linarith
noncomputable abbrev IntegerIndexedGapInsideEverySegment := @helper_gap_containment

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
