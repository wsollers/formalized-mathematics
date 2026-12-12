import Abbott.UnderstandingAnalysis.Chapter01.Consequences
import Mathlib.Analysis.SpecificLimits.Normed

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def definition_P051L009 (n : ℕ+) : ℝ := (-1) ^ ((n : ℕ)+1) / (n : ℝ)
noncomputable abbrev AlternatingHarmonicTerm := definition_P051L009

/-- Internal index k represents the source term k+1; the argument counts terms. -/
noncomputable def definition_P051L024 (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ)^k * (1 / ((k:ℝ)+1))
noncomputable abbrev AlternatingPartialSum := definition_P051L024

theorem AlternatingTermIndexBridge (k : ℕ) :
    AlternatingHarmonicTerm k.succPNat = (-1 : ℝ)^k * (1 / ((k:ℝ)+1)) := by
  simp [AlternatingHarmonicTerm,definition_P051L009,pow_add,div_eq_mul_inv]

theorem theorem_P051L026 :
    AlternatingPartialSum 1 = 1 ∧ AlternatingPartialSum 2 = 1/2 ∧
    AlternatingPartialSum 3 = 5/6 ∧ AlternatingPartialSum 4 = 7/12 := by
  norm_num [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ]
abbrev FirstAlternatingHarmonicPartialSums := theorem_P051L026

theorem ReciprocalSuccAntitone : Antitone (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hij 1

theorem ReciprocalSuccTendstoZero : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) := by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem theorem_P051L052 : ∃ S : ℝ, Tendsto AlternatingPartialSum atTop (𝓝 S) :=
  ReciprocalSuccAntitone.tendsto_alternating_series_of_tendsto_zero ReciprocalSuccTendstoZero
abbrev AlternatingHarmonicPartialSumsConverge := theorem_P051L052

theorem AlternatingEvenStep (n : ℕ) :
    AlternatingPartialSum (2*(n+1)) = AlternatingPartialSum (2*n) +
      1/(((2*n:ℕ):ℝ)+1) - 1/(((2*n:ℕ):ℝ)+2) := by
  rw [show 2*(n+1)=2*n+1+1 by omega]
  simp [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ,pow_add]
  ring

theorem AlternatingOddStep (n : ℕ) :
    AlternatingPartialSum (2*(n+1)+1) = AlternatingPartialSum (2*n+1) -
      1/(((2*n:ℕ):ℝ)+2) + 1/(((2*n:ℕ):ℝ)+3) := by
  rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega]
  simp [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ,pow_add]
  ring

theorem theorem_P051L027 :
    StrictMono (fun n : ℕ => AlternatingPartialSum (2*n)) ∧
    StrictAnti (fun n : ℕ => AlternatingPartialSum (2*n+1)) := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    rw [AlternatingEvenStep]
    have h : (1:ℝ)/(((2*n:ℕ):ℝ)+2) < 1/(((2*n:ℕ):ℝ)+1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  · apply strictAnti_nat_of_succ_lt
    intro n
    rw [AlternatingOddStep]
    have h : (1:ℝ)/(((2*n:ℕ):ℝ)+3) < 1/(((2*n:ℕ):ℝ)+2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
abbrev EvenPartialSumsIncreaseAndOddPartialSumsDecrease := theorem_P051L027

theorem AlternatingLimitBrackets (S : ℝ) (hS : Tendsto AlternatingPartialSum atTop (𝓝 S))
    (k : ℕ) : AlternatingPartialSum (2*k) ≤ S ∧ S ≤ AlternatingPartialSum (2*k+1) :=
  ⟨ReciprocalSuccAntitone.alternating_series_le_tendsto hS k,
    ReciprocalSuccAntitone.tendsto_le_alternating_series hS k⟩

theorem theorem_P051L053 (S : ℝ) (hS : Tendsto AlternatingPartialSum atTop (𝓝 S)) :
    7/12 < S ∧ S < 5/6 := by
  have h6 := (AlternatingLimitBrackets S hS 3).1
  have h5 := (AlternatingLimitBrackets S hS 2).2
  norm_num [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ] at h6 h5
  constructor <;> linarith
abbrev AlternatingHarmonicLimitBetweenInitialBounds := theorem_P051L053

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theorem_P051L054 (S : ℝ) (hS : Tendsto AlternatingPartialSum atTop (𝓝 S)) :
    |S - 69/100| < 1/200 := by
  have hlo := (AlternatingLimitBrackets S hS 150).1
  have hhi := (AlternatingLimitBrackets S hS 150).2
  norm_num [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ] at hlo
  norm_num [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ] at hhi
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
abbrev AlternatingHarmonicLimitRoundsToPointSixNine := theorem_P051L054

theorem theorem_P052L008 : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
  convert hasSum_geometric_of_abs_lt_one (r := (1/2:ℝ)) (by norm_num) using 1 <;> norm_num
abbrev PositiveGeometricSeriesSumsToTwo := theorem_P052L008

theorem theorem_P052L084 : HasSum (fun n : ℕ => (-1/2 : ℝ)^n) (2/3) := by
  convert hasSum_geometric_of_abs_lt_one (r := (-1/2:ℝ)) (by norm_num) using 1 <;> norm_num
abbrev AlternatingGeometricSeriesSumsToTwoThirds := theorem_P052L084

theorem theorem_P054L015 :
    HasSum (fun n : ℕ => (-1:ℝ)^(2*n+1)+(-1:ℝ)^(2*n+2)) 0 := by
  simpa [pow_add] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)
abbrev PairingGrandiSeriesGivesZero := theorem_P054L015

theorem theorem_P054L017 :
    HasSum (fun n : ℕ => if n=0 then (-1:ℝ) else (-1:ℝ)^(2*n)+(-1:ℝ)^(2*n+1)) (-1) := by
  convert hasSum_ite_eq (0 : ℕ) (-1 : ℝ) using 1
  ext n
  simp [pow_add]
abbrev ShiftedPairingGrandiSeriesGivesMinusOne := theorem_P054L017

end Abbott.UnderstandingAnalysis.Chapter02
