import Abbott.UnderstandingAnalysis.Chapter02.AlternatingSeries
import Abbott.UnderstandingAnalysis.Chapter02.GeometricSeries
import Abbott.UnderstandingAnalysis.Chapter02.SeriesComparison

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem AlternatingTermAbs (a : ℕ+ → ℝ) (n : ℕ+) : |AlternatingTerm a n|=|a n| := by
  simp [AlternatingTerm,abs_mul,abs_pow]

theorem theorem_P086L087 : ConditionallyConvergentSeries (AlternatingTerm (fun n : ℕ+ => 1/(n:ℝ))) := by
  constructor
  · apply theorem_2_7_7 _ _ PositiveReciprocalTendstoZero
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hij
  · intro h
    apply example_2_4_5
    have he : (fun n => |AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ)) n|)=
        fun n : ℕ+ => 1/(n:ℝ) := by
      funext n; rw [AlternatingTermAbs,abs_of_pos (by positivity)]
    change ConvergentSeries _ at h
    rw [he] at h
    exact h
abbrev AlternatingHarmonicSeriesIsConditionallyConvergent := theorem_P086L087

theorem theorem_P086L115_i : AbsolutelyConvergentSeries (AlternatingTerm (fun n : ℕ+ => 1/(n:ℝ)^2)) := by
  have he : (fun n => |AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ)^2) n|)=
      fun n : ℕ+ => 1/(n:ℝ)^2 := by
    funext n; rw [AlternatingTermAbs,abs_of_pos (by positivity)]
  change ConvergentSeries _
  rw [he]
  obtain ⟨L,_,hL⟩ := example_2_4_4
  exact ⟨L,hL⟩
abbrev AlternatingReciprocalSquaresConvergeAbsolutely := theorem_P086L115_i

theorem ReciprocalPowersTwoSummable : Summable (fun n : ℕ+ => 1/(2:ℝ)^(n:ℕ)) := by
  apply (Equiv.summable_iff (f := fun n : ℕ+ => 1/(2:ℝ)^(n:ℕ)) Equiv.pnatEquivNat.symm).1
  have ht := (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)).mul_left (1/2)
  convert ht using 1
  · rfl
  · funext n
    simp [Equiv.pnatEquivNat_symm_apply,Nat.succPNat_coe,pow_succ,div_eq_mul_inv]

theorem theorem_P086L115_ii : AbsolutelyConvergentSeries (fun n : ℕ+ => 1/(2:ℝ)^(n:ℕ)) :=
  (AbsoluteConvergenceIffSummable _).2 ReciprocalPowersTwoSummable
abbrev GeometricHalvesConvergeAbsolutely := theorem_P086L115_ii

theorem theorem_P086L115_iii : AbsolutelyConvergentSeries
    (AlternatingTerm (fun n : ℕ+ => 1/(2:ℝ)^(n:ℕ))) := by
  change ConvergentSeries _
  have he : (fun n => |AlternatingTerm (fun k : ℕ+ => 1/(2:ℝ)^(k:ℕ)) n|)=
      fun n : ℕ+ => 1/(2:ℝ)^(n:ℕ) := by
    funext n; rw [AlternatingTermAbs,abs_of_pos (by positivity)]
  rw [he]
  exact SummableConvergentSeries _ ReciprocalPowersTwoSummable
abbrev AlternatingGeometricHalvesConvergeAbsolutely := theorem_P086L115_iii

def definition_2_7_9 (a b : ℕ+ → ℝ) : Prop := ∃ e : ℕ+ ≃ ℕ+, ∀ n,b (e n)=a n
abbrev IsSeriesRearrangement := definition_2_7_9

theorem SummableOrderedSumIffHasSum (a : ℕ+ → ℝ) (ha : Summable a) (L : ℝ) :
    OrderedSeriesSum a L ↔ HasSum a L := by
  constructor
  · intro h
    have he : L=∑' n,a n := tendsto_nhds_unique h (HasSumOrderedSeries a _ ha.hasSum)
    rw [he]
    exact ha.hasSum
  · exact HasSumOrderedSeries a L

theorem theorem_2_7_10 (a b : ℕ+ → ℝ) (ha : AbsolutelyConvergentSeries a)
    (L : ℝ) (hL : OrderedSeriesSum a L) (hr : IsSeriesRearrangement a b) : OrderedSeriesSum b L := by
  obtain ⟨e,he⟩ := hr
  have hs := (SummableOrderedSumIffHasSum a ((AbsoluteConvergenceIffSummable a).1 ha) L).1 hL
  have heq : b ∘ e=a := funext he
  have hsum : HasSum b L := (Equiv.hasSum_iff (f := b) e).1 (heq ▸ hs)
  exact HasSumOrderedSeries b L hsum
abbrev AbsoluteConvergenceMakesRearrangementsPreserveTheSum := theorem_2_7_10

end Abbott.UnderstandingAnalysis.Chapter02
