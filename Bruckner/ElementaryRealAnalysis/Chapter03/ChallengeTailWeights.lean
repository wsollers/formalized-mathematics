import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! §3.12.15. Superimpose unit masses spread uniformly over long initial blocks. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem exercise_3_12_15 {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, Antitone b ∧ (¬ ∃ s, OrderedSum b s) ∧
      ∃ t, OrderedSum (fun i => |a i * b i|) t := by
  have hav : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, |a i|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ha.abs.cesaro
  let g := fun k : ℕ => (1 / 2 : ℝ) ^ k
  have hg : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hex (k : ℕ) : ∃ n : ℕ, 0 < n ∧ (n : ℝ)⁻¹ ≤ g k ∧
      (n : ℝ)⁻¹ * (∑ i ∈ range n, |a i|) ≤ g k := by
    have hp : 0 < g k := by dsimp [g]; positivity
    have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    obtain ⟨n, hn, hi, hm⟩ := ((eventually_gt_atTop 0).and
      ((ht.eventually (gt_mem_nhds hp)).and (hav.eventually (gt_mem_nhds hp)))).exists
    exact ⟨n, hn, hi.le, hm.le⟩
  choose N hN using hex
  let f := fun k i : ℕ => if i < N k then (N k : ℝ)⁻¹ else 0
  let b := fun i => ∑' k, f k i
  have hf (k i : ℕ) : 0 ≤ f k i := by dsimp [f]; split <;> positivity
  have hcol (i : ℕ) : Summable (fun k => f k i) := by
    refine Summable.of_nonneg_of_le (fun k => hf k i) ?_ hg
    intro k
    dsimp [f]
    split
    · exact (hN k).2.1
    · dsimp [g]; positivity
  have hb (i : ℕ) : 0 ≤ b i := tsum_nonneg (fun k => hf k i)
  have row (k : ℕ) (w : ℕ → ℝ) :
      HasSum (fun i => w i * f k i) ((N k : ℝ)⁻¹ * ∑ i ∈ range (N k), w i) := by
    have h : (N k : ℝ)⁻¹ * (∑ i ∈ range (N k), w i) =
        ∑ i ∈ range (N k), w i * f k i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [mul_comm]; simp [f, mem_range.mp hi]
    rw [h]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp [f, show ¬ i < N k from fun h => hi (mem_range.mpr h)]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i j hij
    refine (hcol j).tsum_le_tsum (fun k => ?_) (hcol i)
    by_cases h : j < N k
    · simp [f, h, lt_of_le_of_lt hij h]
    · simpa [f, h] using hf k i
  · rintro ⟨s, hs⟩
    have hbs := ((hasSum_iff_tendsto_nat_of_nonneg hb s).mpr hs).summable
    have hprod : Summable (fun p : ℕ × ℕ => f p.2 p.1) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f p.2 p.1)
        (fun p => hf p.2 p.1)).mpr ⟨hcol, hbs⟩
    have hrows : Summable (fun k => ∑' i, f k i) :=
      ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f p.1 p.2)
        (fun p => hf p.1 p.2)).mp hprod.prod_symm).2
    have hmass (k : ℕ) : ∑' i, f k i = 1 := by
      have hn : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN k).1.ne'
      simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn]
        using (row k (fun _ => 1)).tsum_eq
    have hconst : Summable (fun _ : ℕ => (1 : ℝ)) := by simpa only [hmass] using hrows
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
      (p149_l27 hconst.hasSum.tendsto_sum_nat))
  · let F := fun p : ℕ × ℕ => |a p.2| * f p.1 p.2
    have hF : 0 ≤ F := fun p => mul_nonneg (abs_nonneg _) (hf _ _)
    have hprod : Summable F := by
      refine (summable_prod_of_nonneg hF).mpr ⟨fun k => (row k (fun i => |a i|)).summable, ?_⟩
      refine Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun i => hF (k, i))) ?_ hg
      intro k
      exact (row k (fun i => |a i|)).tsum_eq.le.trans (hN k).2.2
    have hcols : Summable (fun i => ∑' k, |a i| * f k i) :=
      ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => F p.swap)
        (fun p => hF p.swap)).mp hprod.prod_symm).2
    have he (i : ℕ) : (∑' k, |a i| * f k i) = |a i * b i| := by
      rw [abs_mul, abs_of_nonneg (hb i)]
      exact (hcol i).tsum_mul_left _
    have habs : Summable (fun i => |a i * b i|) := by simpa only [he] using hcols
    exact ⟨_, habs.hasSum.tendsto_sum_nat⟩

abbrev DivergentMonotoneWeightsForNullSequence := @exercise_3_12_15

end Bruckner.ElementaryRealAnalysis.Chapter03
