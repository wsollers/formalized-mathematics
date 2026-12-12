import Abbott.UnderstandingAnalysis.Chapter02.ShuffledSequences
import Mathlib.Analysis.PSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem definition_2_4_1_i (a : ℕ+ → ℝ) : Monotone a ↔ ∀ n, a n ≤ a (n+1) := by
  constructor
  · intro h n; exact h (by change (n:ℕ)≤(n:ℕ)+1; omega)
  · exact Chapter01.PositiveAntitoneOfSucc (α := OrderDual ℝ) a
abbrev IncreasingSequenceSuccessorDefinition := definition_2_4_1_i

theorem definition_2_4_1_ii (a : ℕ+ → ℝ) : Antitone a ↔ ∀ n, a (n+1) ≤ a n := by
  constructor
  · intro h n; exact h (by change (n:ℕ)≤(n:ℕ)+1; omega)
  · exact Chapter01.PositiveAntitoneOfSucc a
abbrev DecreasingSequenceSuccessorDefinition := definition_2_4_1_ii

def definition_2_4_1_iii (a : ℕ+ → ℝ) : Prop := Monotone a ∨ Antitone a
abbrev MonotoneSequence := definition_2_4_1_iii

theorem BoundedSequenceOrderBounds (a : ℕ+ → ℝ) (h : BoundedSequence a) :
    BddAbove (Set.range a) ∧ BddBelow (Set.range a) := by
  obtain ⟨M,_,hM⟩ := (definition_2_3_1 a).1 h
  exact ⟨⟨M,fun _ ⟨n,hn⟩ => hn ▸ (abs_le.mp (hM n)).2⟩,
    ⟨-M,fun _ ⟨n,hn⟩ => hn ▸ (abs_le.mp (hM n)).1⟩⟩

theorem theorem_2_4_2 (a : ℕ+ → ℝ) (hm : MonotoneSequence a) (hb : BoundedSequence a) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  rcases hm with hm | hm
  · exact ⟨_,tendsto_atTop_ciSup hm (BoundedSequenceOrderBounds a hb).1⟩
  · exact ⟨_,tendsto_atTop_ciInf hm (BoundedSequenceOrderBounds a hb).2⟩
abbrev MonotoneConvergenceTheorem := theorem_2_4_2

theorem theorem_P068L058 (a : ℕ+ → ℝ) (hm : Monotone a) (hb : BoundedSequence a) :
    Tendsto a atTop (𝓝 (sSup (Set.range a))) :=
  tendsto_atTop_ciSup hm (BoundedSequenceOrderBounds a hb).1
abbrev IncreasingBoundedSequenceConvergesToSupremum := theorem_P068L058

noncomputable def PositivePartialSum (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  ∑ k ∈ Finset.range (n:ℕ), a k.succPNat

def definition_2_4_3 (a : ℕ+ → ℝ) (L : ℝ) : Prop := Tendsto (PositivePartialSum a) atTop (𝓝 L)
abbrev OrderedSeriesSum := definition_2_4_3

theorem PositiveCountTendstoIffNat (f : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun n : ℕ+ => f (n:ℕ)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 h ε hε
    refine ⟨(N:ℕ),fun n hn => ?_⟩
    have hp : 0<n := lt_of_lt_of_le N.pos hn
    change |f n-L| < ε
    exact hN ⟨n,hp⟩ hn
  · intro h; exact h.comp PositiveValTendsto

theorem NonnegativeSeriesHasSum (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) (L : ℝ) :
    OrderedSeriesSum a L ↔ HasSum a L := by
  change Tendsto (fun n : ℕ+ => ∑ k ∈ Finset.range (n:ℕ), a k.succPNat) atTop (𝓝 L) ↔ _
  exact (PositiveCountTendstoIffNat (fun n => ∑ k ∈ Finset.range n, a k.succPNat) L).trans
    ((hasSum_iff_tendsto_nat_of_nonneg (fun n => ha n.succPNat) L).symm.trans
    (Equiv.hasSum_iff (f := a) Equiv.pnatEquivNat.symm))

theorem NonnegativeSeriesSummable (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∃ L, OrderedSeriesSum a L) ↔ Summable a := by
  simp only [Summable,NonnegativeSeriesHasSum a ha]

theorem PositivePartialSumMonotone (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) : Monotone (PositivePartialSum a) := by
  apply (definition_2_4_1_i _).2
  intro n
  change (∑ k ∈ Finset.range (n:ℕ), a k.succPNat) ≤ ∑ k ∈ Finset.range ((n:ℕ)+1), a k.succPNat
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (ha _)

noncomputable def ZeroExtendedPositiveSequence (a : ℕ+ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a n.succPNat

theorem ZeroExtensionAtPositive (a : ℕ+ → ℝ) (n : ℕ) (hn : 0<n) :
    ZeroExtendedPositiveSequence a n = a ⟨n,hn⟩ := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem ZeroExtensionSummable (a : ℕ+ → ℝ) : Summable (ZeroExtendedPositiveSequence a) ↔ Summable a := by
  rw [← summable_nat_add_iff 1]
  change Summable (a ∘ Equiv.pnatEquivNat.symm) ↔ Summable a
  exact Equiv.summable_iff _

theorem theorem_2_4_6 (b : ℕ+ → ℝ) (hb : Antitone b) (hn : ∀ n, 0 ≤ b n) :
    (∃ L, OrderedSeriesSum b L) ↔
    ∃ L, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (2:ℝ)^k*b ⟨2^k,by positivity⟩) atTop (𝓝 L) := by
  have hf : ∀ n, 0 ≤ ZeroExtendedPositiveSequence b n := by intro n; cases n <;> simp [ZeroExtendedPositiveSequence,hn]
  have hm : ∀ ⦃m n : ℕ⦄, 0<m → m≤n → ZeroExtendedPositiveSequence b n ≤ ZeroExtendedPositiveSequence b m := by
    intro m n hm hmn
    rw [ZeroExtensionAtPositive b n (hm.trans_le hmn),ZeroExtensionAtPositive b m hm]
    exact hb hmn
  have he : (fun k : ℕ => (2:ℝ)^k*ZeroExtendedPositiveSequence b (2^k)) =
      (fun k : ℕ => (2:ℝ)^k*b ⟨2^k,by positivity⟩) := by
    funext k
    rw [ZeroExtensionAtPositive b (2^k) (by positivity)]
  rw [NonnegativeSeriesSummable b hn,← ZeroExtensionSummable b,
    ← summable_condensed_iff_of_nonneg hf hm,he]
  change (∃ L, HasSum (fun k : ℕ => (2:ℝ)^k*b ⟨2^k,by positivity⟩) L) ↔ _
  apply exists_congr
  intro L
  exact hasSum_iff_tendsto_nat_of_nonneg (fun k : ℕ => mul_nonneg (by positivity : (0:ℝ)≤2^k) (hn (⟨2^k,by positivity⟩:ℕ+))) L
abbrev CauchyCondensationTest := theorem_2_4_6

theorem exercise_2_4_9 (b : ℕ+ → ℝ) (hb : Antitone b) (hn : ∀ n, 0 ≤ b n)
    (h : ¬ ∃ L, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (2:ℝ)^k*b ⟨2^k,by positivity⟩) atTop (𝓝 L)) :
    ¬ ∃ L, OrderedSeriesSum b L := mt (theorem_2_4_6 b hb hn).1 h
abbrev DivergentCondensationForcesDivergentOriginalSeries := exercise_2_4_9

theorem corollary_2_4_7 (p : ℝ) : (∃ L, OrderedSeriesSum (fun n : ℕ+ => 1/(n:ℝ)^p) L) ↔ 1<p := by
  have he : Summable (fun n : ℕ => 1/((n:ℝ)+1)^p) ↔ Summable (fun n : ℕ+ => 1/(n:ℝ)^p) :=
    by
      have h := Equiv.summable_iff (f := fun n : ℕ+ => 1/(n:ℝ)^p) Equiv.pnatEquivNat.symm
      have hf : ((fun n : ℕ+ => 1/(n:ℝ)^p) ∘ Equiv.pnatEquivNat.symm) = (fun n : ℕ => 1/((n:ℝ)+1)^p) := by
        funext n
        change 1/((n+1:ℕ):ℝ)^p = 1/((n:ℝ)+1)^p
        rw [Nat.cast_add,Nat.cast_one]
      rw [hf] at h
      exact h
  have hp : Summable (fun n : ℕ => 1/((n:ℝ)+1)^p) ↔ 1<p := by
    have hf : (fun n : ℕ => 1/|(n:ℝ)+1|^p) = (fun n : ℕ => 1/((n:ℝ)+1)^p) := by
      funext n; rw [abs_of_nonneg (by positivity)]
    rw [← hf]
    exact Real.summable_one_div_nat_add_rpow 1 p
  exact (NonnegativeSeriesSummable _ (fun n => by positivity)).trans (he.symm.trans hp)

abbrev RealPowerSeriesConvergesExactlyAboveOne := corollary_2_4_7

theorem theorem_P071L045 (b : ℕ+ → ℝ) (hb : Antitone b) (k : ℕ) :
    (∑ i ∈ Finset.Ico 1 (2^(k+1)), ZeroExtendedPositiveSequence b i) ≤
      ∑ i ∈ Finset.range (k+1), (2:ℝ)^i*b ⟨2^i,by positivity⟩ := by
  have hm : ∀ ⦃m n : ℕ⦄, 0<m → m≤n → ZeroExtendedPositiveSequence b n ≤ ZeroExtendedPositiveSequence b m := by
    intro m n hm hmn
    rw [ZeroExtensionAtPositive b n (hm.trans_le hmn),ZeroExtensionAtPositive b m hm]
    exact hb hmn
  have h := Finset.le_sum_condensed' hm (k+1)
  have he : (∑ i ∈ Finset.range (k+1), (2^i:ℕ) • ZeroExtendedPositiveSequence b (2^i)) =
      ∑ i ∈ Finset.range (k+1), (2:ℝ)^i*b ⟨2^i,by positivity⟩ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [ZeroExtensionAtPositive b (2^i) (by positivity)]
    simp [nsmul_eq_mul]
  rw [he] at h
  exact h
abbrev CondensationBlocksBoundOriginalPartialSums := theorem_P071L045

end Abbott.UnderstandingAnalysis.Chapter02
