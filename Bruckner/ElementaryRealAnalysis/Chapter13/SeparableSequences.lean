import Bruckner.ElementaryRealAnalysis.Chapter13.Separable
import Bruckner.ElementaryRealAnalysis.Chapter13.SequenceSpaces
import Mathlib.Topology.Order.LiminfLimsup

/-! §13.7. The spaces `c` and `c₀` with their inherited supremum metrics.
Index `k` is position `k + 1`. Thus `A_(n+1)` has `n` free entries before
the rational tail starts; in particular the first family contains constants. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter TopologicalSpace
open scoped Topology

def p869_l21 : Set BoundedRealSequences :=
  {x | ∃ L : ℝ, Tendsto (fun k => x k) atTop (𝓝 L)}

abbrev ConvergentSequenceSubspace := p869_l21

def p871_l21 : Set BoundedRealSequences :=
  {x | Tendsto (fun k => x k) atTop (𝓝 (0 : ℝ))}

abbrev NullSequenceSubspace := p871_l21

private def tailValues {n : ℕ} (q : Fin n → ℚ) (r : ℚ) (k : ℕ) : ℝ :=
  if h : k < n then (q ⟨k, h⟩ : ℝ) else r

private theorem tailLimit {n : ℕ} (q : Fin n → ℚ) (r : ℚ) :
    Tendsto (tailValues q r) atTop (𝓝 (r : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  simp [tailValues, not_lt.mpr hk]

def rationalTail {n : ℕ} (q : Fin n → ℚ) (r : ℚ) : BoundedRealSequences :=
  ⟨tailValues q r, memℓp_infty (tailLimit q r).norm.bddAbove_range⟩

def p869_l22 (n : ℕ) : Set ConvergentSequenceSubspace :=
  range fun p : (Fin n → ℚ) × ℚ =>
    (⟨rationalTail p.1 p.2, (p.2 : ℝ), tailLimit p.1 p.2⟩ : ConvergentSequenceSubspace)

abbrev RationalTailFamily := p869_l22

def p869_l25 : Set ConvergentSequenceSubspace := ⋃ n, RationalTailFamily n

abbrev EventuallyConstantRationalSequences := p869_l25

private theorem approximateTail {x : BoundedRealSequences} {L ε : ℝ}
    (hx : Tendsto (fun k => x k) atTop (𝓝 L)) (hε : 0 < ε)
    (r : ℚ) (hr : dist L (r : ℝ) < ε / 4) :
    ∃ (n : ℕ) (q : Fin n → ℚ), dist x (rationalTail q r) < ε := by
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hx (ε / 4) (by positivity)
  choose t ht using fun k =>
    (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt (x k) (half_pos hε)
  let q (i : Fin n) := t i.val
  refine ⟨n, q, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [← p827_l29_value]
  apply (p827_l29_lub x (rationalTail q r)).2
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [← Real.dist_eq]
  change dist (x k) (tailValues q r k) ≤ ε / 2
  by_cases hk : k < n
  · simpa [tailValues, hk, q] using (ht k).le
  · rw [tailValues, dif_neg hk]
    exact (dist_triangle _ L _).trans
      (by linarith only [hn k (le_of_not_gt hk), hr])

theorem exercise_13_7_2 :
    EventuallyConstantRationalSequences.Countable ∧ Dense EventuallyConstantRationalSequences := by
  refine ⟨countable_iUnion fun n => countable_range _, fun x => Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨L, hL⟩ := x.property
  obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt L
    (show 0 < ε / 4 by positivity)
  obtain ⟨n, q, hq⟩ := approximateTail (x := x.val) (L := L) hL hε r hr
  exact ⟨⟨rationalTail q r, (r : ℝ), tailLimit q r⟩,
    mem_iUnion.mpr ⟨n, (q, r), rfl⟩, hq⟩

abbrev RationalTailUnionIsCountableAndDense := exercise_13_7_2

theorem example_13_52 : SeparableSpace ConvergentSequenceSubspace :=
  ⟨⟨EventuallyConstantRationalSequences, exercise_13_7_2⟩⟩

abbrev ConvergentSequencesAreSeparable := example_13_52

theorem exercise_13_7_6_a : SeparableSpace NullSequenceSubspace := by
  let i : NullSequenceSubspace → ConvergentSequenceSubspace :=
    fun x => ⟨x.val, 0, x.property⟩
  have hi : Isometry i := isometry_iff_dist_eq.mpr fun _ _ => rfl
  haveI := example_13_52
  haveI := exercise_13_7_5 (range i)
  exact corollary_13_57 hi.isometryEquivOnRange.toHomeomorph.symm

abbrev NullSequencesSeparableAsSubspaceOfConvergentSequences := exercise_13_7_6_a

def rationalZeroTail {n : ℕ} (q : Fin n → ℚ) : NullSequenceSubspace :=
  ⟨rationalTail q 0, by
    change Tendsto (tailValues q 0) atTop (𝓝 (0 : ℝ))
    simpa only [Rat.cast_zero] using tailLimit q 0⟩

def finiteRationalSequences : Set NullSequenceSubspace := ⋃ n, range (@rationalZeroTail n)

theorem exercise_13_7_6_b :
    finiteRationalSequences.Countable ∧ Dense finiteRationalSequences ∧
      SeparableSpace NullSequenceSubspace := by
  have hc : finiteRationalSequences.Countable := countable_iUnion fun _ => countable_range _
  have hd : Dense finiteRationalSequences := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, q, hq⟩ := approximateTail (x := x.val) (L := 0) x.property hε 0
      (by simpa using (show 0 < ε / 4 by positivity))
    exact ⟨rationalZeroTail q, mem_iUnion.mpr ⟨n, q, rfl⟩, hq⟩
  exact ⟨hc, hd, ⟨⟨_, hc, hd⟩⟩⟩

abbrev FinitelySupportedRationalsWitnessNullSequenceSeparability := exercise_13_7_6_b

end Bruckner.ElementaryRealAnalysis.Chapter13
