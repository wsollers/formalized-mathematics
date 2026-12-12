import Abbott.UnderstandingAnalysis.Chapter03.SetExercises
import Abbott.UnderstandingAnalysis.Chapter03.Category
import Abbott.UnderstandingAnalysis.Chapter02.FirstSeries
import Mathlib.Analysis.PSeries

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

open Abbott.UnderstandingAnalysis.Chapter02

theorem EscapingClosed (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) : IsClosed (range u) := by
  apply isClosed_range_of_not_tendsto
  intro x f hf h
  obtain ⟨n,hn,hn'⟩ := ((hu.comp hf.tendsto_atTop).eventually (eventually_gt_atTop (x+1)) |>.and
    (h.eventually (gt_mem_nhds (show x < x+1 by linarith)))).exists
  exact hn.not_ge hn'.le

theorem NoOpenMinimum (A : Set ℝ) (x : ℝ) (hx : IsLeast A x) : ¬ IsOpen A := by
  intro h
  obtain ⟨ε,hε,hs⟩ := (definition_3_2_1 A).mp h x hx.1
  rw [Real.ball_eq_Ioo] at hs
  have := hx.2 (hs (show x-ε/2 ∈ Ioo (x-ε) (x+ε) from ⟨by linarith,by linarith⟩))
  linarith

theorem ConvergentRangeDerived (u : ℕ → ℝ) (x : ℝ) (h : Tendsto u atTop (𝓝 x))
    (hne : ∀ n, u n ≠ x) : derivedSet (range u) = {x} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨(theorem_3_2_5 _ _).2
    ⟨u,fun n => ⟨mem_range_self _,hne n⟩,h⟩,?_⟩
  intro y hy
  by_contra hxy
  obtain ⟨U,V,ho,hv,hu,hv',hd⟩ := t2_separation hxy
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (hv.mem_nhds hv'))
  have hf : (u '' Iio N \ {y}).Finite := ((finite_Iio _).image u).sdiff
  obtain ⟨z,⟨⟨hz,hz'⟩,⟨k,rfl⟩⟩,hne'⟩ := accPt_iff_nhds.mp hy
    (U ∩ (u '' Iio N \ {y})ᶜ) ((ho.inter hf.isClosed.isOpen_compl).mem_nhds ⟨hu,by simp⟩)
  rcases lt_or_ge k N with hk|hk
  · exact hz' ⟨⟨k,hk,rfl⟩,hne'⟩
  · exact disjoint_left.mp hd hz (hN k hk)

noncomputable def Reciprocals : Set ℝ := range (fun n : ℕ => 1/((n:ℝ)+1))

theorem example_3_2_9_i : derivedSet Reciprocals = {0} ∧ (0:ℝ) ∉ Reciprocals ∧
    closure Reciprocals = insert 0 Reciprocals ∧ ¬ IsClosed Reciprocals := by
  have h : derivedSet Reciprocals = {0} := ConvergentRangeDerived _ _
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by positivity)
  have hn : (0:ℝ) ∉ Reciprocals := by rintro ⟨n,hn⟩; exact (by positivity : (0:ℝ)<1/((n:ℝ)+1)).ne' hn
  exact ⟨h,hn,by rw [definition_3_2_11,h,union_comm,singleton_union],
    fun hc => hn ((definition_3_2_7 _).mp hc (by rw [h]; rfl))⟩
abbrev ReciprocalLimitAndClosure := @example_3_2_9_i

theorem exercise_3_5_9_b : IsNowhereDense Reciprocals := by
  have h : closure Reciprocals ⊆ RationalPoints := by
    rw [example_3_2_9_i.2.2.1]
    rintro x (rfl|⟨n,rfl⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨1/((n:ℚ)+1),by push_cast; rfl⟩
  apply eq_empty_of_subset_empty
  exact (interior_mono h).trans (by
    rw [interior_eq_empty_iff_dense_compl.mpr (show Dense RationalPointsᶜ from dense_irrational)])
abbrev ReciprocalNowhereDense := @exercise_3_5_9_b

noncomputable def PositiveIntegers : Set ℝ := range (fun n : ℕ => (n:ℝ)+1)
noncomputable def SquaresPartial (n : ℕ) := ∑ k ∈ Finset.range (n+1), (1:ℝ)/((k:ℝ)+1)^2
noncomputable def HarmonicSums (n : ℕ) := PositivePartialSum (fun i : ℕ+ => 1/(i:ℝ)) n.succPNat

theorem NaturalEscape : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem SquareLimit : ∃ x, Tendsto SquaresPartial atTop (𝓝 x) ∧ x ∉ range SquaresPartial := by
  have hs : Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^2) := by
    simpa using (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  have ht : Tendsto SquaresPartial atTop (𝓝 (∑' k : ℕ, (1:ℝ)/((k:ℝ)+1)^2)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hm : StrictMono SquaresPartial := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold SquaresPartial
    rw [Finset.sum_range_succ _ (n+1)]
    exact lt_add_of_pos_right _ (by positivity)
  refine ⟨_,ht,?_⟩
  rintro ⟨n,hn⟩
  exact (hm (Nat.lt_succ_self n)).not_ge (hn.symm ▸ hm.monotone.ge_of_tendsto ht (n+1))

theorem exercise_3_2_3_b : IsClosed PositiveIntegers ∧ ¬ IsOpen PositiveIntegers := by
  refine ⟨EscapingClosed _ NaturalEscape,NoOpenMinimum _ 1 ⟨⟨0,by simp⟩,?_⟩⟩
  rintro _ ⟨n,rfl⟩
  simp
abbrev PositiveIntegersClosed := @exercise_3_2_3_b

theorem exercise_3_2_3_d : ¬ IsOpen (range SquaresPartial) ∧ ¬ IsClosed (range SquaresPartial) := by
  obtain ⟨x,ht,hx⟩ := SquareLimit
  refine ⟨NoOpenMinimum _ (SquaresPartial 0) ⟨mem_range_self _,?_⟩,
    fun hc => hx (hc.mem_of_tendsto ht (Eventually.of_forall fun _ => mem_range_self _))⟩
  rintro _ ⟨n,rfl⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 0+1 ≤ n+1))
    (fun _ _ _ => by positivity)
abbrev SquareSumsNeither := @exercise_3_2_3_d

theorem exercise_3_2_3_e : IsClosed (range HarmonicSums) ∧ ¬ IsOpen (range HarmonicSums) := by
  refine ⟨EscapingClosed _ (theorem_P070L182.comp PositiveSuccTendsto),
    NoOpenMinimum _ (HarmonicSums 0) ⟨mem_range_self _,?_⟩⟩
  rintro _ ⟨n,rfl⟩
  unfold HarmonicSums PositivePartialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by simp))
    (fun _ _ _ => by positivity)
abbrev HarmonicSumsClosed := @exercise_3_2_3_e

theorem exercise_3_3_2_a : ¬ IsCompact PositiveIntegers := by
  intro h
  obtain ⟨M,hM⟩ := h.bddAbove
  obtain ⟨n,hn⟩ := (NaturalEscape.eventually (eventually_gt_atTop M)).exists
  exact hn.not_ge (hM (mem_range_self n))
abbrev IntegersNotCompact := @exercise_3_3_2_a

theorem exercise_3_3_2_d : ¬ IsCompact (range SquaresPartial) := fun h => exercise_3_2_3_d.2 h.isClosed
abbrev SquareSumsNotCompact := @exercise_3_3_2_d

theorem exercise_3_3_2_e : IsCompact (insert 1 (range (fun n : ℕ => ((n:ℝ)+1)/(n+2)))) := by
  apply Tendsto.isCompact_insert_range
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  convert (tendsto_const_nhds (x := (1:ℝ))).sub ht using 1
  · funext n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    field_simp
    <;> ring
  · simp
abbrev FractionSequenceCompact := @exercise_3_3_2_e

end Abbott.UnderstandingAnalysis.Chapter03
