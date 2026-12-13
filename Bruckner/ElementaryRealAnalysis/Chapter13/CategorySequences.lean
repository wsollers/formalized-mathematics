import Bruckner.ElementaryRealAnalysis.Chapter13.CategoryOscillation
import Bruckner.ElementaryRealAnalysis.Chapter13.SeparableSequences
import Bruckner.ElementaryRealAnalysis.Chapter13.SetsExercisesSequences
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceHilbert

/-! §13.13. In the sup norm, book position `i + 1` is odd when the Lean
index `i` is even. The last two exercises take place in the subspace `c`,
not the full space of bounded sequences. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric CategoryEstimates
open scoped Topology ENNReal

theorem p931_l15 {x : BoundedRealSequences} (hx : x ∉ ConvergentSequenceSubspace) :
    liminf (fun i => x i) atTop < limsup (fun i => x i) atTop := by
  have hu := boundedAbove x atTop
  have hl := boundedBelow x atTop
  refine lt_of_le_of_ne (liminf_le_limsup hu hl) fun he => hx ?_
  exact ⟨_, tendsto_of_liminf_eq_limsup he rfl hu hl⟩

abbrev DivergentBoundedSequencesHaveAnExtremeLimitGap := @p931_l15

theorem p931_l21_corrected {x y : BoundedRealSequences} {ε : ℝ}
    (he : ε = (limsup (fun i => x i) atTop - liminf (fun i => x i) atTop) / 3)
    (hd : dist y x < ε) :
    limsup (fun i => x i) atTop - ε ≤ limsup (fun i => y i) atTop ∧
      liminf (fun i => x i) atTop + ε < limsup (fun i => x i) atTop - ε ∧
      liminf (fun i => y i) atTop ≤ liminf (fun i => x i) atTop + ε ∧
      y ∉ ConvergentSequenceSubspace := by
  have hε := dist_nonneg.trans_lt hd
  have h := p930_l23 atTop hd
  exact ⟨h.1, by linarith, h.2.1, (p930_l47 atTop hd (by linarith)).2⟩

abbrev OneThirdOfTheGapProtectsDivergence := @p931_l21_corrected

theorem p931_l33 {x : BoundedRealSequences} {L ε : ℝ}
    (hx : Tendsto (fun i => x i) atTop (𝓝 L)) (hε : 0 < ε) :
    ∃ (N : ℕ) (y : BoundedRealSequences),
      (∀ i ≥ N, |x i - L| < ε / 2) ∧
      (∀ i, y i = if i < N then x i else if i % 2 = 0 then L + ε / 2 else L - ε / 2) ∧
      dist x y < ε ∧ limsup (fun i => y i) atTop = L + ε / 2 ∧
      liminf (fun i => y i) atTop = L - ε / 2 ∧ y ∉ ConvergentSequenceSubspace := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / 4) (by positivity)
  have close (i : ℕ) (hi : N ≤ i) : |x i - L| < ε / 4 := by
    simpa only [Real.dist_eq] using hN i hi
  let z (i : ℕ) := if i < N then x i else if i % 2 = 0 then L + ε / 2 else L - ε / 2
  have hb (i : ℕ) : |x i - z i| ≤ 3 * ε / 4 := by
    by_cases hi : i < N
    · unfold z
      rw [if_pos hi, sub_self, abs_zero]
      positivity
    have hi' := abs_lt.mp (close i (le_of_not_gt hi))
    unfold z
    rw [if_neg hi, abs_le]
    split <;> constructor <;> linarith
  obtain ⟨M, hM⟩ := (p827_l27_iff _).mp (lp.memℓp x)
  have hz : Memℓp z ∞ := by
    refine (p827_l27_iff _).mpr ⟨M + 3 * ε / 4, fun i => ?_⟩
    have ht := abs_sub_le (0 : ℝ) (x i) (z i)
    rw [zero_sub, abs_neg, zero_sub, abs_neg] at ht
    exact ht.trans (add_le_add (hM i) (hb i))
  let y : BoundedRealSequences := ⟨z, hz⟩
  have htail : ∀ᶠ i in atTop, L - ε / 2 ≤ y i ∧ y i ≤ L + ε / 2 := by
    filter_upwards [eventually_ge_atTop N] with i hi
    change L - ε / 2 ≤ z i ∧ z i ≤ L + ε / 2
    unfold z
    rw [if_neg (not_lt.mpr hi)]
    split <;> constructor <;> linarith
  have hp : ∃ᶠ i in atTop, y i = L + ε / 2 := by
    refine frequently_atTop.mpr fun n => ⟨2 * (n + N), by omega, ?_⟩
    change z (2 * (n + N)) = _
    unfold z
    rw [if_neg (by omega), if_pos (by omega)]
  have hm : ∃ᶠ i in atTop, y i = L - ε / 2 := by
    refine frequently_atTop.mpr fun n => ⟨2 * (n + N) + 1, by omega, ?_⟩
    change z (2 * (n + N) + 1) = _
    unfold z
    rw [if_neg (by omega), if_neg (by omega)]
  have he := extrema y (u := fun _ => L + ε / 2) (v := fun _ => L - ε / 2)
    tendsto_const_nhds tendsto_const_nhds htail hp hm
  refine ⟨N, y, fun i hi => (close i hi).trans (by linarith), fun _ => rfl,
    ?_, he.1, he.2, ?_⟩
  · rw [← p827_l29_value]
    refine lt_of_le_of_lt ((p827_l29_lub x y).2 ?_) (show 3 * ε / 4 < ε by linarith)
    rintro _ ⟨i, rfl⟩
    exact hb i
  · rintro ⟨c, hc⟩
    have hu := hc.limsup_eq
    have hl := hc.liminf_eq
    linarith [he.1, he.2]

abbrev AlternatingTailWithinTheGivenSupRadius := @p931_l33

private def constantSup13 (r : ℝ) : BoundedRealSequences :=
  ⟨fun _ => r, (p827_l27_iff _).mpr ⟨|r|, fun _ => le_rfl⟩⟩

private theorem shiftBound13 (x : BoundedRealSequences) (r : ℝ) :
    dist x (x + constantSup13 r) ≤ |r| := by
  rw [← p827_l29_value]
  apply (p827_l29_lub _ _).2
  rintro _ ⟨i, rfl⟩
  change |x i - (x i + r)| ≤ |r|
  rw [show x i - (x i + r) = -r by ring, abs_neg]

theorem p931_l21_counterexample :
    ∃ x y : BoundedRealSequences,
      (limsup (fun i => x i) atTop - liminf (fun i => x i) atTop) / 3 = 1 ∧
      dist x y < 1 ∧
      limsup (fun i => y i) atTop < limsup (fun i => x i) atTop - 1 / 3 := by
  obtain ⟨N, x, _, hx, _, hu, hl, _⟩ := p931_l33 (x := constantSup13 0)
    (L := 0) tendsto_const_nhds (show (0 : ℝ) < 3 by norm_num)
  let y := x + constantSup13 (-1 / 2)
  refine ⟨x, y, by rw [hu, hl]; norm_num,
    (shiftBound13 x (-1 / 2)).trans_lt (by norm_num), ?_⟩
  have hy : limsup (fun i => y i) atTop ≤ 1 := by
    refine limsup_le_of_le (boundedBelow y atTop).isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    change x i + (-1 / 2) ≤ 1
    rw [hx, if_neg (not_lt.mpr hi)]
    split <;> norm_num
  linarith

abbrev DividingTheThirdGapAgainFails := p931_l21_counterexample

theorem example_13_107 :
    IsClosed ConvergentSequenceSubspace ∧ Dense ConvergentSequenceSubspaceᶜ ∧
      IsNowhereDense ConvergentSequenceSubspace := by
  have hc : IsClosed ConvergentSequenceSubspace := exercise_13_5_14_c
  have hd : Dense ConvergentSequenceSubspaceᶜ := by
    intro x
    by_cases h : x ∈ ConvergentSequenceSubspace
    · obtain ⟨L, hL⟩ := h
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨_, y, _, _, hxy, _, _, hy⟩ := p931_l33 (x := x) hL hε
      exact ⟨y, hy, hxy⟩
    · exact subset_closure h
  exact ⟨hc, hd, (exercise_13_13_6_b hc).mpr hd⟩

abbrev ConvergentSequencesAreNowhereDenseInBoundedSequences := example_13_107

theorem exercise_13_13_7 : IsNowhereDense HilbertCube13 := by
  have hc : IsClosed HilbertCube13 := exercise_13_5_15_a
  rw [isNowhereDense_iff_forall_notMem_nhds, hc.closure_eq]
  intro x hx h
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨i, hi⟩ := (unitFraction13_tendsto.eventually
    (gt_mem_nhds (show 0 < r / 4 by positivity))).exists
  let d : RealSquareSequences := lp.single (E := fun _ : ℕ => ℝ) 2 i (r / 2)
  have hd : x + d ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    unfold d
    rw [lp.norm_single (p := 2) (by norm_num), Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h₁ := (abs_le.mp (hx i)).1
  have h₂ := (abs_le.mp (hs hd i)).2
  change x i + (lp.single (E := fun _ : ℕ => ℝ) 2 i (r / 2)) i ≤ unitFraction13 i at h₂
  rw [lp.single_apply_self] at h₂
  linarith

abbrev TheHilbertCubeIsNowhereDense := exercise_13_13_7

def p932_l35 (x : RealSquareSequences) : RealSquareSequences := by
  let z : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | i + 1 => x i
  refine ⟨z, (p825_l21_iff z).mpr ?_⟩
  apply (summable_nat_add_iff 1).mp
  exact (p825_l21_iff x).mp (lp.memℓp x)

abbrev HilbertRightShift := p932_l35

theorem exercise_13_13_10 :
    (∀ x, HilbertRightShift x 0 = 0 ∧ ∀ i, HilbertRightShift x (i + 1) = x i) ∧
      Isometry HilbertRightShift ∧ IsNowhereDense (range HilbertRightShift) := by
  refine ⟨fun _ => ⟨rfl, fun _ => rfl⟩, isometry_iff_dist_eq.mpr ?_, ?_⟩
  · intro x y
    rw [← p826_l04, ← p826_l04 x y]
    unfold SquareSequenceDistance p825_l26
    rw [(p826_l20 (HilbertRightShift x) (HilbertRightShift y)).2.tsum_eq_zero_add]
    change Real.sqrt (((0 : ℝ) - 0) ^ 2 + ∑' i, (x i - y i) ^ 2) = _
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  · let S := {x : RealSquareSequences | x 0 = 0}
    have hc : IsClosed S := isClosed_eq
      (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 0).continuous continuous_const
    refine IsNowhereDense.mono (s := S) (by rintro _ ⟨x, rfl⟩; exact rfl) ?_
    rw [isNowhereDense_iff_forall_notMem_nhds, hc.closure_eq]
    intro x hx h
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
    let d : RealSquareSequences := lp.single (E := fun _ : ℕ => ℝ) 2 0 (r / 2)
    have hd : x + d ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      unfold d
      rw [lp.norm_single (p := 2) (by norm_num), Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hz : x 0 + (lp.single (E := fun _ : ℕ => ℝ) 2 0 (r / 2)) 0 = 0 := hs hd
    rw [show x 0 = 0 from hx, zero_add, lp.single_apply_self] at hz
    exact (half_pos hr).ne' hz

abbrev RightShiftIsAnIsometryWithNowhereDenseRange := exercise_13_13_10

private def limitFiber13 (L : ℝ) : Set ConvergentSequenceSubspace :=
  {x | Tendsto (fun i => x.val i) atTop (𝓝 L)}

private theorem limitFiberNowhere13 (L : ℝ) : IsNowhereDense (limitFiber13 L) := by
  have hc : IsClosed (limitFiber13 L) := by
    let g (x : ConvergentSequenceSubspace) := x.val - constantSup13 L
    have hg : Continuous g := continuous_subtype_val.sub continuous_const
    have he : limitFiber13 L = g ⁻¹' NullSequenceSubspace := by
      ext x
      change Tendsto (fun i => x.val i) atTop (𝓝 L) ↔
        Tendsto (fun i => x.val i - L) atTop (𝓝 0)
      constructor
      · intro h
        simpa only [sub_self] using h.sub (tendsto_const_nhds (x := L))
      · intro h
        simpa only [sub_add_cancel, zero_add] using h.add (tendsto_const_nhds (x := L))
    rw [he]
    exact (show IsClosed NullSequenceSubspace from exercise_13_5_14_d).preimage hg
  rw [isNowhereDense_iff_forall_notMem_nhds, hc.closure_eq]
  intro x hx h
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  have hL : Tendsto (fun i => x.val i) atTop (𝓝 L) := hx
  have ht : Tendsto (fun i => (x.val + constantSup13 (r / 2)) i) atTop (𝓝 (L + r / 2)) :=
    hL.add tendsto_const_nhds
  let y : ConvergentSequenceSubspace := ⟨x.val + constantSup13 (r / 2), _, ht⟩
  have hy : y ∈ ball x r := by
    apply mem_ball'.mpr
    exact (shiftBound13 x.val (r / 2)).trans_lt (by rw [abs_of_pos (half_pos hr)]; linarith)
  have he := tendsto_nhds_unique ht (show Tendsto (fun i => y.val i) atTop (𝓝 L) from hs hy)
  linarith

abbrev p936_l07 : Set ConvergentSequenceSubspace :=
  (Subtype.val : ConvergentSequenceSubspace → BoundedRealSequences) ⁻¹' NullSequenceSubspace

abbrev NullSequencesInsideConvergentSequences := p936_l07

theorem exercise_13_13_18 : IsNowhereDense NullSequencesInsideConvergentSequences :=
  limitFiberNowhere13 0

abbrev NullSequencesAreNowhereDenseInConvergentSequences := exercise_13_13_18

def p936_l11 : Set ConvergentSequenceSubspace :=
  {x | ∃ q : ℚ, Tendsto (fun i => x.val i) atTop (𝓝 (q : ℝ))}

abbrev RationalLimitSequences := p936_l11

theorem exercise_13_13_19 :
    Dense RationalLimitSequences ∧ ¬ IsNowhereDense RationalLimitSequences ∧
      IsMeagre RationalLimitSequences := by
  have hd : Dense RationalLimitSequences := by
    intro x
    obtain ⟨L, hL⟩ := x.property
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt L hε
    let z := x.val + constantSup13 ((q : ℝ) - L)
    have ht : Tendsto (fun i => z i) atTop (𝓝 (q : ℝ)) := by
      have hh := hL.add (tendsto_const_nhds (x := (q : ℝ) - L))
      rw [show L + ((q : ℝ) - L) = q by ring] at hh
      exact hh
    rw [dist_comm, Real.dist_eq] at hq
    exact ⟨⟨z, (q : ℝ), ht⟩, ⟨q, ht⟩, (shiftBound13 x.val ((q : ℝ) - L)).trans_lt hq⟩
  refine ⟨hd, ?_, ?_⟩
  · rw [IsNowhereDense, hd.closure_eq, interior_univ]
    exact (show (Set.univ : Set ConvergentSequenceSubspace).Nonempty from
      ⟨⟨constantSup13 0, 0, tendsto_const_nhds⟩, mem_univ _⟩).ne_empty
  · have he : RationalLimitSequences = ⋃ q : ℚ, limitFiber13 q := by
      ext x
      change (∃ q : ℚ, x ∈ limitFiber13 q) ↔ x ∈ ⋃ q : ℚ, limitFiber13 q
      exact mem_iUnion.symm
    rw [he]
    exact isMeagre_iUnion fun q => (limitFiberNowhere13 q).isMeagre

abbrev RationalLimitSequencesAreDenseButMeagre := exercise_13_13_19

end Bruckner.ElementaryRealAnalysis.Chapter13
