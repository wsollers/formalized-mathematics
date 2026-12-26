import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Function Filter Topology MeasureTheory Cardinal

inductive Zigzag (f : ℝ → ℝ) : ℚ → ℚ → Prop
  | segment {a b : ℚ} (ordered : a < b)
      (ends : (f a = 0 ∧ f b = 1) ∨ (f a = 1 ∧ f b = 0))
      (affine : ∃ m c : ℝ, ∀ x ∈ Icc (a : ℝ) b, f x = m*x + c) : Zigzag f a b
  | join {a b c : ℚ} (first : Zigzag f a b) (second : Zigzag f b c) : Zigzag f a c

def problem_7_4_203_def (f : ℝ → ℝ) :=
  Continuous f ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧ Zigzag f 0 1
abbrev RationalSawtooth := problem_7_4_203_def

private theorem zigzagIntegral {f : ℝ → ℝ} (regular : Continuous f)
    {a b : ℚ} (pieces : Zigzag f a b) :
    (∫ x in (a : ℝ)..(b : ℝ), f x) = ((b : ℝ) - a) / 2 := by
  induction pieces with
  | @segment a b ordered ends affine =>
    obtain ⟨slope, offset, formula⟩ := affine
    have order : (a : ℝ) ≤ b := by exact_mod_cast ordered.le
    have endpointSum : f a + f b = 1 := by rcases ends with pair | pair <;> simp [pair.1, pair.2]
    rw [formula _ (left_mem_Icc.2 order), formula _ (right_mem_Icc.2 order)] at endpointSum
    have mirror : (∫ x in (a : ℝ)..(b : ℝ), f x + f ((a : ℝ) + b - x)) = (b : ℝ) - a := by
      calc
        _ = ∫ _ in (a : ℝ)..(b : ℝ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x member
          rw [uIcc_of_le order] at member
          change f x + f ((a : ℝ) + b - x) = 1
          rw [formula _ member, formula ((a : ℝ) + b - x)
            ⟨by linarith [member.2], by linarith [member.1]⟩]
          linarith
        _ = _ := by simp
    have reflected : Continuous (fun x : ℝ => f ((a : ℝ) + b - x)) :=
      regular.comp (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_add (regular.intervalIntegrable _ _)
        (reflected.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left] at mirror
    linarith
  | @join a b c _ _ left right =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (regular.intervalIntegrable (a : ℝ) (b : ℝ)) (regular.intervalIntegrable _ (c : ℝ)),
      left, right]
    ring

theorem problem_7_4_203_zero {waves : ℕ → ℝ → ℝ}
    (sawtooth : ∀ n, RationalSawtooth (waves n)) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => waves n x) atTop (𝓝 0) := by
  intro vanishes
  have convergence := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := 1) (μ := volume) (F := waves) (f := fun _ => (0 : ℝ)) (l := atTop)
    (fun _ => 1) (.of_forall fun n => (sawtooth n).1.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x inside => by
      have bounds := (sawtooth n).2.1 (show x ∈ Icc (0 : ℝ) 1 by
        simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc inside)
      simpa [Real.norm_eq_abs, abs_of_nonneg bounds.1] using bounds.2)
    (continuous_const.intervalIntegrable _ _)
    (.of_forall fun x inside => vanishes x (by
      simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc inside))
  have area (n : ℕ) : (∫ x in (0 : ℝ)..1, waves n x) = 1/2 := by
    simpa using zigzagIntegral (sawtooth n).1 (sawtooth n).2.2
  simp only [area, intervalIntegral.integral_zero] at convergence
  exact (by norm_num : (1 : ℝ)/2 ≠ 0) (tendsto_nhds_unique tendsto_const_nhds convergence)
abbrev SawtoothSequencesCannotVanishPointwise := @problem_7_4_203_zero

private def tent (x : ℝ) := 2 * |x - round x|

private theorem continuousTent : Continuous tent := by
  have estimate (x y : ℝ) : tent x - tent y ≤ 2 * dist x y := by
    unfold tent
    rw [Real.dist_eq]
    linarith [round_le x (round y), abs_sub_le x y (round y : ℝ)]
  apply Metric.continuous_iff.2
  intro x ε positive
  refine ⟨ε/2, half_pos positive, fun y close => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [estimate x y, estimate y x, dist_comm x y]

private theorem tentPiece (k : ℤ) {t : ℝ} (between : t ∈ Icc (0 : ℝ) 1) :
    tent (k + t) = 2 * min t (1-t) := by
  rw [tent, abs_sub_round_eq_min, Int.fract_intCast_add]
  rcases between.2.eq_or_lt with rfl | smaller
  · norm_num
  · rw [Int.fract_eq_self.2 ⟨between.1, smaller⟩]

private def ripple (n : ℕ) (x : ℝ) := tent ((n+1 : ℝ)*x)

private theorem rippleSawtooth (n : ℕ) : RationalSawtooth (ripple n) := by
  refine ⟨continuousTent.comp (continuous_const.mul continuous_id), fun x _ =>
    ⟨mul_nonneg (by norm_num) (abs_nonneg _), by
      unfold ripple tent; linarith [abs_sub_round ((n+1 : ℝ)*x)]⟩, ?_⟩
  let node := fun k : ℕ => (k : ℚ)/(n+1)
  let peak := fun k : ℕ => ((k : ℚ)+1/2)/(n+1)
  have positive : (0 : ℝ) < n+1 := by positivity
  have cycle (k : ℕ) : Zigzag (ripple n) (node k) (node (k+1)) := by
    have low : node k < peak k := by
      apply div_lt_div_of_pos_right _ (by positivity); linarith
    have high : peak k < node (k+1) := by
      apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
    have start : (n+1 : ℝ) * node k = k := by unfold node; push_cast; field_simp
    have middle : (n+1 : ℝ) * peak k = k+1/2 := by unfold peak; push_cast; field_simp
    have finish : (n+1 : ℝ) * node (k+1) = k+1 := by unfold node; push_cast; field_simp
    have formula (x : ℝ) (bounds : x ∈ Icc (node k : ℝ) (node (k+1))) :
        ripple n x = 2 * min ((n+1 : ℝ)*x - k) (1 - ((n+1 : ℝ)*x - k)) := by
      have within : (n+1 : ℝ)*x - k ∈ Icc (0:ℝ) 1 := by
        constructor <;> linarith [mul_le_mul_of_nonneg_left bounds.1 positive.le,
          mul_le_mul_of_nonneg_left bounds.2 positive.le]
      have value := tentPiece (k : ℤ) within
      push_cast at value
      rw [show (k : ℝ) + ((n+1 : ℝ)*x - k) = (n+1 : ℝ)*x by ring] at value
      exact value
    have first : (node k : ℝ) ≤ peak k := by exact_mod_cast low.le
    have last : (peak k : ℝ) ≤ node (k+1) := by exact_mod_cast high.le
    have peakValue : ripple n (peak k) = 1 := by
      rw [formula _ ⟨first, last⟩, middle, add_sub_cancel_left]; norm_num
    apply Zigzag.join (b := peak k)
    · refine .segment low (.inl ⟨?_, peakValue⟩) ⟨2*(n+1), -2*k, fun x bounds => ?_⟩
      · rw [formula _ ⟨le_rfl, first.trans last⟩, start]; norm_num
      · rw [formula _ ⟨bounds.1, bounds.2.trans last⟩, min_eq_left
          (by linarith [mul_le_mul_of_nonneg_left bounds.2 positive.le])]
        ring
    · refine .segment high (.inr ⟨peakValue, ?_⟩) ⟨-2*(n+1), 2*(k+1), fun x bounds => ?_⟩
      · rw [formula _ ⟨first.trans last, le_rfl⟩, finish, add_sub_cancel_left]; norm_num
      · rw [formula _ ⟨first.trans bounds.1, bounds.2⟩, min_eq_right
          (by linarith [mul_le_mul_of_nonneg_left bounds.1 positive.le])]
        ring
  have built (k : ℕ) : Zigzag (ripple n) (node 0) (node (k+1)) := by
    induction k with
    | zero => exact cycle 0
    | succ k previous => exact .join previous (cycle (k+1))
  simpa [node, div_self (show (n : ℚ)+1 ≠ 0 by positivity)] using built n

private theorem rippleOscillates (indices : ℕ → ℕ) (rises : StrictMono indices) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, ∃ y, Tendsto (fun n => ripple (indices n) x) atTop (𝓝 y) := by
  intro converges
  let stable := fun p : ℕ × Bool => (Ioo (0 : ℝ) 1)ᶜ ∪
    ⋂ n ≥ p.1, {x | if p.2 then ripple (indices n) x ≤ 2/3 else 1/3 ≤ ripple (indices n) x}
  have closed (p : ℕ × Bool) : IsClosed (stable p) := by
    apply isOpen_Ioo.isClosed_compl.union
    refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    have regular := (rippleSawtooth (indices n)).1
    cases flag : p.2
    · exact isClosed_le continuous_const regular
    · exact isClosed_le regular continuous_const
  have cover : ⋃ p, stable p = Set.univ := by
    apply eq_univ_of_forall
    intro x
    by_cases inside : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨y, limit⟩ := converges x (Ioo_subset_Icc_self inside)
      rcases lt_or_ge y (2/3) with small | large
      · obtain ⟨N, after⟩ := eventually_atTop.1 (limit.eventually (gt_mem_nhds small))
        exact mem_iUnion.2 ⟨(N,true), .inr (mem_iInter₂.2 fun n late => (after n late).le)⟩
      · obtain ⟨N, after⟩ := eventually_atTop.1
          (limit.eventually (lt_mem_nhds (show 1/3 < y by linarith)))
        exact mem_iUnion.2 ⟨(N,false), .inr (mem_iInter₂.2 fun n late => (after n late).le)⟩
    exact mem_iUnion.2 ⟨(0,false), .inl inside⟩
  obtain ⟨x, inside, member⟩ := (dense_iUnion_interior_of_closed closed cover).inter_open_nonempty
    _ isOpen_Ioo (nonempty_Ioo.2 (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨p, near⟩ := mem_iUnion.1 member
  obtain ⟨ε, positive, within⟩ := Metric.mem_nhds_iff.1
    (inter_mem (isOpen_Ioo.mem_nhds inside) (mem_interior_iff_mem_nhds.1 near))
  obtain ⟨n, late, enough⟩ := ((eventually_ge_atTop p.1).and
    ((tendsto_natCast_atTop_atTop.comp rises.tendsto_atTop).eventually
      (eventually_gt_atTop (1/ε)))).exists
  let scale : ℝ := indices n + 1
  let k := ⌊scale*x⌋
  have positiveScale : 0 < scale := by unfold scale; positivity
  have room : 1 < ε * scale := by
    have lower : 1 / ε < (indices n : ℝ) := enough
    unfold scale; nlinarith [(div_lt_iff₀ positive).1 lower]
  have sample (t : ℝ) (bounds : t ∈ Icc (0 : ℝ) 1) :
      if p.2 then 2 * min t (1-t) ≤ 2/3 else 1/3 ≤ 2 * min t (1-t) := by
    let y := ((k : ℝ)+t) / scale
    have close : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have left : (k : ℝ) ≤ scale*x := Int.floor_le _
      have right : scale*x < k+1 := Int.lt_floor_add_one _
      unfold y
      rw [lt_sub_iff_add_lt, lt_div_iff₀ positiveScale, sub_lt_iff_lt_add, div_lt_iff₀ positiveScale]
      constructor <;> linarith [bounds.1, bounds.2]
    have control := mem_iInter₂.1 ((within close).2.resolve_left (not_not.2 (within close).1)) n late
    have value : ripple (indices n) y = 2 * min t (1-t) := by
      change tent (scale * (((k : ℝ)+t) / scale)) = _
      rw [mul_div_cancel₀ _ positiveScale.ne', tentPiece _ bounds]
    rw [← value]
    exact control
  cases flag : p.2
  · have impossible := sample 0 (by norm_num)
    norm_num [flag] at impossible
  · have impossible := sample (1/2) (by norm_num)
    norm_num [flag] at impossible

theorem problem_7_4_203 {I : Type} (large : 𝔠 ≤ #I) : ¬ SeqCompactSpace (I → unitInterval) := by
  classical
  let encode : ℝ ↪ I := Classical.choice (show #ℝ ≤ #I by rwa [mk_real])
  let wave := fun (n : ℕ) (x : unitInterval) =>
    (⟨ripple n x, (rippleSawtooth n).2.1 x.property⟩ : unitInterval)
  let place : unitInterval → I := encode ∘ Subtype.val
  have injective : Injective place := encode.injective.comp Subtype.val_injective
  let terms := fun n => extend place (wave n) (fun _ => 0)
  intro sequential
  obtain ⟨limit, indices, rises, converges⟩ := SeqCompactSpace.tendsto_subseq terms
  apply rippleOscillates indices rises
  intro x member
  let point : unitInterval := ⟨x,member⟩
  refine ⟨(limit (place point)).val, ?_⟩
  have coordinate := tendsto_pi_nhds.1 converges (place point)
  simpa only [terms, comp_apply, injective.extend_apply, wave, point] using
    (tendsto_subtype_rng.1 coordinate)
abbrev SawtoothObstructionToSequentialCompactness := @problem_7_4_203

end Wilansky.TopologyForAnalysis.Chapter07
