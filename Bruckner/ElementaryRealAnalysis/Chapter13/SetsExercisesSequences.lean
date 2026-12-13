import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceHilbert
import Bruckner.ElementaryRealAnalysis.Chapter13.SequenceSpaces
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Perfect
import Mathlib.Topology.GDelta.Basic
import Mathlib.Tactic.Linarith

/-! §13.5, PDF 846–847. Coordinate `i` in `lp` represents coordinate `i+1`.
All closedness tests in Exercise 14 use the ambient supremum distance. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set Topology
open scoped ENNReal

abbrev SupSequences := BoundedRealSequences
abbrev SquareSequences := RealSquareSequences
abbrev NullSequences := {x : SupSequences // Tendsto (fun i => x i) atTop (𝓝 0)}

private theorem coordinate_le (x y : SupSequences) (i : ℕ) :
    dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (x - y) i

private theorem finite_support_limit {x : SupSequences} (h : {i | x i ≠ 0}.Finite) :
    Tendsto (fun i => x i) atTop (𝓝 0) := by
  have he : ∀ᶠ i in atTop, x i = 0 := by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact h
  exact tendsto_nhds_of_eventually_eq he

private theorem truncate_near {x : SupSequences} (hx : Tendsto (fun i => x i) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : SupSequences, {i | y i ≠ 0}.Finite ∧ dist y x < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx (ε / 2) (half_pos hε))
  let f (i : ℕ) := if i < N then x i else 0
  have hf : {i | f i ≠ 0}.Finite :=
    (Set.finite_Iio N).subset fun i hi => by
      by_contra hn
      exact hi (if_neg (show ¬ i < N from hn))
  let y : SupSequences := ⟨f, show Memℓp f ∞ from (memℓp_zero (f := f) hf).of_exponent_ge (show (0 : ℝ≥0∞) ≤ ∞ from bot_le)⟩
  refine ⟨y, hf, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le ?_) (half_lt_self hε)
  intro i
  change ‖f i - x i‖ ≤ ε / 2
  by_cases hi : i < N
  · simpa [f, hi] using (half_pos hε).le
  · simpa [f, hi, dist_zero_right] using (hN i (le_of_not_gt hi)).le

private def rootTail (i : ℕ) : ℝ := √(1 / ((i : ℝ) + 1))

private theorem rootTail_limit : Tendsto rootTail atTop (𝓝 0) := by
  unfold rootTail
  simpa only [Real.sqrt_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt

private def rootSequence : SupSequences :=
  ⟨rootTail, memℓp_infty rootTail_limit.norm.bddAbove_range⟩

private theorem root_not_square : ¬ Memℓp (fun i => rootSequence i) 2 := by
  intro h
  have hs := h.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
  refine hs.congr fun n => ?_
  change ‖√(1 / ((n : ℝ) + 1))‖ ^ (2 : ℝ≥0∞).toReal = 1 / ((↑(n + 1 : ℕ)) : ℝ)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]

private theorem small_exponent_not_closed {p : ℝ≥0∞} (hp : p ≤ 2) :
    ¬ IsClosed {x : SupSequences | Memℓp (fun i => x i) p} := by
  intro hc
  apply root_not_square
  have hm : rootSequence ∈ closure {x : SupSequences | Memℓp (fun i => x i) p} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy, hd⟩ := truncate_near (x := rootSequence) rootTail_limit hε
    exact ⟨y, (memℓp_zero (f := fun i => y i) hy).of_exponent_ge zero_le, by rwa [dist_comm]⟩
  rw [hc.closure_eq] at hm
  exact Memℓp.of_exponent_ge hm hp

theorem exercise_13_5_14_a :
    ¬ IsClosed {x : SupSequences | Memℓp (fun i => x i) 2} :=
  small_exponent_not_closed le_rfl

abbrev SquareSummableNotSupClosed := exercise_13_5_14_a

theorem exercise_13_5_14_b :
    ¬ IsClosed {x : SupSequences | Memℓp (fun i => x i) 1} :=
  small_exponent_not_closed (by norm_num)

abbrev AbsolutelySummableNotSupClosed := exercise_13_5_14_b

theorem exercise_13_5_14_c :
    IsClosed {x : SupSequences | ∃ c : ℝ, Tendsto (fun i => x i) atTop (𝓝 c)} := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u x hu ht
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht _ h3).exists
  obtain ⟨c, hc⟩ := hu n
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq _ h3
  refine ⟨N, fun i hi j hj => ?_⟩
  have hi' := (coordinate_le (u n) x i).trans_lt hn
  have hj' := (coordinate_le (u n) x j).trans_lt hn
  rw [dist_comm] at hi'
  linarith [dist_triangle (x i) (u n i) (x j), dist_triangle (u n i) (u n j) (x j),
    hN i hi j hj]

abbrev ConvergentSequencesSupClosed := exercise_13_5_14_c

theorem exercise_13_5_14_d :
    IsClosed {x : SupSequences | Tendsto (fun i => x i) atTop (𝓝 0)} := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u x hu ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht _ (half_pos hε)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hu n) _ (half_pos hε)] with i hi
  have h := (coordinate_le (u n) x i).trans_lt hn
  rw [dist_comm] at h
  linarith [dist_triangle (x i) (u n i) 0]

abbrev NullSequencesSupClosed := exercise_13_5_14_d

theorem exercise_13_5_14_e : IsClosed {x : SupSequences | ∀ i, 0 ≤ x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) ∞ i).continuous

abbrev NonnegativeSequencesSupClosed := exercise_13_5_14_e

private def constantSequence (a : ℝ) : SupSequences :=
  ⟨fun _ => a, memℓp_infty ⟨‖a‖, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩⟩

theorem exercise_13_5_14_f :
    ¬ IsClosed {x : SupSequences | ∀ i, x i ∈ range ((↑) : ℚ → ℝ)} := by
  intro hc
  have hm : constantSequence (√2) ∈ closure
      {x : SupSequences | ∀ i, x i ∈ range ((↑) : ℚ → ℝ)} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show √2 < √2 + ε by linarith)
    have hd : ‖√2 - (q : ℝ)‖ < ε := by
      rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hq)]
      linarith
    refine ⟨constantSequence q, fun _ => ⟨q, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt
      (lp.norm_le_of_forall_le (norm_nonneg (√2 - (q : ℝ))) fun _ => le_rfl) hd
  rw [hc.closure_eq] at hm
  exact irrational_sqrt_two (hm 0)

abbrev RationalSequencesNotSupClosed := exercise_13_5_14_f

theorem exercise_13_5_15_a : IsClosed HilbertCube13 := by
  rw [HilbertCube13, p834_l63, Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le
    (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 i).continuous.abs continuous_const

abbrev HilbertCubeIsClosed := exercise_13_5_15_a

def StrictHilbertCube : Set SquareSequences := {x | ∀ i, |x i| < 1 / ((i : ℝ) + 1)}

theorem note_309 {r : ℝ} (hr : 0 < r) :
    ¬ Metric.ball (0 : SquareSequences) r ⊆ StrictHilbertCube := by
  obtain ⟨i, hi⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hr)).exists
  let a := 1 / ((i : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  let x : SquareSequences := lp.single (E := fun _ : ℕ => ℝ) 2 i a
  have hx : x ∈ Metric.ball (0 : SquareSequences) r := by
    rw [Metric.mem_ball, dist_zero_right]
    unfold x
    rw [lp.norm_single (p := 2) (by norm_num), Real.norm_eq_abs, abs_of_pos ha]
    exact hi
  intro h
  have hlt := h hx i
  unfold x at hlt
  rw [lp.single_apply_self, abs_of_pos ha] at hlt
  exact lt_irrefl a hlt

abbrev EveryOriginBallExitsStrictHilbertCube := @note_309

theorem exercise_13_5_15_b : ¬ IsOpen StrictHilbertCube := by
  intro ho
  have h0 : (0 : SquareSequences) ∈ StrictHilbertCube := by
    intro i
    change |(0 : ℝ)| < 1 / ((i : ℝ) + 1)
    rw [abs_zero]
    positivity
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho _ h0
  exact note_309 hr hsub

abbrev StrictHilbertCubeIsNotOpen := exercise_13_5_15_b

def FiniteNullSequences : Set NullSequences := {x | {i | x.val i ≠ 0}.Finite}

theorem exercise_13_5_21_e :
    Dense FiniteNullSequences ∧ ¬ IsNowhereDense FiniteNullSequences ∧
    Preperfect FiniteNullSequences ∧ ¬ Perfect FiniteNullSequences := by
  have hd : Dense FiniteNullSequences := by
    intro x
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy, hyx⟩ := truncate_near (x := x.val) x.property hε
    exact ⟨⟨y, finite_support_limit (x := y) hy⟩, hy, by rw [dist_comm]; exact hyx⟩
  let z : NullSequences := ⟨rootSequence, rootTail_limit⟩
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro h
    rw [IsNowhereDense, hd.closure_eq, interior_univ] at h
    exact (Set.nonempty_iff_univ_nonempty.mp ⟨z⟩).ne_empty h
  · refine preperfect_iff_nhds.mpr fun x hx U hU => ?_
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    let d : SupSequences := lp.single (E := fun _ : ℕ => ℝ) ∞ 0 (ε / 2)
    have hn : ‖d‖ = ε / 2 := by
      unfold d
      rw [lp.norm_single (p := ∞) (by simp), Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    have hf : {i | (x.val + d) i ≠ 0}.Finite := by
      change {i | x.val i ≠ 0}.Finite at hx
      refine (hx.insert 0).subset ?_
      intro i hi
      by_cases he : i = 0
      · exact Or.inl he
      · refine Or.inr fun hz => hi ?_
        change x.val i + (lp.single (E := fun _ : ℕ => ℝ) ∞ 0 (ε / 2)) i = 0
        rw [lp.single_apply_ne _ _ _ he, hz, add_zero]
    let y : NullSequences := ⟨x.val + d, finite_support_limit (x := x.val + d) hf⟩
    have he : dist y x = ε / 2 := by
      change dist (x.val + d) x.val = ε / 2
      rw [dist_eq_norm, add_sub_cancel_left, hn]
    exact ⟨y, ⟨hsub (Metric.mem_ball.mpr (he.trans_lt (half_lt_self hε))), hf⟩,
      dist_pos.mp ((half_pos hε).trans_eq he.symm)⟩
  · intro h
    have hm := hd z
    rw [h.closed.closure_eq] at hm
    exact root_not_square ((memℓp_zero (f := fun i => rootSequence i) hm).of_exponent_ge zero_le)

abbrev FiniteSupportInsideNullSequences := exercise_13_5_21_e

end Bruckner.ElementaryRealAnalysis.Chapter13
