import Bruckner.ElementaryRealAnalysis.Chapter13.TypicalCurves
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FunProp

/-! Theorem 13.116. Interpolate the original heights on a fine mesh and
superpose a triangular wave. End with a half-period, so every point (even
an endpoint) lies between a peak on its left and a trough on its right. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

variable {a b h δ ε : ℝ}

private def blend13 (G : ℝ → ℝ) (h x u : ℝ) :=
  (1 - u) * G (x - u * h) + u * G (x + (1 - u) * h)

private def mesh13 (G : ℝ → ℝ) (a h x : ℝ) :=
  blend13 G h x (Int.fract ((x - a) / h))

private def tooth13 (w : ℝ) := |4 * Int.fract w - 2| - 1

private theorem tooth13_continuous : Continuous tooth13 := by
  have hc : Continuous (fun u : ℝ => |4 * u - 2| - 1) := by fun_prop
  exact hc.continuousOn.comp_fract'' (by norm_num)

private theorem tooth13_bound (w : ℝ) : |tooth13 w| ≤ 1 := by
  have ht : |4 * Int.fract w - 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg w, Int.fract_lt_one w]
  unfold tooth13
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (4 * Int.fract w - 2)]

private theorem mesh13_continuous {G : ℝ → ℝ} (hc : Continuous G) (a h : ℝ) :
    Continuous (mesh13 G a h) := by
  have hb : Continuous (Function.uncurry (blend13 G h)) := by
    unfold Function.uncurry blend13
    fun_prop
  exact hb.continuousOn.comp_fract (s := fun x => (x - a) / h)
    (by fun_prop) (fun x => by simp [blend13])

private theorem mesh13_close {G : ℝ → ℝ} (hG : ∀ {x y}, dist x y < δ → dist (G x) (G y) < ε)
    (hh : 0 < h) (hd : h < δ) (a x : ℝ) : |mesh13 G a h x - G x| < ε := by
  let u := Int.fract ((x - a) / h)
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hv : 0 < 1 - u := sub_pos.mpr (Int.fract_lt_one _)
  have hl := hG (x := x - u * h) (y := x) (by
    rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg hu hh.le)]
    exact (mul_le_of_le_one_left hh.le (by linarith : u ≤ 1)).trans_lt hd)
  have hr := hG (x := x + (1 - u) * h) (y := x) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hv hh)]
    exact (mul_le_of_le_one_left hh.le (by linarith : 1 - u ≤ 1)).trans_lt hd)
  rw [Real.dist_eq, abs_lt] at hl hr
  change |(1 - u) * G (x - u * h) + u * G (x + (1 - u) * h) - G x| < ε
  rw [abs_lt]
  constructor
  · linarith only [mul_lt_mul_of_pos_left hl.1 hv, mul_le_mul_of_nonneg_left hr.1.le hu]
  · linarith only [mul_lt_mul_of_pos_left hl.2 hv, mul_le_mul_of_nonneg_left hr.2.le hu]

private theorem bracket13 (hh : 0 < h) (N : ℤ) (he : b - a = ((N : ℝ) + 1 / 2) * h)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ y ∈ Icc a b, ∃ z ∈ Icc a b, y ≤ x ∧ x ≤ z ∧ x - y < h ∧ z - x < h ∧
      tooth13 ((y - a) / h) = 1 ∧ tooth13 ((z - a) / h) = -1 := by
  let w := (x - a) / h
  let i := ⌊w⌋
  let j := ⌈w - 1 / 2⌉
  have hw : w * h = x - a := div_mul_cancel₀ _ hh.ne'
  have hi : 0 ≤ (i : ℝ) :=
    by exact_mod_cast (Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hx.1) hh.le) : 0 ≤ i)
  have hj : (j : ℝ) ≤ N := Int.cast_le.mpr (Int.ceil_le.mpr (by
    have hwb : w ≤ (N : ℝ) + 1 / 2 := (div_le_iff₀ hh).mpr (by linarith [hx.2])
    linarith))
  let y := a + (i : ℝ) * h
  let z := a + ((j : ℝ) + 1 / 2) * h
  have hy : y ≤ x := by
    unfold y
    linarith [mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ w from Int.floor_le _) hh.le]
  have hz : x ≤ z := by
    unfold z
    linarith [mul_le_mul_of_nonneg_right (show w - 1 / 2 ≤ (j : ℝ) from Int.le_ceil _) hh.le]
  refine ⟨y, ⟨le_add_of_nonneg_right (mul_nonneg hi hh.le), hy.trans hx.2⟩,
    z, ⟨hx.1.trans hz, ?_⟩, hy, hz, ?_, ?_, ?_, ?_⟩
  · unfold z
    linarith [mul_le_mul_of_nonneg_right hj hh.le]
  · unfold y
    linarith [mul_lt_mul_of_pos_right (show w < (i : ℝ) + 1 from Int.lt_floor_add_one _) hh]
  · unfold z
    linarith [mul_lt_mul_of_pos_right
      (show (j : ℝ) < w - 1 / 2 + 1 from Int.ceil_lt_add_one _) hh]
  · unfold y tooth13
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne', Int.fract_intCast]
    norm_num
  · unfold z tooth13
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne', Int.fract_intCast_add,
      Int.fract_eq_self.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1)]
    norm_num

/-- A steep downward secant bracketing `x` rules out the increasing
tilted window; equality with one of the two endpoints is allowed. -/
theorem p940_l16 {f : ℝ → ℝ} {x y z m M r : ℝ} (hm : -M ≤ m)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hyx : y ≤ x) (hxz : x ≤ z)
    (hl : x - y < r) (hr : z - x < r) (hs : M * (z - y) < f y - f z) :
    ¬ RisingWindow13 (Icc a b) f x m r := by
  rintro ⟨h₁, h₂⟩
  have h₃ : f y - m * y ≤ f x - m * x := by
    rcases hyx.eq_or_lt with rfl | h
    · exact le_rfl
    exact h₁ y hy ⟨by linarith, h⟩
  have h₄ : f x - m * x ≤ f z - m * z := by
    rcases hxz.eq_or_lt with rfl | h
    · exact le_rfl
    exact h₂ z hz ⟨h, by linarith⟩
  linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hyx.trans hxz))]

abbrev SteepDownwardBracketsExcludeBoundedRisingCrossings := @p940_l16

theorem figure_13_10 (hab : a < b) (g : C(Icc a b, ℝ)) (hε : 0 < ε) (M : ℝ) (hM : 0 < M) :
    ∃ f ∈ Metric.ball g ε, ∀ x ∈ Icc a b,
      ∃ y ∈ Icc a b, ∃ z ∈ Icc a b, y ≤ x ∧ x ≤ z ∧ z - y < 1 / M ∧
        M * (z - y) < curveValue13 f y - curveValue13 f z := by
  let G : ℝ → ℝ := g ∘ projIcc a b hab.le
  have hG : UniformContinuous G :=
    (CompactSpace.uniformContinuous_of_continuous g.continuous).comp
      (LipschitzWith.projIcc hab.le).uniformContinuous
  let e := ε / 8
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hG e he
  have hu : ∀ {x y : ℝ}, dist x y < δ → dist (G x) (G y) < e := @huc
  let r := min δ (min (1 / M) (e / M))
  have hr : 0 < r := lt_min hδ (lt_min (one_div_pos.mpr hM) (div_pos he hM))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (b - a) / r)
  let h := (b - a) / ((N : ℝ) + 1 / 2)
  have hden : 0 < (N : ℝ) + 1 / 2 := by positivity
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hden
  have heq : b - a = ((N : ℝ) + 1 / 2) * h := (mul_div_cancel₀ _ hden.ne').symm
  have hsmall : 2 * h < r := by
    have hN' := (div_lt_iff₀ hr).mp hN
    apply (mul_lt_mul_iff_left₀ hden).mp
    linarith
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨h₂, h₃⟩ := lt_min_iff.mp h₂
  let F (t : ℝ) := mesh13 G a h t + ε / 2 * tooth13 ((t - a) / h)
  have hF : Continuous F := (mesh13_continuous hG.continuous a h).add
    (continuous_const.mul (tooth13_continuous.comp
      ((continuous_id.sub (continuous_const (y := a))).div_const h)))
  let f : C(Icc a b, ℝ) := ⟨fun t => F t, hF.comp continuous_subtype_val⟩
  have approx := mesh13_close hu hh (show h < δ by linarith) a
  refine ⟨f, Metric.mem_ball.mpr ((ContinuousMap.dist_lt_iff hε).mpr ?_), ?_⟩
  · intro t
    have ht : G t = g t := by simp [G, projIcc_of_mem hab.le t.property]
    change dist (F t) (g t) < ε
    rw [← ht, Real.dist_eq]
    unfold F
    have hbound := abs_le.mp (tooth13_bound (((t : ℝ) - a) / h))
    have hnear := abs_lt.mp (approx (t : ℝ))
    rw [abs_lt]
    constructor <;> linarith only [hnear.1, hnear.2, show e = ε / 8 from rfl, hε,
      mul_le_mul_of_nonneg_left hbound.1 hε.le, mul_le_mul_of_nonneg_left hbound.2 hε.le]
  intro x hx
  obtain ⟨y, hy, z, hz, hyx, hxz, hl, hr', ey, ez⟩ :=
    bracket13 hh (N : ℤ) (by simpa using heq) hx
  have hzy : z - y < 2 * h := by linarith
  refine ⟨y, hy, z, hz, hyx, hxz, hzy.trans h₂, ?_⟩
  have hg := hu (x := z) (y := y) (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hyx.trans hxz))]
    exact hzy.trans h₁)
  rw [Real.dist_eq, abs_lt] at hg
  have hm := (lt_div_iff₀ hM).mp (hzy.trans h₃)
  rw [curveValue13_apply _ hy, curveValue13_apply _ hz]
  change M * (z - y) < F y - F z
  unfold F
  rw [ey, ez]
  linarith only [hm, (abs_lt.mp (approx y)).1, (abs_lt.mp (approx z)).2, hg.2,
    show e = ε / 8 from rfl, hε]

abbrev ArbitrarilyCloseSawtoothWithShortSteepBrackets := @figure_13_10

theorem p940_l12 (hab : a < b) (n : ℕ) : Dense (BoundedRisingCrossings a b n)ᶜ := by
  rw [Metric.dense_iff]
  intro g ε hε
  obtain ⟨f, hf, hp⟩ := figure_13_10 hab g hε ((n : ℝ) + 1) (by positivity)
  refine ⟨f, hf, ?_⟩
  rintro ⟨m, hm, x, hx, hw⟩
  obtain ⟨y, hy, z, hz, hyx, hxz, hzy, hs⟩ := hp x hx
  exact p940_l16 hm.1 hy hz hyx hxz (by linarith) (by linarith) hs hw

abbrev BoundedRisingCrossingsHaveDenseComplement := @p940_l12

theorem p939_l21 (hab : a < b) (n : ℕ) : IsNowhereDense (BoundedRisingCrossings a b n) :=
  (isClosed_isNowhereDense_iff_compl.mpr ⟨(p940_l10 a b n).isOpen_compl, p940_l12 hab n⟩).2

abbrev BoundedRisingCrossingsAreNowhereDense := @p939_l21

theorem p940_l21 (hab : a < b) : IsMeagre (RisingCrossings a b) :=
  isMeagre_iUnion fun n => (p939_l21 hab n).isMeagre

abbrev RisingCrossingsAreMeagre := @p940_l21

theorem p940_l23 (hab : a < b) :
    IsMeagre (FallingCrossings a b) ∧ IsMeagre (RisingCrossings a b ∪ FallingCrossings a b) := by
  have h : IsMeagre (FallingCrossings a b) :=
    (p940_l21 hab).preimage_of_isOpenMap continuous_neg (Homeomorph.neg _).isOpenMap
  exact ⟨h, (p940_l21 hab).union h⟩

abbrev FallingAndAllCrossingsAreMeagre := @p940_l23

theorem p940_l24 (a b : ℝ) :
    NoLineCrossings a b = (RisingCrossings a b ∪ FallingCrossings a b)ᶜ := by
  ext g
  rw [mem_compl_iff, ← p939_l08, not_not]

abbrev CrossingFreeCurvesAreTheComplementOfBothUnions := p940_l24

theorem theorem_13_116 (hab : a < b) : NoLineCrossings a b ∈ residual C(Icc a b, ℝ) := by
  rw [p940_l24]
  exact (p940_l23 hab).2

abbrev ContinuousCurvesCrossingNoLineAreResidual := @theorem_13_116

theorem p938_l21 (hab : a < b) : Dense (NoLineCrossings a b) ∧ (NoLineCrossings a b).Nonempty :=
  let hd := dense_of_mem_residual (theorem_13_116 hab)
  ⟨hd, hd.nonempty⟩

abbrev CrossingFreeCurvesExistInEveryBall := @p938_l21

end Bruckner.ElementaryRealAnalysis.Chapter13
