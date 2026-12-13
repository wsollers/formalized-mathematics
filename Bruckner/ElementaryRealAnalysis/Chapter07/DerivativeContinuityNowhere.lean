import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Note 168, the stronger existence assertion. In the sup metric, a small
high-frequency perturbation forces a steep nearby secant at every point.
Intersect the interiors of these conditions by Baire's theorem. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Real
open scoped Topology

noncomputable section

private abbrev ClosedUnit := Icc (0 : ℝ) 1

private def wave (b : ℝ) (x : ClosedUnit) : ℝ := cos ((x : ℝ) * b * (2 * π))

-- A whole half-period fits even near either endpoint: take the integer
-- part of (b-1)x, not of bx, to leave room for the second sample.
private theorem nearbyPeaks {b : ℝ} (hb : 1 < b) (x : ClosedUnit) :
    (∃ y : ClosedUnit, dist y x < 2 / b ∧ wave b y = 1) ∧
    (∃ z : ClosedUnit, dist z x < 2 / b ∧ wave b z = -1) := by
  have hp : 0 < b := zero_lt_one.trans hb
  let k := ⌊(b - 1) * (x : ℝ)⌋₊
  have hk : (k : ℝ) ≤ (b - 1) * (x : ℝ) :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr hb.le) x.2.1)
  have hk' : (b - 1) * (x : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₁ : (k : ℝ) ≤ b - 1 :=
    hk.trans (mul_le_of_le_one_right (sub_nonneg.mpr hb.le) x.2.2)
  have near (a : ℝ) (ha : (k : ℝ) ≤ a) (ha' : a ≤ (k : ℝ) + 1) :
      a / b ∈ ClosedUnit ∧ |a / b - (x : ℝ)| < 2 / b := by
    refine ⟨⟨div_nonneg ((Nat.cast_nonneg _).trans ha) hp.le, (div_le_iff₀ hp).mpr
      (by linarith)⟩, ?_⟩
    have he : |a / b - (x : ℝ)| * b = |a - (x : ℝ) * b| := by
      calc
        _ = |a / b - (x : ℝ)| * |b| := by rw [abs_of_pos hp]
        _ = _ := by rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
    rw [lt_div_iff₀ hp, he, abs_lt]
    constructor <;> nlinarith [x.2.1, x.2.2]
  obtain ⟨hy, hy'⟩ := near k le_rfl (by linarith)
  obtain ⟨hz, hz'⟩ := near ((k : ℝ) + 1 / 2) (by linarith) (by linarith)
  refine ⟨⟨⟨_, hy⟩, ?_, ?_⟩, ⟨_, hz⟩, ?_, ?_⟩
  · rwa [Subtype.dist_eq, Real.dist_eq]
  · change cos (((k : ℝ) / b) * b * (2 * π)) = 1
    rw [div_mul_cancel₀ _ hp.ne', cos_nat_mul_two_pi]
  · rwa [Subtype.dist_eq, Real.dist_eq]
  · change cos ((((k : ℝ) + 1 / 2) / b) * b * (2 * π)) = -1
    rw [div_mul_cancel₀ _ hp.ne', show ((k : ℝ) + 1 / 2) * (2 * π) =
      (k : ℝ) * (2 * π) + π by ring, cos_nat_mul_two_pi_add_pi]

private def Steep (n : ℕ) : Set C(ClosedUnit, ℝ) :=
  {f | ∀ x : ClosedUnit, ∃ y : ClosedUnit, dist y x < 1 / ((n : ℝ) + 1) ∧
    ((n : ℝ) + 1) * dist y x < |f y - f x|}

private theorem denseSteep (n : ℕ) : Dense (interior (Steep n)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let t := ε / 8
  let m := (n : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) t ht
  let r := min δ (min (1 / m) (t / m))
  have hr : 0 < r := lt_min hδ (lt_min (one_div_pos.mpr hm) (div_pos ht hm))
  obtain ⟨b, hb⟩ := exists_gt (max 1 (2 / r))
  obtain ⟨hb₁, hb₂⟩ := max_lt_iff.mp hb
  have hbr : 2 / b < r := (div_lt_iff₀ (zero_lt_one.trans hb₁)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hb₂)
  have hw : Continuous (wave b) := by
    unfold wave
    exact Real.continuous_cos.comp ((continuous_subtype_val.mul continuous_const).mul continuous_const)
  let g : C(ClosedUnit, ℝ) := ⟨fun y => f y + (ε / 2) * wave b y,
    f.continuous.add (continuous_const.mul hw)⟩
  refine ⟨g, Metric.mem_ball.mpr ((ContinuousMap.dist_lt_iff hε).mpr ?_), ?_⟩
  · intro y
    change dist (f y + ε / 2 * wave b y) (f y) < ε
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
    exact (mul_le_of_le_one_right (half_pos hε).le (abs_cos_le_one _)).trans_lt
      (half_lt_self hε)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨t, ht, ?_⟩
  intro p hp x
  have hpg := (ContinuousMap.dist_lt_iff ht).mp (Metric.mem_ball.mp hp)
  by_contra hbad
  have estimates (y : ClosedUnit) (hy : dist y x < 2 / b) :
      |f y - f x| < t ∧ |p y - (f y + ε / 2 * wave b y)| < t ∧ |p y - p x| < t := by
    obtain ⟨hyδ, hy'⟩ := lt_min_iff.mp (hy.trans hbr)
    obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp hy'
    have hle : |p y - p x| ≤ m * dist y x :=
      le_of_not_gt fun h => hbad ⟨y, hy₁, h⟩
    have hmt := (lt_div_iff₀ hm).mp hy₂
    rw [mul_comm] at hmt
    refine ⟨?_, ?_, hle.trans_lt hmt⟩
    · rw [← Real.dist_eq]
      exact huc hyδ
    · rw [← Real.dist_eq]
      exact hpg y
  obtain ⟨⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩ := nearbyPeaks hb₁ x
  obtain ⟨fy, py, dy⟩ := estimates y hy
  obtain ⟨fz, pz, dz⟩ := estimates z hz
  rw [ey] at py
  rw [ez] at pz
  have he : t = ε / 8 := rfl
  linarith only [he, ht, (abs_lt.mp fy).1, (abs_lt.mp fz).2, (abs_lt.mp py).1,
    (abs_lt.mp pz).2, (abs_lt.mp dy).2, (abs_lt.mp dz).1]

theorem note_168 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ f (Icc 0 1) x := by
  have hdense : Dense (⋂ n : ℕ, interior (Steep n)) :=
    dense_iInter_of_isOpen_nat (fun _ => isOpen_interior) denseSteep
  obtain ⟨p, hp⟩ := hdense.nonempty
  let f := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (p : ClosedUnit → ℝ)
  have hc : Continuous f := continuous_IccExtend_iff.mpr p.continuous
  refine ⟨f, hc.continuousOn, ?_⟩
  intro x hx hd
  let u : ClosedUnit := ⟨x, hx⟩
  let d := derivWithin f (Icc 0 1) x
  have hder : HasDerivWithinAt f d (Icc 0 1) x := hd.hasDerivWithinAt
  have hl := hder.limsup_norm_slope_le (lt_add_one ‖d‖)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hl)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (‖d‖ + 1) (1 / δ))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hnδ : 1 / ((n : ℝ) + 1) < δ :=
    (one_div_lt (by positivity) hδ).mpr (by linarith)
  have hs : p ∈ Steep n := interior_subset (mem_iInter.mp hp n)
  obtain ⟨v, hv, he⟩ := hs u
  have hvu : 0 < dist v u := by
    apply dist_pos.mpr
    intro heq
    rw [heq, dist_self, mul_zero, sub_self, abs_zero] at he
    exact lt_irrefl _ he
  have hnear : dist (v : ℝ) x < δ := hv.trans hnδ
  have hb := h hnear v.2
  change ‖(v : ℝ) - (u : ℝ)‖⁻¹ * ‖f v - f u‖ < ‖d‖ + 1 at hb
  simp only [f, IccExtend_val, Real.norm_eq_abs, ← Real.dist_eq (v : ℝ) (u : ℝ),
    ← Subtype.dist_eq v u] at hb
  have hu := (inv_mul_lt_iff₀' hvu).mp hb
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
    (show ‖d‖ + 1 ≤ (n : ℝ) + 1 by linarith) hvu.le)) (he.trans hu)

abbrev ContinuousAndNowhereDifferentiableOnTheClosedUnitInterval := note_168

end
end Bruckner.ElementaryRealAnalysis.Chapter07
