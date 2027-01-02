import Zorich.MathematicalAnalysis2.Chapter11.LebesgueCriterion
import Mathlib.Analysis.Normed.Lp.lpSpace

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Metric
open scoped ENNReal Classical
noncomputable section

namespace CoordinateSpikes

def unitInterval : CoordinateInterval 1 :=
  ⟨fun _ => 0, fun _ => 1, fun _ => zero_le_one⟩

abbrev Point := unitInterval.points
abbrev Target := lp (fun _ : Point => ℝ) ∞

-- PDF 131:4–6. Supply an example for the failure of necessity.
-- Give each point of the unit interval its own coordinate.
def spike (x : Point) : Target := lp.single ∞ x (1 : ℝ)

theorem unitNorm (x : Point) : ‖spike x‖ = 1 := by
  rw [spike, lp.norm_single ENNReal.zero_lt_top, norm_one]

-- Coordinate x records exactly the total length tagged at x.
private theorem coordinateOfSum (T : TaggedPartition unitInterval) (x : Point) :
    RiemannSum spike T x =
      ∑ i ∈ Finset.univ.filter (fun i => T.point i = x), (T.partition.cell i).volume := by
  unfold RiemannSum definition_11_1_6
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, spike]
  by_cases same : T.point i = x
  · rw [if_pos same, same, lp.single_apply_self, mul_one]
  · rw [if_neg same, lp.single_apply_ne _ _ _ (Ne.symm same), mul_zero]

-- All intervals tagged at x lie in [x-d,x+d]. They have pairwise
-- disjoint interiors, hence their combined length is at most 2d.
private theorem smallCoordinate (T : TaggedPartition unitInterval) {d : ℝ}
    (positive : 0 < d) (fine : T.partition.mesh < d) (x : Point) :
    ‖RiemannSum spike T x‖ ≤ 2 * d := by
  let A := Finset.univ.filter fun i => T.point i = x
  let pieces := fun i : A => T.partition.cell i.val
  let box : CoordinateInterval 1 :=
    ⟨fun k => x.val k - d, fun k => x.val k + d, fun _ => by linarith⟩
  have length : box.volume = 2 * d := by
    change (∏ k : Fin 1, (x.val k + d - (x.val k - d))) = 2 * d
    rw [Fin.prod_univ_one]
    ring
  have covered (i : A) : (pieces i).points ⊆ ⋃ _ : Unit, box.points := by
    intro y hy
    have same := (Finset.mem_filter.mp i.property).2
    have member : x.val ∈ (pieces i).points := by
      rw [← same]
      exact T.member i.val
    have diameter : (pieces i).diameter ≤ T.partition.mesh :=
      Finset.le_sup' (fun j => (T.partition.cell j).diameter) (Finset.mem_univ i.val)
    have close := (CoordinateInterval.dist_le_diameter hy member).trans_lt (diameter.trans_lt fine)
    refine mem_iUnion.mpr ⟨(), fun k => ?_⟩
    have coordinate := (dist_pi_lt_iff positive).mp close k
    rw [Real.dist_eq, abs_lt] at coordinate
    change x.val k - d ≤ y k ∧ y k ≤ x.val k + d
    constructor <;> linarith
  have separate : Pairwise fun i j => Disjoint (interior (pieces i).points)
      (interior (pieces j).points) := fun _ _ different =>
    T.partition.disjointInteriors (mt Subtype.ext different)
  have estimate := volumeSumBoundByCover pieces (fun _ : Unit => box) separate covered
  rw [coordinateOfSum, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun i _ => (T.partition.cell i).volume_nonneg)), ← Finset.sum_attach A]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, length] at estimate
  exact estimate

theorem integral : HasRiemannIntegral spike 0 := by
  apply (p125_l42 spike 0).mpr
  intro ε positive
  have radius : 0 < ε / 4 := by positivity
  refine ⟨ε / 4, radius, fun T fine => ?_⟩
  rw [sub_zero]
  exact (lp.norm_le_of_forall_le (mul_pos two_pos radius).le
    (smallCoordinate T radius fine)).trans_lt (by linarith)

-- Move to the right on the lower half, to the left on the upper.
private theorem neighbor (x : Point) {δ : ℝ} (positive : 0 < δ) :
    ∃ y : Point, y ≠ x ∧ dist y x < δ := by
  let t := min (δ / 2) (1 / 2)
  have step : 0 < t := lt_min (half_pos positive) (by norm_num)
  have short : t < δ := (min_le_left _ _).trans_lt (half_lt_self positive)
  have small : t ≤ 1 / 2 := min_le_right _ _
  let y := fun k => if x.val k ≤ 1 / 2 then x.val k + t else x.val k - t
  have belongs : y ∈ unitInterval.points := by
    intro k
    have ends : 0 ≤ x.val k ∧ x.val k ≤ 1 := x.property k
    change 0 ≤ y k ∧ y k ≤ 1
    unfold y
    split <;> constructor <;> linarith
  refine ⟨⟨y, belongs⟩, ?_, ?_⟩
  · intro same
    have equal : y 0 = x.val 0 := congrArg (fun z : Point => z.val 0) same
    unfold y at equal
    split at equal <;> linarith
  · change dist y x.val < δ
    apply (dist_pi_lt_iff positive).mpr
    intro k
    rw [Real.dist_eq, abs_lt]
    unfold y
    split <;> constructor <;> linarith

theorem discontinuous (x : Point) : ¬ ContinuousAt spike x := by
  intro continuous
  obtain ⟨δ, positive, close⟩ := Metric.continuousAt_iff.mp continuous 1 zero_lt_one
  obtain ⟨y, different, near⟩ := neighbor x positive
  have estimate := close near
  rw [dist_eq_norm] at estimate
  have impossible := (lp.norm_apply_le_norm ENNReal.top_ne_zero (spike y - spike x) y).trans_lt
    estimate
  rw [lp.coeFn_sub, Pi.sub_apply, spike, spike, lp.single_apply_self,
    lp.single_apply_ne _ _ _ different, sub_zero, norm_one] at impossible
  exact lt_irrefl _ impossible

end CoordinateSpikes

open CoordinateSpikes in
theorem remark_11_1_2_necessity :
    CompleteSpace Target ∧ unitInterval.Nondegenerate ∧
    (∀ x, ‖spike x‖ = 1) ∧ HasRiemannIntegral spike 0 ∧
    (∀ x, ¬ ContinuousAt spike x) ∧ ¬ AlmostEverywhereOn unitInterval.points (ContinuousAt spike) := by
  have proper : unitInterval.Nondegenerate := fun _ => zero_lt_one
  refine ⟨inferInstance, proper, unitNorm, integral, discontinuous, fun null => ?_⟩
  apply lemma_11_1_2_d unitInterval proper
  apply lemma_11_1_2_c null
  exact fun x hx => ⟨⟨x, hx⟩, discontinuous _, rfl⟩

abbrev IntegrableNowhereContinuousBanachValuedFunction := remark_11_1_2_necessity

end
end Zorich.MathematicalAnalysis2.Chapter11
