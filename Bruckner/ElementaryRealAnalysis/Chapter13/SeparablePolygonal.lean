import Bruckner.ElementaryRealAnalysis.Chapter13.Separable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Exercise 13.7.4 and Note 333. A condition on genuine corners alone
does not constrain an affine graph at all. For a countable family we take
restrictions of polygons specified by rational grid points, including the
points supporting the two end pieces. The interval need not have rational
endpoints. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

variable {a b : ℝ}

def p956_l04 (a b : ℝ) : Set C(Icc a b, ℝ) :=
  {f | ∃ g : ℝ → ℝ, (∀ t : Icc a b, g t = f t) ∧
    (∃ E : Set ℝ, E.Finite ∧ ∀ x ∈ Ioo a b, x ∉ E →
      ∃ m c : ℝ, g =ᶠ[𝓝 x] fun y => m * y + c) ∧
    ∀ x ∈ Ioo a b, derivWithin g (Iic x) x ≠ derivWithin g (Ici x) x →
      x ∈ range ((↑) : ℚ → ℝ) ∧ g x ∈ range ((↑) : ℚ → ℝ)}

abbrev PolygonsWithRationalCorners := p956_l04

private theorem noCorner {g : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ g x) :
    derivWithin g (Iic x) x = derivWithin g (Ici x) x := by
  rw [h.derivWithin (uniqueDiffWithinAt_Iic _), h.derivWithin (uniqueDiffWithinAt_Ici _)]

theorem exercise_13_7_4_obstruction (hab : a ≤ b) :
    (∀ c : ℝ, ContinuousMap.const (Icc a b) c ∈ PolygonsWithRationalCorners a b) ∧
    ¬ (PolygonsWithRationalCorners a b).Countable := by
  have h (c : ℝ) : ContinuousMap.const (Icc a b) c ∈ PolygonsWithRationalCorners a b := by
    refine ⟨fun _ => c, fun _ => rfl, ⟨∅, finite_empty, fun _ _ _ => ?_⟩, ?_⟩
    · exact ⟨0, c, Eventually.of_forall fun _ => by simp⟩
    · intro x _ hne
      exact (hne (noCorner (differentiableAt_const c))).elim
  let F : ℝ → PolygonsWithRationalCorners a b := fun c => ⟨ContinuousMap.const _ c, h c⟩
  have hi : Function.Injective F := by
    intro c d he
    exact congrArg (fun f : PolygonsWithRationalCorners a b =>
      f.val ⟨a, le_rfl, hab⟩) he
  exact ⟨h, fun hc => by
    haveI := hc.to_subtype
    exact not_countable (α := ℝ) hi.countable⟩

abbrev ArbitraryConstantsHaveNoCorners := @exercise_13_7_4_obstruction

private def gridLine (q : ℤ → ℚ) (k : ℤ) (t : ℝ) : ℝ :=
  (1 - (t - k)) * q k + (t - k) * q (k + 1)

private def gridValue (q : ℤ → ℚ) (t : ℝ) := gridLine q ⌊t⌋ t

private theorem gridAtNode (q : ℤ → ℚ) (k : ℤ) : gridValue q k = q k := by
  simp [gridValue, gridLine]

private theorem gridOnCell (q : ℤ → ℚ) (k : ℤ) :
    EqOn (gridValue q) (gridLine q k) (Icc (k : ℝ) (k + 1)) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with h | h
  · rw [gridValue, Int.floor_eq_iff.mpr ⟨ht.1, h⟩]
  · rw [h, show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by simp, gridAtNode]
    simp [gridLine]

private theorem continuousGridValue (q : ℤ → ℚ) : Continuous (gridValue q) := by
  have hc (k : ℤ) : ContinuousOn (gridValue q) (Icc (k : ℝ) (k + 1)) := by
    have h : Continuous (gridLine q k) := by unfold gridLine; fun_prop
    exact h.continuousOn.congr (gridOnCell q k)
  rw [continuous_iff_continuousAt]
  intro t
  let k := ⌊t⌋
  have hl : ContinuousOn (gridValue q) (Icc ((k : ℝ) - 1) k) := by
    simpa using hc (k - 1)
  have hu := hl.union_of_isClosed (hc k) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith : (k : ℝ) - 1 ≤ k)
    (by linarith : (k : ℝ) ≤ k + 1)] at hu
  exact hu.continuousAt (Icc_mem_nhds ((sub_one_lt _).trans_le (Int.floor_le t))
    (Int.lt_floor_add_one t))

def rationalGridMap (a b : ℝ) (n : ℕ) (q : ℤ → ℚ) : C(Icc a b, ℝ) :=
  ⟨fun t => gridValue q (((n : ℝ) + 1) * t.val),
    (continuousGridValue q).comp (continuous_const.mul continuous_subtype_val)⟩

def rationalGridPolygons (a b : ℝ) : Set C(Icc a b, ℝ) :=
  ⋃ n : ℕ, range (rationalGridMap a b n)

private theorem gridIndex {r : ℝ} (hr : 0 < r) (t : Icc a b) :
    ⌊r * t.val⌋ ∈ Icc ⌊r * a⌋ ⌊r * b⌋ :=
  ⟨Int.floor_mono (mul_le_mul_of_nonneg_left t.property.1 hr.le),
    Int.floor_mono (mul_le_mul_of_nonneg_left t.property.2 hr.le)⟩

theorem note_333_vertices (a b : ℝ) :
    rationalGridPolygons a b ⊆ PolygonsWithRationalCorners a b := by
  intro f hf
  obtain ⟨n, q, rfl⟩ := mem_iUnion.mp hf
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  let g : ℝ → ℝ := fun x => gridValue q (r * x)
  let E := (fun k : ℤ => (k : ℝ) / r) '' Icc ⌊r * a⌋ ⌊r * b⌋
  have haff (x : ℝ) (hx : x ∈ Ioo a b) (hne : x ∉ E) :
      ∃ m c : ℝ, g =ᶠ[𝓝 x] fun y => m * y + c := by
    let k := ⌊r * x⌋
    have hl : (k : ℝ) < r * x := by
      refine lt_of_le_of_ne (Int.floor_le _) fun he => hne ?_
      exact ⟨k, gridIndex hr ⟨x, hx.1.le, hx.2.le⟩,
        (div_eq_iff hr.ne').mpr (he.trans (mul_comm _ _))⟩
    have hn : ∀ᶠ y in 𝓝 x, r * y ∈ Icc (k : ℝ) (k + 1) :=
      (continuous_const.mul continuous_id : Continuous (fun y : ℝ => r * y)).continuousAt
        (Icc_mem_nhds hl (Int.lt_floor_add_one _))
    refine ⟨r * ((q (k + 1) : ℝ) - q k),
      (q k : ℝ) - k * ((q (k + 1) : ℝ) - q k), ?_⟩
    filter_upwards [hn] with y hy
    change gridValue q (r * y) = _
    rw [gridOnCell q k hy, gridLine]
    ring
  refine ⟨g, fun _ => rfl, ⟨E, (finite_Icc _ _).image _, haff⟩, ?_⟩
  intro x hx hne
  have he : x ∈ E := by
    by_contra h
    obtain ⟨m, c, hmc⟩ := haff x hx h
    have hd : DifferentiableAt ℝ (fun y : ℝ => m * y + c) x := by fun_prop
    exact hne (noCorner (hd.congr_of_eventuallyEq hmc))
  obtain ⟨k, _, rfl⟩ := he
  refine ⟨⟨(k : ℚ) / ((n : ℚ) + 1), by simp [r]⟩, ⟨q k, ?_⟩⟩
  change (q k : ℝ) = gridValue q (r * (k / r))
  rw [mul_div_cancel₀ _ hr.ne', gridAtNode]

abbrev RationalGridPolygonsHaveRationalCorners := note_333_vertices

private theorem countableGrids (a b : ℝ) : (rationalGridPolygons a b).Countable := by
  classical
  apply countable_iUnion
  intro n
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  let S : Set ℤ := Icc ⌊r * a⌋ (⌊r * b⌋ + 1)
  haveI : Finite S := (finite_Icc _ _).to_subtype
  let extend (u : S → ℚ) (k : ℤ) := if h : k ∈ S then u ⟨k, h⟩ else 0
  refine (countable_range (fun u : S → ℚ => rationalGridMap a b n (extend u))).mono ?_
  rintro _ ⟨q, rfl⟩
  let u (i : S) := q i.val
  refine ⟨u, ContinuousMap.ext fun t => ?_⟩
  have hi := gridIndex hr t
  let k := ⌊r * t.val⌋
  have hk : k ∈ S := ⟨hi.1, hi.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hk' : k + 1 ∈ S := ⟨hi.1.trans (le_add_of_nonneg_right zero_le_one),
    add_le_add hi.2 le_rfl⟩
  change gridLine (extend u) k (r * t.val) = gridLine q k (r * t.val)
  simp [gridLine, extend, hk, hk', u]

private theorem interpolationError {z u v t ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : dist z u < ε) (hv : dist z v < ε) :
    dist z ((1 - t) * u + t * v) < ε := by
  rcases ht.eq_or_lt with h | h
  · simpa [← h] using hu
  rw [Real.dist_eq, abs_lt] at hu hv ⊢
  have hw := sub_nonneg.mpr ht'
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu.1.le hw, mul_lt_mul_of_pos_left hv.1 h]
  · linarith only [mul_le_mul_of_nonneg_left hu.2.le hw, mul_lt_mul_of_pos_left hv.2 h]

theorem note_333 (hab : a ≤ b) (f : C(Icc a b, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (q : ℤ → ℚ), dist f (rationalGridMap a b n q) < ε := by
  let F : ℝ → ℝ := IccExtend hab f
  have hu : UniformContinuous F :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp
      (LipschitzWith.projIcc hab).uniformContinuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  choose q hq using fun k : ℤ =>
    (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt (F (k / r)) (half_pos hε)
  refine ⟨n, q, (ContinuousMap.dist_lt_iff hε).mpr fun x => ?_⟩
  let k := ⌊r * x.val⌋
  have hlo : (k : ℝ) ≤ r * x.val := Int.floor_le _
  have hhi : r * x.val < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have near (i : ℤ) (hi : |r * x.val - i| ≤ 1) : dist (f x) (q i : ℝ) < ε := by
    have hx : dist x.val (i / r) < δ := by
      rw [Real.dist_eq, show x.val - i / r = (r * x.val - i) / r by
          rw [sub_div, mul_div_cancel_left₀ _ hr.ne'],
        abs_div, abs_of_pos hr]
      exact (div_le_div_of_nonneg_right hi hr.le).trans_lt hn
    have he : F x.val = f x := IccExtend_val hab f x
    rw [← he]
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (hclose hx) (hq i)).trans_eq (add_halves ε))
  change dist (f x) (gridLine q k (r * x.val)) < ε
  refine interpolationError (sub_nonneg.mpr hlo) (by linarith) (near k ?_) (near (k + 1) ?_)
  · rw [abs_le]
    constructor <;> linarith
  · rw [Int.cast_add, Int.cast_one, abs_le]
    constructor <;> linarith

abbrev UniformApproximationByRationalGridInterpolation := @note_333

theorem exercise_13_7_4_corrected (hab : a ≤ b) :
    (rationalGridPolygons a b).Countable ∧ Dense (rationalGridPolygons a b) ∧
    rationalGridPolygons a b ⊆ PolygonsWithRationalCorners a b := by
  refine ⟨countableGrids a b, fun f => Metric.mem_closure_iff.mpr ?_, note_333_vertices a b⟩
  intro ε hε
  obtain ⟨n, q, hq⟩ := note_333 hab f ε hε
  exact ⟨_, mem_iUnion.mpr ⟨n, q, rfl⟩, hq⟩

abbrev RationalGridPolygonsAreCountableAndDense := @exercise_13_7_4_corrected

theorem exercise_13_7_4_density (hab : a ≤ b) : Dense (PolygonsWithRationalCorners a b) :=
  (exercise_13_7_4_corrected hab).2.1.mono (note_333_vertices a b)

abbrev RationalCornersAloneStillGiveDensity := @exercise_13_7_4_density

end Bruckner.ElementaryRealAnalysis.Chapter13
