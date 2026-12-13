import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! §7.13. Strictly straddling chords miss the function value at the
center. Unrestricted two-point differentiation, in contrast, includes
chords with one endpoint fixed at the center. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {f : ℝ → ℝ} {x d : ℝ}

def exercise_7_13_1_definition (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => slope f p.1 p.2)
    (𝓝[{p : ℝ × ℝ | p.1 < x ∧ x < p.2}] (x, x)) (𝓝 d)

abbrev HasStraddledSlope := exercise_7_13_1_definition

theorem exercise_7_13_1_counterexample :
    ∃ g : ℝ → ℝ, HasStraddledSlope g 0 0 ∧ ¬ DifferentiableAt ℝ g 0 := by
  let g (y : ℝ) := if y = 0 then (1 : ℝ) else 0
  refine ⟨g, ?_, ?_⟩
  · unfold HasStraddledSlope exercise_7_13_1_definition
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun p hp => ?_)
    simp [slope_def_field, g, hp.1.ne, hp.2.ne']
  · intro h
    have hl : Tendsto g (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy =>
        (if_neg (show y ≠ 0 from hy)).symm)
    have he := tendsto_nhds_unique hl (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [g] at he

abbrev StraddlingDoesNotDetectAChangedCenter := exercise_7_13_1_counterexample

private theorem slopeError (f : ℝ → ℝ) (d u v : ℝ) :
    dist (slope f u v) d * |v - u| = |f v - f u - (v - u) * d| := by
  by_cases h : v = u
  · simp [h]
  rw [Real.dist_eq, ← abs_mul, sub_mul, slope_def_field,
    div_mul_cancel₀ _ (sub_ne_zero.mpr h), mul_comm d]

private theorem straddled_of_deriv (hd : HasDerivAt f d x) : HasStraddledSlope f d x := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  have h : ∀ᶠ y in 𝓝 x, |f y - f x - (y - x) * d| ≤ ε / 2 * |y - x| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hd.isLittleO.bound (half_pos hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩ huv
  change max (dist u x) (dist v x) < δ at huv
  have h₁ : |f u - f x - (u - x) * d| ≤ ε / 2 * |u - x| := hsub (max_lt_iff.mp huv).1
  have h₂ : |f v - f x - (v - x) * d| ≤ ε / 2 * |v - x| := hsub (max_lt_iff.mp huv).2
  have hpos := sub_pos.mpr (hu.trans hv)
  apply (mul_lt_mul_iff_left₀ (abs_pos.mpr hpos.ne')).mp
  change dist (slope f u v) d * |v - u| < _
  rw [slopeError, abs_of_pos hpos,
    show f v - f u - (v - u) * d = (f v - f x - (v - x) * d) -
      (f u - f x - (u - x) * d) by ring]
  refine (abs_sub _ _).trans_lt ((add_le_add h₂ h₁).trans_lt ?_)
  rw [abs_of_pos (sub_pos.mpr hv), abs_of_neg (sub_neg.mpr hu)]
  linarith [mul_pos hε hpos]

private theorem deriv_of_straddled (hc : ContinuousAt f x) (hs : HasStraddledSlope f d x) :
    HasDerivAt f d x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs (ε / 2) (half_pos hε)
  have bound (u v : ℝ) (hu : u < x) (hv : x < v) (hu' : dist u x < δ)
      (hv' : dist v x < δ) : dist (slope f u v) d ≤ ε / 2 :=
    (h (x := (u, v)) ⟨hu, hv⟩ (max_lt hu' hv')).le
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyδ
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rcases lt_or_gt_of_ne (show y ≠ x from hy) with hlt | hgt
  · have ht : Tendsto (fun v => slope f y v) (𝓝[>] x) (𝓝 (slope f y x)) := by
      simp only [slope_def_field]
      exact ((hc.tendsto.sub tendsto_const_nhds).div
        (tendsto_id.sub tendsto_const_nhds) (sub_ne_zero.mpr hlt.ne')).mono_left nhdsWithin_le_nhds
    rw [slope_comm f x y]
    refine le_of_tendsto (ht.dist tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x hδ)] with v hv hvδ
    exact bound y v hlt hv hyδ hvδ
  · have ht : Tendsto (fun u => slope f u y) (𝓝[<] x) (𝓝 (slope f x y)) := by
      simp only [slope_def_field]
      exact ((tendsto_const_nhds.sub hc.tendsto).div
        (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.mpr hgt.ne')).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (ht.dist tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x hδ)] with u hu huδ
    exact bound u y hu hgt huδ hyδ

theorem exercise_7_13_1_corrected :
    HasDerivAt f d x ↔ ContinuousAt f x ∧ HasStraddledSlope f d x :=
  ⟨fun hd => ⟨hd.continuousAt, straddled_of_deriv hd⟩,
    fun h => deriv_of_straddled h.1 h.2⟩

abbrev DerivativeIffContinuousAndStraddled := @exercise_7_13_1_corrected

theorem exercise_7_13_2_definition (f : ℝ → ℝ) (d x : ℝ) :
    HasStrictDerivAt f d x ↔
      Tendsto (fun p : ℝ × ℝ => slope f p.2 p.1)
        (𝓝[{p : ℝ × ℝ | p.1 ≠ p.2}] (x, x)) (𝓝 d) := by
  let E := {p : ℝ × ℝ | p.1 ≠ p.2}
  let g := fun p : ℝ × ℝ => |p.1 - p.2|⁻¹ * |f p.1 - f p.2 - (p.1 - p.2) * d|
  have hd : ∀ p ∉ E, g p = 0 := by
    intro p hp
    have he : p.1 = p.2 := not_ne_iff.mp hp
    simp [g, he]
  rw [HasStrictDerivAt, hasDerivAtFilter_iff_tendsto, tendsto_iff_dist_tendsto_zero
    (f := fun p : ℝ × ℝ => slope f p.2 p.1)]
  simp only [Real.norm_eq_abs, smul_eq_mul]
  change Tendsto g (𝓝 (x, x)) (𝓝 0) ↔ _
  rw [← tendsto_inf_principal_nhds_iff_of_forall_eq hd]
  apply tendsto_congr'
  change g =ᶠ[𝓝[E] (x, x)] _
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hn := abs_pos.mpr (sub_ne_zero.mpr (show p.1 ≠ p.2 from hp))
  dsimp [g]
  rw [← slopeError, mul_comm, mul_inv_cancel_right₀ hn.ne']

abbrev StrictDerivativeByUnrestrictedChords := exercise_7_13_2_definition

theorem exercise_7_13_2_b (h : HasStrictDerivAt f d x) : HasDerivAt f d x :=
  h.hasDerivAt

abbrev StrictDerivativeImpliesOrdinaryDerivative := @exercise_7_13_2_b

theorem exercise_7_13_2_c (h : HasStrictDerivAt f d x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) : ContinuousAt (deriv f) x := by
  have hs := (exercise_7_13_2_definition f d x).mp h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs (ε / 2) (half_pos hε)
  filter_upwards [hd, Metric.ball_mem_nhds x hδ] with y hy hyδ
  rw [h.hasDerivAt.deriv]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have ht := hasDerivAt_iff_tendsto_slope.mp hy.hasDerivAt
  refine le_of_tendsto (ht.dist tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds hyδ)] with z hz hzδ
  exact (hb (x := (z, y)) hz (max_lt (Metric.mem_ball.mp hzδ) (Metric.mem_ball.mp hyδ))).le

abbrev StrictDerivativeForcesDerivativeContinuity := @exercise_7_13_2_c

theorem exercise_7_13_2_a :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ ¬ ∃ d, HasStrictDerivAt g d 0 := by
  refine ⟨QuadraticSineWave, example_7_17.1, ?_⟩
  rintro ⟨d, hd⟩
  have hc := exercise_7_13_2_c hd (Eventually.of_forall example_7_17.1)
  exact (example_7_17.2 0).mp hc rfl

abbrev DifferentiableNeedNotBeStrictlyDifferentiable := exercise_7_13_2_a

private noncomputable def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

-- A closed band of centers: each chord based there with length below
-- the cutoff has slope within the prescribed tolerance of q.
private def band (f : ℝ → ℝ) (q : ℚ) (n m : ℕ) : Set ℝ :=
  ⋂ y : ℝ, {u | width m ≤ dist y u} ∪
    {u | |f y - f u - (y - u) * (q : ℝ)| ≤ width n * |y - u|}

private theorem bandClosed (hf : Continuous f) (q : ℚ) (n m : ℕ) :
    IsClosed (band f q n m) := by
  apply isClosed_iInter
  intro y
  exact (isClosed_le continuous_const (continuous_const.dist continuous_id)).union
    (isClosed_le ((continuous_const.sub hf).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).abs
      (continuous_const.mul (continuous_const.sub continuous_id).abs))

private theorem centerInBand (hd : HasDerivAt f d x) {q : ℚ} {n : ℕ}
    (hq : dist d (q : ℝ) < width n) : ∃ m, x ∈ band f q n m := by
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hd) _ (sub_pos.mpr hq)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, mem_iInter.mpr fun y => ?_⟩
  rcases le_or_gt (width m) (dist y x) with he | he
  · exact Or.inl he
  right
  change |f y - f x - (y - x) * (q : ℝ)| ≤ _
  rw [← slopeError]
  by_cases hy : y = x
  · simp [hy]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (dist_triangle _ d _).trans
    (le_of_lt (lt_sub_iff_add_lt.mp (h (x := y) hy (he.trans hm))))

theorem exercise_7_13_6 (hf : Continuous f) :
    IsMeagre {x | DifferentiableAt ℝ f x ∧ ¬ ∃ d, HasStrictDerivAt f d x} := by
  let E := ⋃ q : ℚ, ⋃ n : ℕ, ⋃ m : ℕ, frontier (band f q n m)
  have he : IsMeagre E :=
    isMeagre_iUnion fun q => isMeagre_iUnion fun n => isMeagre_iUnion fun m =>
      (isClosed_frontier.isNowhereDense_iff.mpr
        (interior_frontier (bandClosed hf q n m))).isMeagre
  apply he.mono
  rintro x ⟨hx, hn⟩
  by_contra hout
  refine hn ⟨deriv f x, (exercise_7_13_2_definition _ _ _).mpr ?_⟩
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨n, hnε⟩ := exists_nat_one_div_lt (half_pos hε)
  have hw : 0 < width n := by unfold width; positivity
  obtain ⟨q, hq⟩ := exists_rat_near (deriv f x) hw
  rw [← Real.dist_eq] at hq
  obtain ⟨m, hm⟩ := centerInBand hx.hasDerivAt hq
  have hi : x ∈ interior (band f q n m) := by
    apply (mem_interior_iff_notMem_frontier hm).mpr
    intro hb
    exact hout (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, hb⟩⟩⟩)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hmpos : 0 < width m := by unfold width; positivity
  refine ⟨min δ (width m / 2), lt_min hδ (half_pos hmpos), ?_⟩
  rintro ⟨v, u⟩ huv hdist
  change v ≠ u at huv
  change max (dist v x) (dist u x) < _ at hdist
  obtain ⟨hv, hu⟩ := max_lt_iff.mp hdist
  have hmem : u ∈ band f q n m := hs (Metric.mem_ball.mpr (lt_min_iff.mp hu).1)
  have hlen : dist v u < width m := by
    have ht := dist_triangle v x u
    rw [dist_comm x u] at ht
    linarith [(lt_min_iff.mp hu).2, (lt_min_iff.mp hv).2]
  have hb := (mem_iInter.mp hmem v).resolve_left (not_le.mpr hlen)
  have heq : dist (slope f u v) q ≤ width n := by
    apply (mul_le_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr huv))).mp
    rw [slopeError]
    exact hb
  change dist (slope f u v) (deriv f x) < ε
  refine (dist_triangle _ (q : ℝ) _).trans_lt ?_
  rw [dist_comm (q : ℝ)]
  change width n < ε / 2 at hnε
  linarith

abbrev OrdinaryButNotStrictDerivativePointsAreMeagre := @exercise_7_13_6

end Bruckner.ElementaryRealAnalysis.Chapter07
