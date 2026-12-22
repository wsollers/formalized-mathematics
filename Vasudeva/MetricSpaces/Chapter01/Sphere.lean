import Vasudeva.MetricSpaces.Chapter01.Cauchy
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology
open scoped ComplexConjugate

abbrev ThreeSpace := WithLp 2 (ℂ × ℝ)
def scale (z : ℂ) := 1 + ‖z‖ ^ 2
lemma scale_pos (z : ℂ) : 0 < scale z := by unfold scale; positivity

def stereo : Option ℂ → ThreeSpace
  | none => WithLp.toLp 2 (0, 1)
  | some z => WithLp.toLp 2 (⟨2*z.re / scale z, 2*z.im / scale z⟩,
      (‖z‖^2 - 1) / scale z)

def fromSphere (p : ThreeSpace) : Option ℂ :=
  if p.snd = 1 then none else some ⟨p.fst.re / (1-p.snd), p.fst.im / (1-p.snd)⟩

theorem p041_l01 : Function.LeftInverse fromSphere stereo ∧
    ∀ z, ‖stereo z‖ ^ 2 = 1 := by
  constructor
  · rintro (_ | z)
    · simp [fromSphere, stereo]
    have north : (‖z‖^2 - 1) / scale z ≠ 1 := by
      rw [ne_eq, div_eq_iff (scale_pos z).ne']
      unfold scale; linarith
    have factor : 1 - (‖z‖^2 - 1) / scale z = 2 / scale z := by
      have := scale_pos z
      field_simp
      unfold scale
      ring
    simp only [fromSphere, stereo, WithLp.toLp_snd, WithLp.toLp_fst, if_neg north, factor,
      Option.some.injEq]
    have := scale_pos z
    apply Complex.ext <;> dsimp <;> field_simp
  · rintro (_ | z)
    · simp [stereo, WithLp.prod_norm_sq_eq_of_L2]
    simp only [stereo, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_snd, WithLp.toLp_fst,
      Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    have := scale_pos z
    field_simp
    simp only [scale, Complex.sq_norm, Complex.normSq_apply]
    ring
abbrev StereographicCoordinates := p041_l01

theorem p040_l44 : range stereo = {p | ‖p‖^2 = (1 : ℝ)} := by
  refine Subset.antisymm (range_subset_iff.mpr p041_l01.2) ?_
  intro point sphere
  change ‖point‖ ^ 2 = 1 at sphere
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at sphere
  by_cases north : point.snd = 1
  · have zero : point.fst = 0 := by
      rw [north] at sphere
      exact norm_eq_zero.mp (by nlinarith)
    exact ⟨none, (WithLp.equiv 2 _).injective (Prod.ext zero.symm north.symm)⟩
  let z : ℂ := ⟨point.fst.re / (1-point.snd), point.fst.im / (1-point.snd)⟩
  have denominator : 1-point.snd ≠ 0 := sub_ne_zero.mpr (Ne.symm north)
  have size : ‖z‖^2 = (1 + point.snd) / (1 - point.snd) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, z] at sphere ⊢
    field_simp
    nlinarith
  have factor : scale z = 2 / (1 - point.snd) := by
    rw [scale, size]; field_simp; ring
  refine ⟨some z, (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)⟩
  · change (⟨2*z.re / scale z, 2*z.im / scale z⟩ : ℂ) = point.fst
    rw [factor]
    apply Complex.ext <;> dsimp [z] <;> field_simp
  · change (‖z‖^2 - 1) / scale z = point.snd
    rw [factor, size]; field_simp; ring
abbrev SphereParametrization := p040_l44

def chord (x y : Option ℂ) := dist (stereo x) (stereo y)

theorem p041_l12 (z w : ℂ) :
    chord (some z) (some w) = 2 * ‖z-w‖ / (Real.sqrt (scale z) * Real.sqrt (scale w)) ∧
    chord (some z) none = 2 / Real.sqrt (scale z) := by
  have left := scale_pos z
  have right := scale_pos w
  constructor
  · apply (sq_eq_sq₀ (show 0 ≤ chord _ _ from dist_nonneg) (by positivity)).mp
    rw [chord, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), div_pow, mul_pow,
      mul_pow, Real.sq_sqrt left.le, Real.sq_sqrt right.le]
    simp only [stereo, WithLp.toLp_fst, WithLp.toLp_snd, Complex.dist_eq, Real.dist_eq, sq_abs,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp
    simp only [scale, Complex.sq_norm, Complex.normSq_apply]
    ring
  · apply (sq_eq_sq₀ (show 0 ≤ chord _ _ from dist_nonneg) (by positivity)).mp
    rw [chord, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt left.le]
    simp only [stereo, WithLp.toLp_fst, WithLp.toLp_snd, dist_zero_right, Real.dist_eq, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    field_simp
    simp only [scale, Complex.sq_norm, Complex.normSq_apply]
    ring
abbrev ChordFormulae := p041_l12

theorem example_1_2_2_xiii : definition_1_2_1 chord := pullMetric p041_l01.1.injective
abbrev ChordalMetric := example_1_2_2_xiii

theorem equation_1_8 (z w : ℂ) : ‖1 + z*w‖ ^ 2 ≤ scale z * scale w := by
  have triangle := norm_add_le (1 : ℂ) (z*w)
  rw [norm_one, norm_mul] at triangle
  unfold scale
  exact (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans (by nlinarith [sq_nonneg (‖z‖ - ‖w‖)])
abbrev ComplexProductBound := equation_1_8

theorem p041_l49 (x y z : ℂ) :
    (x-y)*(1+conj z*z) = (x-z)*(1+conj z*y) + (z-y)*(1+conj z*x) := by ring
abbrev ThreePointIdentity := p041_l49

theorem equation_1_9 (x y z : ℂ) :
    ‖x-y‖ * scale z ≤ ‖x-z‖ * Real.sqrt (scale z) * Real.sqrt (scale y) +
      ‖z-y‖ * Real.sqrt (scale z) * Real.sqrt (scale x) := by
  have tri := example_1_2_2_xiii.triangle (some x) (some z) (some y)
  rw [(p041_l12 x y).1, (p041_l12 x z).1, (p041_l12 z y).1] at tri
  have hx := scale_pos x
  have hy := scale_pos y
  have hz := scale_pos z
  field_simp at tri
  have amplified := mul_le_mul_of_nonneg_right tri (Real.sqrt_nonneg (scale z))
  nlinarith [congrArg (fun a => ‖x-y‖ * a) (Real.sq_sqrt hz.le)]
abbrev WeightedChordTriangle := equation_1_9

theorem p042_l08 (x y : Option ℂ) :
    chord x y ≤ chord x none + chord none y ∧
    chord x none ≤ chord x y + chord y none ∧
    chord none y ≤ chord none x + chord x y :=
  ⟨example_1_2_2_xiii.triangle _ _ _, example_1_2_2_xiii.triangle _ _ _,
    example_1_2_2_xiii.triangle _ _ _⟩
abbrev NorthPoleTriangles := p042_l08

theorem example_1_4_14_iii : CompleteFor chord := by
  intro u cauchy
  have lifted : CauchySeq (stereo ∘ u) := Metric.cauchySeq_iff.mpr cauchy
  obtain ⟨p, tends⟩ := cauchySeq_tendsto_of_complete lifted
  have closed : IsClosed (range stereo) := by
    rw [p040_l44]
    exact isClosed_eq (continuous_norm.pow 2) continuous_const
  obtain ⟨z, rfl⟩ := closed.mem_of_tendsto tends
    (Eventually.of_forall fun n => mem_range_self (u n))
  exact ⟨z, Metric.tendsto_atTop.mp tends⟩
abbrev CompleteExtendedComplexPlane := example_1_4_14_iii

def realChord (x y : ℝ) :=
  |x-y| / (Real.sqrt (1+x^2) * Real.sqrt (1+y^2))
def equator (x : ℝ) : Option ℂ := some (x : ℂ)

theorem p061_l01 (x y : ℝ) : chord (equator x) (equator y) = 2 * realChord x y := by
  rw [equator, equator, (p041_l12 _ _).1, ← Complex.ofReal_sub]
  simp only [scale, realChord, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_div_assoc]
abbrev RealChordRestriction := p061_l01

theorem p061_l12 : definition_1_2_1 realChord := by
  have metric := example_1_2_2_xiii
  refine ⟨inferInstance, fun x y => by unfold realChord; positivity, ?_, ?_, ?_⟩
  · intro x y
    have separates := metric.zero (equator x) (equator y)
    rw [p061_l01] at separates
    simpa [equator] using separates
  · intro x y; rw [realChord, realChord, abs_sub_comm, mul_comm]
  · intro x y z
    have bound := metric.triangle (equator x) (equator y) (equator z)
    simp only [p061_l01] at bound
    linarith
abbrev RealChordMetric := p061_l12

def countingReal (n : ℕ) := (n : ℝ)+1

theorem p061_l15 : Tendsto (stereo ∘ equator ∘ countingReal) atTop (𝓝 (stereo none)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have upper : Tendsto (fun n => 2 * (1 / countingReal n)) atTop (𝓝 0) := by
    simpa [countingReal] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) (fun n => ?_)
  change chord (some (countingReal n : ℂ)) none ≤ _
  rw [(p041_l12 (countingReal n : ℂ) 0).2, scale, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_div_assoc,
    mul_one]
  have positive : 0 < countingReal n := by unfold countingReal; positivity
  exact div_le_div_of_nonneg_left (by norm_num) positive (by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + countingReal n ^ 2 by positivity),
      Real.sqrt_nonneg (1 + countingReal n ^ 2)])
abbrev CountingApproachesPole := p061_l15

theorem p061_l67 (p : ℝ) : Tendsto (fun n => realChord (countingReal n) p) atTop
    (𝓝 (1 / Real.sqrt (1+p^2))) ∧ 0 < 1 / Real.sqrt (1+p^2) := by
  have limit := (p061_l15.dist (tendsto_const_nhds (x := stereo (equator p)))).div_const 2
  have transform (n : ℕ) :
      dist ((stereo ∘ equator ∘ countingReal) n) (stereo (equator p)) / 2 =
      realChord (countingReal n) p := by
    change chord (equator (countingReal n)) (equator p) / 2 = _
    rw [p061_l01]; ring
  have target : dist (stereo none) (stereo (equator p)) / 2 = 1 / Real.sqrt (1+p^2) := by
    rw [dist_comm]
    change chord (some (p : ℂ)) none / 2 = _
    rw [(p041_l12 (p : ℂ) 0).2, scale, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [transform, target] at limit
  exact ⟨limit, by positivity⟩
abbrev RealChordLimitToFinitePoint := p061_l67

theorem example_1_4_14_iv :
    CauchyIn realChord countingReal ∧ DivergentIn realChord countingReal ∧ ¬CompleteFor realChord := by
  have cauchy : CauchyIn realChord countingReal := by
    intro ε positive
    obtain ⟨N, tail⟩ := Metric.cauchySeq_iff.mp p061_l15.cauchySeq (2*ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have small : chord (equator (countingReal m)) (equator (countingReal n)) < 2*ε :=
      tail m hm n hn
    rw [p061_l01] at small; linarith
  have divergent : DivergentIn realChord countingReal := by
    rintro ⟨x, limit⟩
    have finite : Tendsto (stereo ∘ equator ∘ countingReal) atTop (𝓝 (stereo (equator x))) := by
      apply Metric.tendsto_atTop.mpr
      intro ε positive
      obtain ⟨N, tail⟩ := limit _ (half_pos positive)
      refine ⟨N, fun n large => ?_⟩
      change chord (equator (countingReal n)) (equator x) < ε
      rw [p061_l01]; linarith [tail n large]
    exact Option.some_ne_none (x : ℂ) (p041_l01.1.injective (tendsto_nhds_unique finite p061_l15))
  exact ⟨cauchy, divergent, fun complete => divergent (complete countingReal cauchy)⟩
abbrev IncompleteRealChord := example_1_4_14_iv

end Vasudeva.MetricSpaces.Chapter01
