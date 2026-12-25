import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dimensions
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# An unbounded domain with a one-dimensional Bergman space

The assertion on p. 161 cites Wiegerinck without a proof. The supplied
construction uses the polydisc estimate from the proof of Lemma 5.2.1
and Schwarz's lemma on each of a countable dense family of lines.

The j-th line is the image of the first axis under a volume-preserving
shear. Give it polydiscs growing like 4^k along the line and shrinking
fast enough in a second direction to have summable volume. Yet on
every smaller axial disc the pointwise bound grows only as 2^k.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.ThinBoxes
open Chapter01 MeasureTheory Filter Set Metric Complex Function
open scoped Real Topology ENNReal
variable {n : ℕ} [NeZero n] {U : Set (Space n)}

-- Send (t, 0, …) to (t, t*y₁, …). The first coordinate stays fixed.
def shear (y : Space n) : Space n ≃L[ℂ] Space n :=
  let p : Module.Dual ℂ (Space n) := LinearMap.proj 0
  let w := update y 0 0
  have zero : p w = 0 := by simp [p, w]
  (LinearEquiv.transvection zero).toContinuousLinearEquiv

lemma shear_apply (y x : Space n) : shear y x = x + x 0 • update y 0 0 := rfl

lemma preserves (y : Space n) : MeasurePreserving (shear y) := by
  have det : LinearMap.det ((shear y).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars]
    have one : (shear y).toLinearEquiv.det = 1 := LinearEquiv.transvection.det_eq_one (by simp)
    simp [← LinearEquiv.coe_det, LinearEquiv.det_symm, one]
  refine ⟨(shear y).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shear y).continuous.measurable hs]
  change volume ((shear y).toLinearEquiv.restrictScalars ℝ ⁻¹' s) = _
  rw [Measure.addHaar_preimage_linearEquiv]
  change ENNReal.ofReal |LinearMap.det ((shear y).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ)| * _ = _
  rw [det]
  simp

-- Transfer a square-integrable representative back to the coordinate frame.
lemma pull_shear (o : IsOpen U) (F : A U) (y : Space n) :
    ∃ G : A (shear y ⁻¹' U), EqOn (rep G) (rep F ∘ shear y) (shear y ⁻¹' U) := by
  have openPre := o.preimage (shear y).continuous
  have d := (rep_diff F).comp (shear y).differentiable.differentiableOn (mapsTo_preimage _ _)
  have m : MemLp (rep F ∘ shear y) 2 (bulk (shear y ⁻¹' U)) := by
    apply (memLp_two_iff_integrable_sq_norm (d.continuousOn.aestronglyMeasurable
      openPre.measurableSet)).mpr
    exact ((preserves y).restrict_preimage o.measurableSet).integrable_comp_of_integrable
      (p160_l39 F).1
  exact ⟨embed d m, rep_embed openPre d m⟩

def weight (j k : ℕ) : ℝ := (2⁻¹:ℝ)^j * (2⁻¹:ℝ)^k

lemma weight_pos (j k : ℕ) : 0 < weight j k := by unfold weight; positivity

-- With u different from zero, the two exceptional radii before scaling
-- are 4^k and 2^(-j-k)/4^k. All remaining radii are one.
def radii (u : Fin n) (j k : ℕ) (c : ℝ) (positive : 0 < c) : Radius n :=
  ⟨fun i => c * (if i = 0 then (4 : ℝ)^k else 1) *
    (if i = u then weight j k / (4 : ℝ)^k else 1), by
      intro i
      have := weight_pos j k
      dsimp only
      split_ifs <;> positivity⟩

lemma mass (u : Fin n) (j k : ℕ) {c : ℝ} (positive : 0 < c) :
    (∏ i, ((radii u j k c positive).val i)^2 * π) = (c^2*π)^n * (weight j k)^2 := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [radii, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp
  field_simp
  ring

def box (u : Fin n) (j k : ℕ) :=
  definition_1_1_1 0 (radii u j k 2 (by norm_num))

lemma box_volume (u : Fin n) (j k : ℕ) :
    volume (box u j k) = ENNReal.ofReal ((2^2*π)^n * (weight j k)^2) := by
  let r := radii u j k 2 (by norm_num)
  have eq : box u j k = univ.pi (fun i => ball (0 : ℂ) (r.val i)) := by
    ext x
    simp [box, r, definition_1_1_1]
  have fin : volume (box u j k) ≠ ∞ := ne_of_lt
    ((measure_mono subset_closure).trans_lt (compact_box 0 r).measure_lt_top)
  conv_lhs => rw [← ENNReal.ofReal_toReal fin]
  congr 1
  rw [eq, volume_pi_pi, ENNReal.toReal_prod, ← mass u j k (c := 2) (by norm_num)]
  apply Finset.prod_congr rfl
  intro i _
  change (volume (ball (0 : ℂ) (r.val i))).toReal = (r.val i)^2 * π
  simp [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (r.property i).le,
    NNReal.coe_real_pi]

def region (u : Fin n) (d : ℕ → Space n) :=
  ⋃ j : ℕ, ⋃ k : ℕ, shear (d j) '' box u j k

lemma box_zero (u : Fin n) (j k : ℕ) : (0 : Space n) ∈ box u j k :=
  fun i => mem_ball_self ((radii u j k 2 (by norm_num)).property i)

lemma region_zero (u : Fin n) (d : ℕ → Space n) : (0 : Space n) ∈ region u d :=
  mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨0, 0, box_zero u 0 0, map_zero _⟩⟩

-- Every sheared box is connected and all of them contain the origin.
lemma domain (u : Fin n) (d : ℕ → Space n) : Chapter00.p006_l08 (region u d) := by
  have zero (j k) : (0 : Space n) ∈ shear (d j) '' box u j k := ⟨0, box_zero u j k, map_zero _⟩
  refine ⟨isOpen_iUnion fun j => isOpen_iUnion fun k =>
    (shear (d j)).isOpenMap _ (box_open _ _), ⟨0, region_zero u d⟩, ?_⟩
  apply isPreconnected_iUnion ⟨0, mem_iInter.mpr fun j => mem_iUnion.mpr ⟨0, zero j 0⟩⟩
  intro j
  apply isPreconnected_iUnion ⟨0, mem_iInter.mpr (zero j)⟩
  intro k
  have convex : Convex ℝ (box u j k) :=
    fun _ hx _ hy _ _ ha hb hab i => convex_ball _ _ (hx i) (hy i) ha hb hab
  exact convex.isPreconnected.image _ (shear (d j)).continuous.continuousOn

lemma finite_volume (u : Fin n) (d : ℕ → Space n) : volume (region u d) < ∞ := by
  let C := ENNReal.ofReal ((2^2 * π)^n)
  have bound (j k : ℕ) : volume (shear (d j) '' box u j k) ≤
      C * (2⁻¹:ℝ≥0∞)^j * (2⁻¹:ℝ≥0∞)^k := by
    have openImage := (shear (d j)).isOpenMap (box u j k) (box_open _ _)
    rw [← (preserves (d j)).measure_preimage openImage.measurableSet.nullMeasurableSet,
      (shear (d j)).injective.preimage_image, box_volume]
    have le : weight j k ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))
    rw [ENNReal.ofReal_mul (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (pow_le_of_le_one (weight_pos j k).le le (by norm_num : 2 ≠ 0))) (by positivity))
    simp [weight, C, ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, mul_assoc, ENNReal.inv_pow]
  apply lt_of_le_of_lt (measure_iUnion_le _)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j =>
    (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (bound j)))
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  unfold C
  finiteness

def axis (n : ℕ) [NeZero n] (t : ℂ) : Space n := Pi.single 0 t

-- Doubling every radius leaves room to move the center along the axis.
lemma enlarged (u : Fin n) (hu : u ≠ 0) (j k : ℕ) {t : ℂ} (small : ‖t‖ < 4^k) :
    closure (definition_1_1_1 (axis n t) (radii u j k 1 one_pos)) ⊆ box u j k := by
  rw [closed_box]
  intro x hx i
  have close := mem_closedBall.mp (hx i)
  rw [mem_ball, Pi.zero_apply, dist_zero_right]
  by_cases a : i = 0
  · subst i
    simp [radii, axis, hu.symm] at close ⊢
    linarith [norm_sub_norm_le (x 0) t, dist_eq_norm_sub (x 0) t]
  simp only [axis, Pi.single_apply, if_neg a, dist_zero_right] at close
  apply lt_of_le_of_lt close
  have positive := (radii u j k 1 one_pos).property i
  simp only [radii] at positive ⊢
  linarith

lemma in_box (u : Fin n) (hu : u ≠ 0) (j k : ℕ) {t : ℂ} (small : ‖t‖ < 4^k) :
    axis n t ∈ box u j k := by
  apply enlarged u hu j k small
  exact subset_closure (fun i => mem_ball_self ((radii u j k 1 one_pos).property i))

lemma line_in (u : Fin n) (hu : u ≠ 0) (d : ℕ → Space n) (j : ℕ) (t : ℂ) :
    shear (d j) (axis n t) ∈ region u d := by
  obtain ⟨k, small⟩ := pow_unbounded_of_one_lt ‖t‖ (by norm_num : (1 : ℝ) < 4)
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, _, in_box u hu j k small, rfl⟩⟩

lemma unbounded (u : Fin n) (hu : u ≠ 0) (d : ℕ → Space n) :
    ¬ Bornology.IsBounded (region u d) := by
  intro bounded
  obtain ⟨R, p, s⟩ := bounded.exists_pos_norm_lt
  have lt := (norm_le_pi_norm _ 0).trans_lt (s _ (line_in u hu d 0 (R:ℂ)))
  simp [shear_apply, axis, abs_of_pos p] at lt

lemma box_bound (o : IsOpen U) (F : A U) (u : Fin n) (hu : u ≠ 0) (j k : ℕ)
    (inside : box u j k ⊆ U) {t : ℂ} (small : ‖t‖ < 4^k) :
    ‖rep F (axis n t)‖ ≤ ‖F‖ / weight j k := by
  have bound := arbitrary_box_estimate o F (axis n t) (radii u j k 1 one_pos)
    ((enlarged u hu j k small).trans inside)
  have pos := weight_pos j k
  rw [mass, one_pow, one_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ π^n),
    Real.sqrt_sq pos.le] at bound
  have large : 1 ≤ √(π^n) := Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith [Real.two_le_pi]))
  rw [le_div_iff₀ pos, mul_comm]
  apply le_trans _ bound
  gcongr
  exact le_mul_of_one_le_left pos.le large

-- On the disc of radius 4^k, subtract the central value and apply
-- the rescaled Schwarz inequality. The quotient 2^k/4^k tends to zero.
lemma axis_constant (o : IsOpen U) (F : A U) (u : Fin n) (hu : u ≠ 0) (j : ℕ)
    (inside : ∀ k, box u j k ⊆ U) (t : ℂ) : rep F (axis n t) = rep F 0 := by
  let g := rep F ∘ axis n
  have smooth : Differentiable ℂ (axis n) := by
    apply differentiable_pi.mpr
    intro i
    by_cases e : i = 0
    · simp [axis, e]
    simp [axis, e]
  have estimate (k : ℕ) (small : ‖t‖ < 4^k) :
      dist (g t) (g 0) ≤ (2 * ‖F‖ / (2⁻¹:ℝ)^j * ‖t‖) / 2^k := by
    have bound (w) (hw : w ∈ ball (0 : ℂ) (4^k)) : ‖g w‖ ≤ ‖F‖ / weight j k :=
      box_bound o F u hu j k (inside k) (mem_ball_zero_iff.mp hw)
    have center := bound _ (mem_ball_self (by positivity))
    have maps : MapsTo g (ball 0 (4^k)) (closedBall (g 0) (2 * (‖F‖ / weight j k))) := by
      intro w hw
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [bound w hw])
    have dg : DifferentiableOn ℂ g (ball 0 (4^k)) :=
      (rep_diff F).comp smooth.differentiableOn
        (fun _ hw => inside k (in_box u hu j k (mem_ball_zero_iff.mp hw)))
    apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball dg maps (mem_ball_zero_iff.mpr small)).trans_eq
    rw [dist_zero_right, weight, show (4 : ℝ)^k = (2^k)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    field_simp
    rw [mul_assoc ‖F‖, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
  have lim : Tendsto (fun k : ℕ => (2 * ‖F‖ / (2⁻¹:ℝ)^j * ‖t‖) / 2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have zero := ge_of_tendsto lim ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num :
    (1 : ℝ) < 4)).eventually (eventually_gt_atTop ‖t‖) |>.mono (fun k hk => estimate k hk))
  simpa [g, axis] using dist_eq_zero.mp (le_antisymm zero dist_nonneg)

def lines (d : ℕ → Space n) := ⋃ j : ℕ, range (fun t => shear (d j) (axis n t))

-- First approximate a vector with nonzero first coordinate by
-- approximating its slopes. The remaining hyperplane follows by closure.
lemma lines_dense {d : ℕ → Space n} (dense : DenseRange d) : Dense (lines d) := by
  have included (x : Space n) (hx : x 0 ≠ 0) : x ∈ closure (lines d) := by
    let L (y : Space n) := shear y (axis n (x 0))
    have cont : Continuous L := by
      unfold L
      simp_rw [shear_apply]
      have update_cont : Continuous (fun y : Space n => update y 0 0) :=
        continuous_id.update 0 continuous_const
      exact continuous_const.add (update_cont.const_smul (axis n (x 0) 0))
    have scaled : L ((x 0)⁻¹ • x) = x := by
      ext i
      by_cases h : i = 0
      · simp [L, shear_apply, axis, h]
      simp [L, shear_apply, axis, h, update_of_ne, hx]
    have image : L '' range d ⊆ lines d := by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact mem_iUnion.mpr ⟨j, x 0, rfl⟩
    exact closure_mono image (image_closure_subset_closure_image cont
      ⟨_, dense _, scaled⟩)
  intro x
  by_cases hx : x 0 = 0
  · let F (t : ℂ) := update x 0 t
    have cont : Continuous F := continuous_const.update 0 continuous_id
    have lim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
      have e : F 0 = x := by simp [F, ← hx]
      simpa only [ContinuousWithinAt, e] using cont.continuousWithinAt (x := 0) (s := {(0 : ℂ)}ᶜ)
    apply isClosed_closure.mem_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact included _ (by simp [F, show t ≠ 0 from ht])
  exact included x hx

lemma constant (u : Fin n) (hu : u ≠ 0) {d : ℕ → Space n} (dense : DenseRange d)
    (F : A (region u d)) : EqOn (rep F) (fun _ => rep F 0) (region u d) := by
  have sub : lines d ⊆ region u d := by
    intro x hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hx
    exact line_in u hu d j t
  refine Set.EqOn.of_subset_closure ?_ (rep_diff F).continuousOn continuousOn_const sub
    (fun _ _ => lines_dense dense _)
  intro x hx
  obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨G, eq⟩ := pull_shear (domain u d).1 F (d j)
  have inside (k) : box u j k ⊆ shear (d j) ⁻¹' region u d :=
    fun _ hx => mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, _, hx, rfl⟩⟩
  have zero : (0 : Space n) ∈ shear (d j) ⁻¹' region u d := inside 0 (box_zero _ _ _)
  have line : axis n t ∈ shear (d j) ⁻¹' region u d := line_in u hu d j t
  have fixed := axis_constant ((domain u d).1.preimage (shear (d j)).continuous) G u hu j inside t
  rw [eq line, eq zero, comp_apply, comp_apply, map_zero] at fixed
  exact fixed

-- Finite volume admits every constant as an L² class. The constant
-- one generates the whole space, and evaluation at zero distinguishes
-- its scalar multiples.
omit [NeZero n] in
lemma dimension_one (o : IsOpen U) (zero : (0 : Space n) ∈ U) (fin : volume U < ∞)
    (allConstant : ∀ F : A U, EqOn (rep F) (fun _ => rep F 0) U) :
    Module.finrank ℂ (A U) = 1 := by
  haveI : IsFiniteMeasure (bulk U) := ⟨by simpa [bulk] using fin⟩
  have member : MemLp (fun _ : Space n => (1 : ℂ)) 2 (bulk U) := memLp_const _
  let unit := embed (differentiableOn_const 1) member
  let e := LinearMap.toSpanSingleton ℂ (A U) unit
  have value (c : ℂ) : EqOn (rep (e c)) (fun _ => c) U := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ o (rep_diff _).continuousOn continuousOn_const
    refine (rep_ae _).trans ?_
    change (⇑(c • unit.val)) =ᵐ[bulk U] _
    filter_upwards [Lp.coeFn_smul c unit.val, member.coeFn_toLp] with x hx hx'
    rw [hx]
    change c • (member.toLp _) x = _
    rw [hx', smul_eq_mul, mul_one]
  have inj : Injective e := by
    intro c d h
    have first := value c zero
    rw [h] at first
    exact first.symm.trans (value d zero)
  have surj : Surjective e := by
    intro F
    refine ⟨rep F 0, Subtype.ext (Lp.ext ?_)⟩
    refine (rep_ae _).symm.trans (EventuallyEq.trans ?_ (rep_ae F))
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    exact (value _ hx).trans (allConstant F hx).symm
  exact (LinearEquiv.ofBijective e ⟨inj, surj⟩).finrank_eq.symm.trans (Module.finrank_self ℂ)

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.ThinBoxes

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory ThinBoxes

/-- Lebl, p. 161, lines 60–61 and footnote. In every higher dimension
there is an unbounded domain whose Bergman space consists precisely
of constants and has dimension one. -/
theorem p161_l60 {n : ℕ} (dimension : 2 ≤ n) :
    ∃ U : Set (Space n), Chapter00.p006_l08 U ∧ ¬ Bornology.IsBounded U ∧
      Module.Finite ℂ (A U) ∧ Module.finrank ℂ (A U) = 1 := by
  letI : NeZero n := ⟨by omega⟩
  let u : Fin n := ⟨1, by omega⟩
  have distinct : u ≠ 0 := fun e => by
    have impossible : 1 = (0 : ℕ) := congrArg Fin.val e
    omega
  obtain ⟨d, dense⟩ := TopologicalSpace.exists_dense_seq (Space n)
  have one := dimension_one (domain u d).1 (region_zero u d) (finite_volume u d)
    (constant u distinct dense)
  exact ⟨region u d, domain u d, unbounded u distinct d, Module.finite_of_finrank_eq_succ one, one⟩

abbrev OneDimensionalBergmanSpace := @p161_l60

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
