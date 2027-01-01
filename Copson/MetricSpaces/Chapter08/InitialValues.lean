import Copson.MetricSpaces.Chapter08.Contractions
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Clopen

noncomputable section
open Filter Topology Function Metric Set ODE
open scoped NNReal Interval
namespace Copson.MetricSpaces.Chapter08

abbrev p126_l17 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev StateVector := p126_l17

theorem p127_l03 {n : ℕ} (x : StateVector n) : ‖x‖^2 = ∑ i, (x i)^2 := by
  simp [EuclideanSpace.norm_sq_eq]
abbrev EuclideanStateLength := @p127_l03

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {field : ℝ → E → E} {a : E} {t₀ γ δ K M : ℝ}

def window (t₀ γ : ℝ) := Icc (t₀-γ) (t₀+γ)

def p127_l08 (field : ℝ → E → E) (t₀ γ : ℝ) (a : E) (δ : ℝ) :=
  ContinuousOn (uncurry field) (window t₀ γ ×ˢ closedBall a δ)
abbrev ContinuousField := @p127_l08

-- The estimate for all pairs is weak because of Errata Copson-044.
def p127_l11 (field : ℝ → E → E) (t₀ γ : ℝ) (a : E) (δ K : ℝ) :=
  ContinuousField field t₀ γ a δ ∧ 0 < K ∧
  ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ∀ y ∈ closedBall a δ,
    x ≠ y → dist (field t x) (field t y) < K * dist x y
abbrev CylinderHypotheses := @p127_l11

lemma weakFieldBound (data : CylinderHypotheses field t₀ γ a δ K)
    (t : ℝ) (time : t ∈ window t₀ γ) : LipschitzOnWith ⟨K, data.2.1.le⟩
      (field t) (closedBall a δ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x left y right
  by_cases equal : x = y
  · simp [equal]
  · exact (data.2.2 t time x left y right equal).le

theorem p127_l20 {n : ℕ} {F : ℝ → StateVector n → StateVector n} {x : StateVector n}
    (regular : ContinuousField F t₀ γ x δ) (width : 0 < γ) (radius : 0 < δ) :
    ∃ M : ℝ, IsGreatest ((fun p => ‖uncurry F p‖) '' (window t₀ γ ×ˢ closedBall x δ)) M := by
  have compact : IsCompact (window t₀ γ ×ˢ closedBall x δ) :=
    isCompact_Icc.prod (isCompact_closedBall x δ)
  have center : t₀ ∈ window t₀ γ := ⟨by linarith, by linarith⟩
  obtain ⟨point, inside, largest⟩ := compact.exists_isMaxOn
    ⟨(t₀,x), center, mem_closedBall_self radius.le⟩ regular.norm
  exact ⟨_, ⟨point, inside, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact largest hp⟩
abbrev FieldMaximum := @p127_l20

theorem p127_l22 (width : 0 < γ) (radius : 0 < δ) (positive : 0 < K) (nonneg : 0 ≤ M) :
    ∃ h : ℝ, 0 < h ∧ h ≤ γ ∧ h*(M+K*δ) < δ := by
  have denominator : 0 < M+K*δ := by positivity
  obtain ⟨h, good, small⟩ := exists_between (show 0 < min γ (δ/(M+K*δ)) by positivity)
  exact ⟨h, good, (lt_min_iff.mp small).1.le, (lt_div_iff₀ denominator).mp (lt_min_iff.mp small).2⟩
abbrev ShrinkTimeWindow := @p127_l22

theorem p127_l24 (width : 0 < γ) (radius : 0 < δ) (positive : 0 < K) (nonneg : 0 ≤ M)
    (short : γ*(M+K*δ) < δ) : M*γ < δ*(1-K*γ) ∧ K*γ ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by linarith, by positivity, ?_⟩
  apply lt_of_mul_lt_mul_right _ radius.le
  linarith [mul_nonneg nonneg width.le]
abbrev PicardConstants := @p127_l24

theorem p127_l26 {path : ℝ → E} {times : Set ℝ}
    (solution : ∀ t ∈ times, HasDerivWithinAt path (field t (path t)) times t) :
    ContinuousOn path times := HasDerivWithinAt.continuousOn solution
abbrev SolutionContinuous := @p127_l26

theorem p127_l30 (regular : ContinuousField field t₀ γ a δ) {path : ℝ → E}
    (curve : ContinuousOn path (window t₀ γ)) (inside : MapsTo path (window t₀ γ) (closedBall a δ)) :
    ContinuousOn (fun t => field t (path t)) (window t₀ γ) :=
  ODE.continuousOn_comp regular curve inside
abbrev VelocityContinuous := @p127_l30

abbrev p128_l18 := @ODE.picard
abbrev PicardIntegral := @p128_l18

theorem p128_l02 (regular : ContinuousField field t₀ γ a δ) (center : t₀ ∈ window t₀ γ)
    {path : ℝ → E} (inside : MapsTo path (window t₀ γ) (closedBall a δ))
    (initial : path t₀ = a)
    (solution : ∀ t ∈ window t₀ γ, HasDerivWithinAt path (field t (path t)) (window t₀ γ) t) :
    EqOn (picard field t₀ a path) path (window t₀ γ) := by
  intro t time
  have sub := uIcc_subset_Icc center time
  rw [← initial]
  exact ODE.picard_eq_of_hasDerivAt (regular.mono (prod_mono_left sub))
    (fun u member => (solution u (sub member)).mono sub) (inside.mono_left sub)
abbrev DifferentialImpliesIntegral := @p128_l02

theorem p128_l05 (regular : ContinuousField field t₀ γ a δ) (center : t₀ ∈ window t₀ γ)
    {path : ℝ → E} (inside : MapsTo path (window t₀ γ) (closedBall a δ))
    (curve : ContinuousOn path (window t₀ γ))
    (fixed : EqOn (picard field t₀ a path) path (window t₀ γ)) :
    path t₀ = a ∧ ∀ t ∈ window t₀ γ,
      HasDerivWithinAt path (field t (path t)) (window t₀ γ) t := by
  refine ⟨(fixed center).symm.trans ODE.picard_apply₀, fun t time => ?_⟩
  have derivative := ODE.hasDerivWithinAt_picard_Icc center regular curve (fun _ ht => inside ht) a time
  exact derivative.congr_of_mem (fun _ member => (fixed member).symm) time
abbrev IntegralImpliesDifferential := @p128_l05

abbrev p128_l09 (n : ℕ) (γ : ℝ) := C(Icc (-γ) γ, StateVector n)
abbrev StateCurves := p128_l09

theorem p128_l11 {n : ℕ} (x y : StateCurves n γ) :
    dist x y = ⨆ t, ‖x t-y t‖ := by
  rw [ContinuousMap.dist_eq_iSup]
  simp only [dist_eq_norm]
abbrev UniformStateDistance := @p128_l11

theorem p128_l12 (n : ℕ) (γ : ℝ) : CompleteSpace (StateCurves n γ) := inferInstance
abbrev CompleteStateCurves := p128_l12

theorem p128_l14 {n : ℕ} (radius : 0 < δ) (x : StateCurves n γ) :
    x ∈ ball 0 δ ↔ ∀ t, ‖x t‖ < δ := by
  rw [mem_ball, ContinuousMap.dist_lt_iff radius]
  simp
abbrev StateCurveBall := @p128_l14

theorem p128_l20 (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ‖field t x‖ ≤ M)
    (nonneg : 0 ≤ M) (center : t₀ ∈ window t₀ γ)
    {path : ℝ → E} (inside : MapsTo path (window t₀ γ) (closedBall a δ))
    {t : ℝ} (time : t ∈ window t₀ γ) : dist (picard field t₀ a path t) a ≤ M * γ := by
  rw [picard_apply, dist_eq_norm, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [time.1], by linarith [time.2]⟩) nonneg)
  intro u member
  have hu := uIcc_subset_Icc center time (uIoc_subset_uIcc member)
  exact bound u hu _ (inside hu)
abbrev PicardDisplacement := @p128_l20

theorem p128_l26 (data : CylinderHypotheses field t₀ γ a δ K)
    (width : 0 < γ) (radius : 0 < δ) (nonneg : 0 ≤ M) (short : γ*(M+K*δ) < δ)
    (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ‖field t x‖ ≤ M)
    {path : ℝ → E} (inside : MapsTo path (window t₀ γ) (closedBall a δ)) :
    ∀ t ∈ window t₀ γ, dist (picard field t₀ a path t) a < δ*(1-K*γ) := by
  intro t time
  exact (p128_l20 bound nonneg ⟨by linarith, by linarith⟩ inside time).trans_lt
    (p127_l24 width radius data.2.1 nonneg short).1
abbrev PicardImageInsideRadius := @p128_l26

theorem p128_l27 (data : CylinderHypotheses field t₀ γ a δ K)
    (width : 0 < γ) (radius : 0 < δ) (nonneg : 0 ≤ M) (short : γ*(M+K*δ) < δ)
    (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ‖field t x‖ ≤ M) :
    (⨆ t : window t₀ γ, dist a (picard field t₀ a (fun _ => a) t)) < δ*(1-K*γ) := by
  have center : t₀ ∈ window t₀ γ := ⟨by linarith, by linarith⟩
  haveI : Nonempty (window t₀ γ) := ⟨⟨t₀, center⟩⟩
  apply lt_of_le_of_lt _ (p127_l24 width radius data.2.1 nonneg short).1
  apply ciSup_le
  intro t
  rw [dist_comm]
  exact p128_l20 bound nonneg center (fun _ _ => mem_closedBall_self radius.le) t.property
abbrev PicardCenterDisplacement := @p128_l27

theorem p129_l10 (data : CylinderHypotheses field t₀ γ a δ K)
    (center : t₀ ∈ window t₀ γ) {x y : ℝ → E} (left : ContinuousOn x (window t₀ γ))
    (right : ContinuousOn y (window t₀ γ)) (hx : MapsTo x (window t₀ γ) (closedBall a δ))
    (hy : MapsTo y (window t₀ γ) (closedBall a δ)) {D : ℝ} (nonneg : 0 ≤ D)
    (uniform : ∀ u ∈ window t₀ γ, dist (x u) (y u) ≤ D) {t} (time : t ∈ window t₀ γ) :
    dist (picard field t₀ a x t) (picard field t₀ a y t) ≤ K*γ*D := by
  have sub := uIcc_subset_Icc center time
  rw [picard_apply, picard_apply, dist_add_left, dist_eq_norm,
    ← intervalIntegral.integral_sub ((p127_l30 data.1 left hx).mono sub).intervalIntegrable
      ((p127_l30 data.1 right hy).mono sub).intervalIntegrable, mul_right_comm K]
  have positive := data.2.1
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [time.1], by linarith [time.2]⟩)
      (mul_nonneg positive.le nonneg))
  intro u member
  have hu := sub (uIoc_subset_uIcc member)
  rw [← dist_eq_norm]
  exact ((weakFieldBound data u hu).dist_le_mul _ (hx hu) _ (hy hu)).trans
    (mul_le_mul_of_nonneg_left (uniform u hu) positive.le)
abbrev PicardContractionEstimate := @p129_l10

theorem p129_l12 (data : CylinderHypotheses field t₀ γ a δ K)
    (width : 0 < γ) (radius : 0 < δ) (nonneg : 0 ≤ M) (short : γ*(M+K*δ) < δ)
    (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ‖field t x‖ ≤ M) :
    ∃ path : ℝ → E, ContinuousOn path (window t₀ γ) ∧
      MapsTo path (window t₀ γ) (ball a δ) ∧ EqOn (picard field t₀ a path) path (window t₀ γ) := by
  let time : window t₀ γ := ⟨t₀, by constructor <;> linarith⟩
  have constants := p127_l24 width radius data.2.1 nonneg short
  have fits : M*γ < δ := by nlinarith [constants.1, constants.2.1]
  have setup : IsPicardLindelof field time a ⟨δ, radius.le⟩ 0 ⟨M, nonneg⟩ ⟨K, data.2.1.le⟩ := by
    refine ⟨weakFieldBound data, fun x hx =>
      data.1.comp (continuousOn_id.prodMk (continuousOn_const (c := x))) (fun _ ht => ⟨ht, hx⟩),
      bound, ?_⟩
    change M * max (t₀+γ-t₀) (t₀-(t₀-γ)) ≤ δ - 0
    simpa [show t₀-(t₀-γ) = γ by ring] using fits.le
  obtain ⟨curve, fixed⟩ := FunSpace.exists_isFixedPt_next setup
    (show a ∈ closedBall a ((0 : ℝ≥0) : ℝ) from mem_closedBall_self le_rfl)
  have equation : EqOn (picard field t₀ a curve.compProj) curve.compProj (window t₀ γ) := by
    intro t ht
    have atTime := (FunSpace.isFixedPt_next_iff setup _).mp fixed ⟨t, ht⟩
    rw [FunSpace.compProj_of_mem ht]
    exact atTime.symm
  refine ⟨curve.compProj, curve.continuous_compProj.continuousOn, ?_, equation⟩
  intro t ht
  rw [← equation ht, mem_ball]
  exact (p128_l20 bound nonneg time.property
    (fun _ _ => curve.compProj_mem_closedBall setup.mul_max_le) ht).trans_lt fits
abbrev PicardSolutionWithinOpenBall := @p129_l12

theorem p127_l14 (data : CylinderHypotheses field t₀ γ a δ K)
    (width : 0 < γ) (radius : 0 < δ) (nonneg : 0 ≤ M) (short : γ*(M+K*δ) < δ)
    (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ‖field t x‖ ≤ M) :
    let times := Ioo (t₀-γ) (t₀+γ)
    ∃ x : ℝ → E, x t₀ = a ∧ (∀ t ∈ window t₀ γ,
      HasDerivWithinAt x (field t (x t)) (window t₀ γ) t) ∧
      (∀ t ∈ times, HasDerivAt x (field t (x t)) t) ∧
      ∀ y : ℝ → E, y t₀ = a → (∀ t ∈ times, HasDerivAt y (field t (y t)) t) → EqOn y x times := by
  intro times
  have center : t₀ ∈ times := ⟨by linarith, by linarith⟩
  obtain ⟨x, curve, inside, fixed⟩ := p129_l12 data width radius nonneg short bound
  obtain ⟨initial, closedDerivative⟩ := p128_l05 data.1 (Ioo_subset_Icc_self center)
    (inside.mono_right ball_subset_closedBall) curve fixed
  have derivative (t) (ht : t ∈ times) := (closedDerivative t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  refine ⟨x, initial, closedDerivative, derivative, ?_⟩
  intro y starts solves
  let agree := {t : times | y t = x t}
  have closed : IsClosed agree := isClosed_eq
    (continuousOn_iff_continuous_restrict.mp (HasDerivAt.continuousOn solves))
    (continuousOn_iff_continuous_restrict.mp (HasDerivAt.continuousOn derivative))
  have opened : IsOpen agree := by
    apply isOpen_iff_mem_nhds.mpr
    intro t equal
    have valid : ∀ᶠ u in 𝓝 (t : ℝ), u ∈ times := isOpen_Ioo.mem_nhds t.property
    have localY : ∀ᶠ u in 𝓝 (t : ℝ), y u ∈ ball a δ :=
      (solves _ t.property).continuousAt.eventually
        (isOpen_ball.mem_nhds (by rw [show y t = x t from equal]; exact inside (Ioo_subset_Icc_self t.property)))
    have nearby : y =ᶠ[𝓝 (t : ℝ)] x := ODE_solution_unique_of_eventually
      (s := fun _ => closedBall a δ)
      (valid.mono fun u hu => weakFieldBound data u (Ioo_subset_Icc_self hu))
      ((valid.and localY).mono fun u hu => ⟨solves u hu.1, ball_subset_closedBall hu.2⟩)
      (valid.mono fun u hu => ⟨derivative u hu, ball_subset_closedBall (inside (Ioo_subset_Icc_self hu))⟩)
      equal
    exact (continuous_subtype_val.tendsto t).eventually nearby
  haveI : PreconnectedSpace times := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all := (show IsClopen agree from ⟨closed, opened⟩).eq_univ
    ⟨⟨t₀, center⟩, starts.trans initial.symm⟩
  exact fun t ht => show (⟨t,ht⟩ : times) ∈ agree by rw [all]; trivial
abbrev LocalInitialValueTheorem := @p127_l14

theorem p127_l14_local {n : ℕ} {F : ℝ → StateVector n → StateVector n} {x₀ : StateVector n}
    (data : CylinderHypotheses F t₀ γ x₀ δ K) (width : 0 < γ) (radius : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) ε,
      let times := Ioo (t₀-h) (t₀+h)
      ∃ x : ℝ → StateVector n, x t₀ = x₀ ∧ (∀ t ∈ times, HasDerivAt x (F t (x t)) t) ∧
        ∀ y : ℝ → StateVector n, y t₀ = x₀ → (∀ t ∈ times, HasDerivAt y (F t (y t)) t) →
          EqOn y x times := by
  obtain ⟨M, ⟨p, hp, rfl⟩, bound⟩ := p127_l20 data.1 width radius
  obtain ⟨ε, positive, shorter, fits⟩ := p127_l22 width radius data.2.1 (norm_nonneg (uncurry F p))
  refine ⟨ε, positive, fun h small => ?_⟩
  have sub : window t₀ h ⊆ window t₀ γ :=
    Icc_subset_Icc (by linarith [small.2]) (by linarith [small.2])
  have restricted : CylinderHypotheses F t₀ h x₀ δ K :=
    ⟨data.1.mono (prod_mono_left sub), data.2.1, fun t ht => data.2.2 t (sub ht)⟩
  have short := (mul_le_mul_of_nonneg_right small.2.le
    (add_nonneg (norm_nonneg (uncurry F p)) (mul_nonneg data.2.1.le radius.le))).trans_lt fits
  obtain ⟨x, initial, _, derivative, unique⟩ :=
    p127_l14 restricted small.1 radius (norm_nonneg _) short
      (fun t ht z hz => bound ⟨(t,z), ⟨sub ht, hz⟩, rfl⟩)
  exact ⟨x, initial, derivative, unique⟩
abbrev AllSufficientlyShortInitialIntervals := @p127_l14_local

theorem p127_l13_counterexample (K : ℝ) (f : E → E) (x : E) :
    ¬ dist (f x) (f x) < K * dist x x := by simp
abbrev NoStrictBoundOnTheDiagonal := @p127_l13_counterexample

theorem p129_l17 {x y : ℝ → E} (width : 0 < γ) (left : ContinuousOn x (window t₀ γ))
    (right : ContinuousOn y (window t₀ γ)) (equal : EqOn x y (Ioo (t₀-γ) (t₀+γ))) :
    EqOn x y (window t₀ γ) := by
  have dense : closure (Ioo (t₀-γ) (t₀+γ)) = window t₀ γ := closure_Ioo (by linarith)
  exact equal.of_subset_closure left right Ioo_subset_Icc_self dense.ge
abbrev UniquenessIncludesEndpoints := @p129_l17

theorem p129_l12_unique (data : CylinderHypotheses field t₀ γ a δ K)
    (width : 0 < γ) (radius : 0 < δ) (nonneg : 0 ≤ M) (short : γ*(M+K*δ) < δ)
    (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall a δ, ‖field t x‖ ≤ M)
    {x y : ℝ → E} (left : ContinuousOn x (window t₀ γ)) (right : ContinuousOn y (window t₀ γ))
    (hx : MapsTo x (window t₀ γ) (closedBall a δ)) (hy : MapsTo y (window t₀ γ) (closedBall a δ))
    (fixedX : EqOn (picard field t₀ a x) x (window t₀ γ))
    (fixedY : EqOn (picard field t₀ a y) y (window t₀ γ)) : EqOn x y (window t₀ γ) := by
  have center : t₀ ∈ window t₀ γ := ⟨by linarith, by linarith⟩
  obtain ⟨z, _, _, _, unique⟩ := p127_l14 data width radius nonneg short bound
  obtain ⟨initialX, derivativeX⟩ := p128_l05 data.1 center hx left fixedX
  obtain ⟨initialY, derivativeY⟩ := p128_l05 data.1 center hy right fixedY
  have agreeX := unique x initialX fun t ht =>
    (derivativeX t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have agreeY := unique y initialY fun t ht =>
    (derivativeY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact p129_l17 width left right (agreeX.trans agreeY.symm)
abbrev PicardFixedPointUniqueOnWindow := @p129_l12_unique

variable {n : ℕ}

def p129_l21 (last : ℝ → StateVector (n+1) → ℝ) (t : ℝ)
    (x : StateVector (n+1)) : StateVector (n+1) :=
  WithLp.toLp 2 (Fin.lastCases (last t x) (fun i => x i.succ))
abbrev CompanionField := @p129_l21

theorem p129_l23 (last : ℝ → StateVector (n+1) → ℝ)
    {x : ℝ → StateVector (n+1)} {t : ℝ}
    (solution : HasDerivAt x (CompanionField last t (x t)) t) :
    (∀ i : Fin n, HasDerivAt (fun s => x s i.castSucc) (x t i.succ) t) ∧
    HasDerivAt (fun s => x s (Fin.last n)) (last t (x t)) t := by
  have coord (i : Fin (n+1)) : HasDerivAt (fun s => x s i) (CompanionField last t (x t) i) t :=
    (PiLp.proj 2 (fun _ : Fin (n+1) => ℝ) i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t solution
  constructor
  · intro i
    simpa [CompanionField, p129_l21] using coord i.castSucc
  · simpa [CompanionField, p129_l21] using coord (Fin.last n)
abbrev SuccessiveDerivativesAndLastEquation := @p129_l23

theorem p130_l02 {last : ℝ → StateVector (n+1) → ℝ} {initial : StateVector (n+1)}
    (data : CylinderHypotheses (CompanionField last) t₀ γ initial δ K)
    (width : 0 < γ) (radius : 0 < δ) (nonneg : 0 ≤ M) (short : γ*(M+K*δ) < δ)
    (bound : ∀ t ∈ window t₀ γ, ∀ x ∈ closedBall initial δ, ‖CompanionField last t x‖ ≤ M) :
    ∃ x : ℝ → StateVector (n+1), x t₀ = initial ∧ ∀ t ∈ Ioo (t₀-γ) (t₀+γ),
      (∀ i : Fin n, HasDerivAt (fun s => x s i.castSucc) (x t i.succ) t) ∧
      HasDerivAt (fun s => x s (Fin.last n)) (last t (x t)) t := by
  obtain ⟨x, starts, _, derivatives, _⟩ := p127_l14 data width radius nonneg short bound
  exact ⟨x, starts, fun t ht => p129_l23 last (derivatives t ht)⟩
abbrev ArbitraryPositiveOrderExistence := @p130_l02

theorem p130_l02_local {last : ℝ → StateVector (n+1) → ℝ} {initial : StateVector (n+1)}
    (data : CylinderHypotheses (CompanionField last) t₀ γ initial δ K)
    (width : 0 < γ) (radius : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) ε, ∃ x : ℝ → StateVector (n+1), x t₀ = initial ∧
      ∀ t ∈ Ioo (t₀-h) (t₀+h),
        (∀ i : Fin n, HasDerivAt (fun s => x s i.castSucc) (x t i.succ) t) ∧
        HasDerivAt (fun s => x s (Fin.last n)) (last t (x t)) t := by
  obtain ⟨ε, positive, solutions⟩ := p127_l14_local data width radius
  refine ⟨ε, positive, fun h small => ?_⟩
  obtain ⟨x, starts, derivatives, _⟩ := solutions h small
  exact ⟨x, starts, fun t ht => p129_l23 last (derivatives t ht)⟩
abbrev ShortWindowsForEveryOrder := @p130_l02_local

end Copson.MetricSpaces.Chapter08
