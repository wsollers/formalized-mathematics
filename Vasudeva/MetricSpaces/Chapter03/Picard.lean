import Vasudeva.MetricSpaces.Chapter03.InitialValue
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Function Filter Topology MeasureTheory Chapter01
variable {a b x₀ y₀ M : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ}

def traceCurve (start : x₀ ∈ Icc a b) (u : curveSet a b J) :=
  extension (start.1.trans start.2) u.val

lemma traceAt (start : x₀ ∈ Icc a b) (u : curveSet a b J) {x : ℝ} (member : x ∈ Icc a b) :
    traceCurve start u x = u.val ⟨x,member⟩ := by simp [traceCurve, extension, projIcc_of_mem _ member]

lemma traceContinuous (start : x₀ ∈ Icc a b) (u : curveSet a b J) :
    Continuous (traceCurve start u) := u.val.continuous.comp continuous_projIcc

lemma finiteAlong (start : x₀ ∈ Icc a b) (regular : ContinuousOn (uncurry f) (Icc a b ×ˢ J))
    (u : curveSet a b J) {x : ℝ} (member : x ∈ Icc a b) :
    IntervalIntegrable (fun t => f t (traceCurve start u t)) volume x₀ x :=
  (regular.comp (continuousOn_id.prodMk (traceContinuous start u).continuousOn)
    (fun t inside => ⟨uIcc_subset_Icc start member inside, u.property _⟩)).intervalIntegrable

def preservesBand (start : x₀ ∈ Icc a b) (J : Set ℝ) (f : ℝ → ℝ → ℝ) (y₀ : ℝ) :=
  ∀ u : curveSet a b J, MapsTo (ODE.picard f x₀ y₀ (traceCurve start u)) (Icc a b) J

def picardStep (start : x₀ ∈ Icc a b) (regular : ContinuousOn (uncurry f) (Icc a b ×ˢ J))
    (stable : preservesBand start J f y₀) (u : curveSet a b J) : curveSet a b J :=
  ⟨⟨fun t => ODE.picard f x₀ y₀ (traceCurve start u) t,
    continuousOn_iff_continuous_restrict.mp (HasDerivWithinAt.continuousOn
      (fun _ member => ODE.hasDerivWithinAt_picard_Icc start regular
        (traceContinuous start u).continuousOn (fun _ _ => u.property _) y₀ member))⟩,
    fun t => stable u t.property⟩

def verticalBound (I J : Set ℝ) (f : ℝ → ℝ → ℝ) (M : ℝ) :=
  ∀ t ∈ I, ∀ y ∈ J, ∀ z ∈ J, dist (f t y) (f t z) ≤ M * dist y z

-- 147:10-55 Factorial control of all Picard iterates, on either side of the starting time.
theorem p147_l10 (start : x₀ ∈ Icc a b) (regular : ContinuousOn (uncurry f) (Icc a b ×ˢ J))
    (stable : preservesBand start J f y₀) (nonnegative : 0 ≤ M) (bound : verticalBound (Icc a b) J f M)
    (u v : curveSet a b J) (n : ℕ) (x : Icc a b) :
    let T := picardStep start regular stable
    dist (T^[n] u |>.val x) (T^[n] v |>.val x) ≤
      (M * |x.val - x₀|)^n / n.factorial * dist u v := by
  intro T
  induction n generalizing x with
  | zero =>
    simpa [Subtype.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := u.val) (g := v.val) x)
  | succ n previous =>
    let first := T^[n] u
    let second := T^[n] v
    rw [iterate_succ_apply', iterate_succ_apply']
    change dist (ODE.picard f x₀ y₀ (traceCurve start first) x.val)
      (ODE.picard f x₀ y₀ (traceCurve start second) x.val) ≤ _
    rw [dist_eq_norm, ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (finiteAlong start regular first x.property)
        (finiteAlong start regular second x.property), intervalIntegral.norm_intervalIntegral_eq]
    let factor := M^(n+1) / n.factorial * dist u v
    refine le_trans (b := ∫ t in uIoc x₀ x.val, factor*|t-x₀|^n) ?_ ?_
    · apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t inside => ?_
      have member := uIcc_subset_Icc start x.property (uIoc_subset_uIcc inside)
      rw [← dist_eq_norm, traceAt _ _ member, traceAt _ _ member]
      refine (bound t member _ (first.property _) _ (second.property _)).trans ?_
      refine (mul_le_mul_of_nonneg_left (previous ⟨t, member⟩) nonnegative).trans_eq ?_
      dsimp [factor]; rw [mul_pow, pow_succ]; ring
    · rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, Nat.factorial_succ]
      unfold factor
      push_cast
      rw [mul_pow]
      exact le_of_eq (by field_simp)
abbrev PicardFactorialControl := @p147_l10

def picardConclusion (start : x₀ ∈ Icc a b) (regular : ContinuousOn (uncurry f) (Icc a b ×ˢ J))
    (stable : preservesBand start J f y₀) :=
  ∃ u : curveSet a b J,
    InitialValueSolution (Icc a b) J f x₀ y₀ (traceCurve start u) ∧
    (∀ v : curveSet a b J, InitialValueSolution (Icc a b) J f x₀ y₀ (traceCurve start v) → v = u) ∧
    ∀ v : curveSet a b J, Tendsto (fun n => (picardStep start regular stable)^[n] v) atTop (𝓝 u)

lemma solvePicard (start : x₀ ∈ Icc a b) (initial : y₀ ∈ J) (closed : IsClosed J)
    (regular : ContinuousOn (uncurry f) (Icc a b ×ˢ J))
    (stable : preservesBand start J f y₀) (positive : 0 < M) (bound : verticalBound (Icc a b) J f M) :
    picardConclusion start regular stable := by
  let T := picardStep start regular stable
  letI : Nonempty (curveSet a b J) := ⟨⟨ContinuousMap.const _ y₀, fun _ => initial⟩⟩
  letI : CompleteSpace (curveSet a b J) := (closedCurves a b closed).completeSpace_coe
  have tends : Tendsto (fun n : ℕ => (M*(b-a))^n / n.factorial) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp (M*(b-a))).summable.tendsto_atTop_zero
  obtain ⟨k, small, late⟩ := ((tends.eventually (gt_mem_nhds one_pos)).and
    (eventually_gt_atTop 0)).exists
  have shrinks : Contraction (T^[k]) := by
    apply contractionOfBound small
    intro u v
    have nonneg := sub_nonneg.mpr (start.1.trans start.2)
    rw [Subtype.dist_eq]
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    refine (p147_l10 start regular stable positive.le bound u v k x).trans ?_
    have width : |x.val-x₀| ≤ b-a := abs_le.mpr (by
      constructor <;> linarith [x.property.1, x.property.2, start.1, start.2])
    gcongr
  obtain ⟨u, fixed, unique, convergence⟩ := corollary_3_7_7 late shrinks
  have criterion (v : curveSet a b J) :
      InitialValueSolution (Icc a b) J f x₀ y₀ (traceCurve start v) ↔ T v = v := by
    rw [proposition_3_7_10 (interval := ordConnected_Icc) start regular]
    constructor
    · intro solution
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      exact (solution.2 x.val x.property).2.symm.trans (traceAt start v x.property)
    intro same
    refine ⟨fun _ _ => v.property _, fun t member => ⟨finiteAlong start regular v member, ?_⟩⟩
    exact (traceAt start v member).trans (DFunLike.congr_fun
      (congrArg Subtype.val same.symm) ⟨t,member⟩)
  exact ⟨u, (criterion u).mpr fixed, fun v solution => unique v ((criterion v).mp solution),
    convergence⟩

def picardRadius (a b K : ℝ) := if K = 0 then a else min a (b/K)

-- 146:11-15 The absolute field has an attained bound on the closed rectangle.
theorem p146_l14 (width : 0 < a) (height : 0 < b)
    (regular : ContinuousOn (uncurry f) (Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b))) :
    let values := (fun p => |uncurry f p|) '' (Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b))
    IsGreatest values (sSup values) := by
  intro values
  have compact : IsCompact values :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn regular.abs
  exact compact.isGreatest_sSup ⟨_, (x₀,y₀),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
abbrev RectangularFieldMaximum := @p146_l14

-- 146:11-19 A zero field permits K = 0, for which the unmodified quotient gives no positive radius.
theorem p146_l19_counterexample :
    let I := Icc (-1:ℝ) 1
    let field := fun (_ _ : ℝ) => (0:ℝ)
    ContinuousOn (uncurry field) (I ×ˢ I) ∧ verticalBound I I field 1 ∧
      IsLUB ((fun p => |uncurry field p|) '' (I ×ˢ I)) 0 ∧
      ¬0 < min (1:ℝ) (1/0) := by
  intro I field
  refine ⟨continuousOn_const, fun _ _ _ _ _ _ => by simp [field], ⟨?_, ?_⟩, by norm_num⟩
  · rintro _ ⟨p, _, rfl⟩; simp [field, Function.uncurry]
  · intro bound upper
    exact upper ⟨(0,0), by norm_num [I], by simp [field]⟩
abbrev ZeroFieldRadiusException := p146_l19_counterexample

-- 146:11-147:9 The chosen radius keeps the integral step in the vertical band.
-- `picardRadius` is `a` when `K = 0`, because of Errata Vasudeva-030.
theorem p146_l11 {K : ℝ} (width : 0 < a) (height : 0 < b)
    (supremum : IsLUB ((fun p => |uncurry f p|) ''
      (Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b))) K) :
    let δ := picardRadius a b K
    0 < δ ∧ δ ≤ a ∧ ∃ start : x₀ ∈ Icc (x₀-δ) (x₀+δ),
      preservesBand start (Icc (y₀-b) (y₀+b)) f y₀ := by
  intro δ
  have nonnegative : 0 ≤ K := (abs_nonneg _).trans (supremum.1 (mem_image_of_mem _
    (show (x₀,y₀) ∈ Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b) from
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)))
  have sizes : 0 < δ ∧ δ ≤ a ∧ K*δ ≤ b := by
    by_cases zero : K = 0
    · simp [δ, picardRadius, zero, width, height.le]
    have pos := nonnegative.lt_of_ne (Ne.symm zero)
    simp only [δ, picardRadius, if_neg zero]
    exact ⟨lt_min width (by positivity), min_le_left _ _,
      (le_div_iff₀' pos).mp (min_le_right _ _)⟩
  have start : x₀ ∈ Icc (x₀-δ) (x₀+δ) := ⟨by linarith [sizes.1], by linarith [sizes.1]⟩
  refine ⟨sizes.1, sizes.2.1, start, ?_⟩
  intro u t member
  have bound : ∀ s ∈ uIoc x₀ t, ‖f s (traceCurve start u s)‖ ≤ K := by
    intro s inside
    have time := uIcc_subset_Icc start member (uIoc_subset_uIcc inside)
    rw [Real.norm_eq_abs]
    exact supremum.1 (mem_image_of_mem _ (show (s,traceCurve start u s) ∈
      Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b) from
      ⟨⟨by linarith [time.1,sizes.2.1], by linarith [time.2,sizes.2.1]⟩, u.property _⟩))
  have radius : |t-x₀| ≤ δ := abs_le.mpr (by constructor <;> linarith [member.1,member.2])
  have estimate := (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans
    ((mul_le_mul_of_nonneg_left radius nonnegative).trans sizes.2.2)
  rw [Real.norm_eq_abs, abs_le] at estimate
  rw [ODE.picard_apply]
  exact ⟨by linarith [estimate.1], by linarith [estimate.2]⟩
abbrev PicardInvariantRectangle := @p146_l11

-- 146:11-147:63 The rectangular initial-value problem and uniform convergence from every seed.
theorem theorem_3_7_12 (width : 0 < a) (height : 0 < b) (positive : 0 < M)
    (regular : ContinuousOn (uncurry f) (Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b)))
    (bound : verticalBound (Icc (x₀-a) (x₀+a)) (Icc (y₀-b) (y₀+b)) f M) :
    let K := sSup ((fun p => |uncurry f p|) '' (Icc (x₀-a) (x₀+a) ×ˢ Icc (y₀-b) (y₀+b)))
    let δ := picardRadius a b K
    let I := Icc (x₀-δ) (x₀+δ)
    let J := Icc (y₀-b) (y₀+b)
    0 < δ ∧ ∃ (start : x₀ ∈ I) (continuous : ContinuousOn (uncurry f) (I ×ˢ J))
      (stable : preservesBand start J f y₀), picardConclusion start continuous stable := by
  intro K δ I J
  obtain ⟨pos, smaller, start, stable⟩ :=
    p146_l11 width height (p146_l14 width height regular).isLUB
  have subset : I ⊆ Icc (x₀-a) (x₀+a) := Icc_subset_Icc (by linarith) (by linarith)
  have continuous := regular.mono (prod_mono subset (Subset.refl J))
  have initial : y₀ ∈ J := ⟨by linarith, by linarith⟩
  exact ⟨pos, start, continuous, stable, solvePicard start initial
    isClosed_Icc continuous stable positive (fun t inside => bound t (subset inside))⟩
abbrev RectangularPicard := @theorem_3_7_12

-- 148:3-34 On a closed bounded time interval a global vertical bound permits arbitrary seeds.
theorem theorem_3_7_13 (start : x₀ ∈ Icc a b) (y₀ : ℝ) (positive : 0 < M)
    (regular : ContinuousOn (uncurry f) (Icc a b ×ˢ univ))
    (bound : verticalBound (Icc a b) univ f M) :
    ∃ stable : preservesBand start univ f y₀, picardConclusion start regular stable :=
  ⟨fun _ _ _ => mem_univ _, solvePicard start (mem_univ y₀) isClosed_univ regular
    (fun _ _ _ => mem_univ _) positive bound⟩
abbrev VerticalStripPicard := @theorem_3_7_13

end Vasudeva.MetricSpaces.Chapter03
