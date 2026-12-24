import Zorich.MathematicalAnalysis1.Chapter05.Extrema
import Zorich.MathematicalAnalysis1.Chapter03.Growth
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.Curry

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Real Filter Topology
variable {f : ℝ → ℝ} {a b x p : ℝ}

-- 262:13-19 definition ConvexDown | (5.92) Chord test on the open domain.
abbrev definition_5_4_1 (a b : ℝ) (f : ℝ → ℝ) := ConvexOn ℝ (Ioo a b) f

-- 262:17-19 definition StrictlyConvexDown | Exclude equal abscissae and zero weights.
abbrev definition_5_4_1_strict (a b : ℝ) (f : ℝ → ℝ) := StrictConvexOn ℝ (Ioo a b) f

-- 262:20-29 figure ChordHeight | Fig. 5.11: strict epigraph is closed under convex combinations.
theorem figure_5_11 (k : ConvexOn ℝ (Ioo a b) f) :
    Convex ℝ {z : ℝ × ℝ | z.1 ∈ Ioo a b ∧ f z.1 < z.2} := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨u,v⟩ ⟨hu,hv⟩ r s hr hs e
  refine ⟨k.1 hx hu hr hs e,lt_of_le_of_lt (k.2 hx hu hr hs e) ?_⟩
  change r*f x+s*f u < r*y+s*v
  change f x < y at hy
  change f u < v at hv
  rcases hr.eq_or_lt with rfl|l
  · nlinarith
  nlinarith [mul_pos l (sub_pos.mpr hy), mul_nonneg hs (sub_nonneg.mpr hv.le)]

-- 262:30-33 definition ConvexUp | Reverse the chord comparison.
abbrev definition_5_4_2 (a b : ℝ) (f : ℝ → ℝ) := ConcaveOn ℝ (Ioo a b) f

-- 263:7-37 claim AdjacentChords | (5.93) Equivalent secant form.
abbrev p263_l07 := @convexOn_iff_slope_mono_adjacent

-- 263:30-37 claim StrictAdjacentChords | Strict adjacent secant form.
abbrev p263_l30 := @strictConvexOn_iff_slope_strict_mono_adjacent

-- 263:38-264:19 proposition ConvexDerivativeTest | Increasing slopes and strict increase characterize both notions of convexity.
theorem proposition_5_4_5 (h : DifferentiableOn ℝ f (Ioo a b)) :
    (ConvexOn ℝ (Ioo a b) f ↔ MonotoneOn (deriv f) (Ioo a b)) ∧
    (StrictConvexOn ℝ (Ioo a b) f ↔ StrictMonoOn (deriv f) (Ioo a b)) := by
  have d (x) (hx : x ∈ Ioo a b) := h.differentiableAt (isOpen_Ioo.mem_nhds hx)
  exact ⟨⟨fun k => k.monotoneOn_deriv d,fun m =>
    MonotoneOn.convexOn_of_deriv (convex_Ioo a b) h.continuousOn (by simpa using h) (by simpa using m)⟩,
    ⟨fun k => k.strictMonoOn_deriv d,fun m =>
    StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo a b) h.continuousOn (by simpa using m)⟩⟩

-- 264:21-24 corollary SecondConvexTest | Nonnegative second derivative is equivalent to convexity; positivity suffices for strictness.
theorem corollary_5_4_1 (h : DifferentiableOn ℝ f (Ioo a b))
    (k : DifferentiableOn ℝ (deriv f) (Ioo a b)) :
    (ConvexOn ℝ (Ioo a b) f ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x) ∧
    ((∀ x ∈ Ioo a b, 0 < deriv (deriv f) x) → StrictConvexOn ℝ (Ioo a b) f) :=
  ⟨(proposition_5_4_5 h).1.trans (proposition_5_4_1 k).2.2.1,
   fun u => (proposition_5_4_5 h).2.mpr ((proposition_5_4_1 k).1 u)⟩

-- 264:27-33 example PowerCurvature | Strict curvature in the two positive exponent ranges; endpoints give rays.
theorem example_5_4_9 (p : ℝ) :
    (1 < p → StrictConvexOn ℝ (Ici 0) (fun x : ℝ => x^p)) ∧
    (0 < p → p < 1 → StrictConcaveOn ℝ (Ici 0) (fun x : ℝ => x^p)) ∧
    (∀ t : ℝ, t^(0:ℝ) = 1 ∧ t^(1:ℝ) = t) :=
  ⟨fun hp => strictConvexOn_rpow hp,fun l r => Real.strictConcaveOn_rpow l r,by simp⟩

-- 264:27-33 claim NegativePowerCurvature | Strict convexity for negative exponent by strict increase of the derivative.
theorem p264_l28 (hp : p < 0) : StrictConvexOn ℝ (Ioi 0) (fun x : ℝ => x^p) := by
  have d (x : ℝ) (hx : 0 < x) := (hasDerivAt_rpow_const (Or.inl hx.ne' : x ≠ 0 ∨ 1 ≤ p))
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy h
  rw [(d x hx).deriv,(d y hy).deriv]
  exact mul_lt_mul_of_neg_left (rpow_lt_rpow_of_neg hx h (by linarith)) hp

-- 264:34-265:4 example ExponentialCurvature | Fig. 5.12: nontrivial positive bases give a strict chord inequality.
theorem example_5_4_10 (ha : 0 < a) (ne : a ≠ 1) :
    StrictConvexOn ℝ univ (fun t : ℝ => a^t) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ h r s hr hs e
  have v : log a*x ≠ log a*y := mul_right_injective₀ (log_ne_zero_of_pos_of_ne_one ha ne) |>.ne h
  simpa only [rpow_def_of_pos ha, smul_eq_mul,mul_add,mul_left_comm (log a)] using
    strictConvexOn_exp.2 (mem_univ _) (mem_univ _) v hr hs e

-- 264:37-265:5 example LogarithmicCurvature | Fig. 5.13: sign of the logarithmic scale determines the direction.
theorem example_5_4_11 (ha : 0 < a) :
    (a < 1 → StrictConvexOn ℝ (Ioi 0) (logb a)) ∧
    (1 < a → StrictConcaveOn ℝ (Ioi 0) (logb a)) := by
  constructor <;> intro h <;> refine ⟨convex_Ioi _,?_⟩ <;>
    intro x hx y hy ne r s hr hs e <;>
    have u := strictConcaveOn_log_Ioi.2 hx hy ne hr hs e <;>
    simp only [logb, smul_eq_mul, ← mul_div_assoc, ← add_div] at *
  · exact div_lt_div_of_neg_of_lt (log_neg ha h) u
  exact div_lt_div_of_pos_right u (log_pos h)

-- 265:5-5 open figure figure_5_13 | The increasing branch needs a>1; the label a>0 includes decreasing bases.
-- 265:5-5 counterexample ReversedLogarithm | A positive base of one half reverses the order of 1 and 2.
theorem figure_5_13_obstruction :
    0 < (1:ℝ)/2 ∧ (1:ℝ)/2 ≠ 1 ∧ logb (1/2) 2 < logb (1/2) 1 :=
  ⟨by norm_num,by norm_num,strictAntiOn_logb_of_base_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)⟩

-- 265:5-5 correction LogarithmBranches | Increasing for bases above one, decreasing for positive bases below one.
theorem figure_5_13_corrected (ha : 0 < a) :
    (1 < a → StrictMonoOn (logb a) (Ioi 0)) ∧ (a < 1 → StrictAntiOn (logb a) (Ioi 0)) :=
  ⟨fun h => strictMonoOn_logb h,fun h => strictAntiOn_logb_of_base_lt_one ha h⟩

-- 264:42-265:11 example SineCurvature | Fig. 5.14: the second derivative has sign opposite sine; strict first-quadrant chord.
theorem example_5_4_12 :
    deriv (deriv sin) = fun x => -sin x := by ext; simp

-- 265:7-12 claim JordanStrict | Strict comparison with the chord between zero and π/2.
abbrev p265_l07 := @Real.mul_lt_sin

-- 265:16-266:29 proposition SupportingTangents | Weak and strict supporting tangent characterizations.
theorem proposition_5_4_6 (h : DifferentiableOn ℝ f (Ioo a b)) :
    (ConvexOn ℝ (Ioo a b) f ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x+deriv f x*(y-x) ≤ f y) ∧
    (StrictConvexOn ℝ (Ioo a b) f ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≠ y → f x+deriv f x*(y-x) < f y) := by
  have d (x) (hx : x ∈ Ioo a b) := h.differentiableAt (isOpen_Ioo.mem_nhds hx)
  constructor <;> constructor
  · intro k x hx y hy
    rcases lt_trichotomy x y with l|rfl|l
    · have u := k.deriv_le_slope hx hy l (d x hx)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr l)] at u; linarith
    · simp
    have u := k.slope_le_deriv hy hx l (d x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr l)] at u; linarith
  · intro k; apply (proposition_5_4_5 h).1.mpr
    intro x hx y hy l
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    exact le_of_mul_le_mul_right (by linarith [k x hx y hy,k y hy x hx]) (sub_pos.mpr l)
  · intro k x hx y hy ne
    rcases ne.lt_or_gt with l|l
    · have u := k.deriv_lt_slope hx hy l (d x hx)
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr l)] at u; linarith
    have u := k.slope_lt_deriv hy hx l (d x hx)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr l)] at u; linarith
  intro k; apply (proposition_5_4_5 h).2.mpr
  intro x hx y hy l
  exact lt_of_mul_lt_mul_right (by linarith [k x hx y hy l.ne,k y hy x hx l.ne']) (sub_pos.mpr l).le

-- 266:31-35 example StrictExpSupport | Tangent at zero.
abbrev example_5_4_13 := @Real.add_one_lt_exp

-- 266:36-39 example StrictLogSupport | Tangent at one, positive domain.
abbrev example_5_4_14 := @Real.log_lt_sub_one_of_pos

-- 266:42-46 definition InflectionAt | Differentiable on a neighborhood with opposite weak convexities.
def definition_5_4_3 (f : ℝ → ℝ) (x : ℝ) :=
  ∃ a b, x ∈ Ioo a b ∧ DifferentiableOn ℝ f (Ioo a b) ∧
    ((ConvexOn ℝ (Ioo a x) f ∧ ConcaveOn ℝ (Ioo x b) f) ∨
     (ConcaveOn ℝ (Ioo a x) f ∧ ConvexOn ℝ (Ioo x b) f))

-- 267:4-6 open claim p267_l04 | Definition 3 includes lines, which stay on their own tangents.
-- 267:4-6 counterexample LinearInflection | Every constant function satisfies the weak test but stays on its tangent.
theorem p267_l04_obstruction : definition_5_4_3 (fun _ => 0) 0 ∧
    ∀ x : ℝ, (0:ℝ) = 0 + deriv (fun _ : ℝ => (0:ℝ)) 0 * (x-0) :=
  ⟨⟨-1,1,by norm_num,by fun_prop,.inl ⟨convexOn_const _ (convex_Ioo _ _),
    concaveOn_const _ (convex_Ioo _ _)⟩⟩,by simp⟩

-- The tangent comparison of Proposition 6 is needed at an endpoint.
-- Put that point back in the interval. Continuity there suffices since
-- the derivative test for convexity only uses the interior.
private lemma endpointSupport {S : Set ℝ} (interval : Convex ℝ S)
    (smooth : ∀ t ∈ S, DifferentiableAt ℝ f t) (atEnd : x ∈ S) :
    (ConvexOn ℝ (interior S) f →
      ∀ t ∈ S, x ≠ t → f x + deriv f x * (t-x) ≤ f t) ∧
    (StrictConvexOn ℝ (interior S) f →
      ∀ t ∈ S, x ≠ t → f x + deriv f x * (t-x) < f t) := by
  have continuous : ContinuousOn f S :=
    fun t ht => (smooth t ht).continuousAt.continuousWithinAt
  have inside (t) (ht : t ∈ interior S) := smooth t (interior_subset ht)
  constructor
  · intro curvature t ht different
    have support := MonotoneOn.convexOn_of_deriv interval continuous
      (fun y hy => (inside y hy).differentiableWithinAt) (curvature.monotoneOn_deriv inside)
    rcases different.lt_or_gt with before | after
    · have slopeBound := support.deriv_le_slope atEnd ht before (smooth x atEnd)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr before)] at slopeBound
      linarith
    have slopeBound := support.slope_le_deriv ht atEnd after (smooth x atEnd)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr after)] at slopeBound
    linarith
  intro curvature t ht different
  have support := StrictMonoOn.strictConvexOn_of_deriv interval continuous
    (curvature.strictMonoOn_deriv inside)
  rcases different.lt_or_gt with before | after
  · have slopeBound := support.deriv_lt_slope atEnd ht before (smooth x atEnd)
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr before)] at slopeBound
    linarith
  have slopeBound := support.slope_lt_deriv ht atEnd after (smooth x atEnd)
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr after)] at slopeBound
  linarith

-- 267:4-6 correction InflectionTangentSides | Weak convexity puts
-- the two branches in opposite closed half-planes. Strict convexity
-- and strict concavity place them in opposite open half-planes.
theorem p267_l04_corrected (center : x ∈ Ioo a b)
    (smooth : DifferentiableOn ℝ f (Ioo a b)) :
    let tangent := fun t => f x + deriv f x * (t-x)
    (ConvexOn ℝ (Ioo a x) f → ConcaveOn ℝ (Ioo x b) f →
      (∀ t ∈ Ioo a x, tangent t ≤ f t) ∧ (∀ t ∈ Ioo x b, f t ≤ tangent t)) ∧
    (ConcaveOn ℝ (Ioo a x) f → ConvexOn ℝ (Ioo x b) f →
      (∀ t ∈ Ioo a x, f t ≤ tangent t) ∧ (∀ t ∈ Ioo x b, tangent t ≤ f t)) ∧
    (StrictConvexOn ℝ (Ioo a x) f → StrictConcaveOn ℝ (Ioo x b) f →
      (∀ t ∈ Ioo a x, tangent t < f t) ∧ (∀ t ∈ Ioo x b, f t < tangent t)) ∧
    (StrictConcaveOn ℝ (Ioo a x) f → StrictConvexOn ℝ (Ioo x b) f →
      (∀ t ∈ Ioo a x, f t < tangent t) ∧ (∀ t ∈ Ioo x b, tangent t < f t)) := by
  have left (t) (ht : t ∈ Ioc a x) := smooth.differentiableAt
    (isOpen_Ioo.mem_nhds ⟨ht.1,ht.2.trans_lt center.2⟩)
  have right (t) (ht : t ∈ Ico x b) := smooth.differentiableAt
    (isOpen_Ioo.mem_nhds ⟨center.1.trans_le ht.1,ht.2⟩)
  have lowerLeft := endpointSupport (convex_Ioc a x) left (right_mem_Ioc.mpr center.1)
  have lowerRight := endpointSupport (convex_Ico x b) right (left_mem_Ico.mpr center.2)
  have upperLeft := endpointSupport (convex_Ioc a x) (fun t ht => (left t ht).neg)
    (right_mem_Ioc.mpr center.1)
  have upperRight := endpointSupport (convex_Ico x b) (fun t ht => (right t ht).neg)
    (left_mem_Ico.mpr center.2)
  rw [interior_Ioc] at lowerLeft upperLeft
  rw [interior_Ico] at lowerRight upperRight
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro up down
    refine ⟨fun t ht => lowerLeft.1 up t (Ioo_subset_Ioc_self ht) ht.2.ne',?_⟩
    intro t ht
    have bound := upperRight.1 down.neg t (Ioo_subset_Ico_self ht) ht.1.ne
    simp only [Pi.neg_apply,deriv.neg] at bound
    linarith
  · intro down up
    refine ⟨?_,fun t ht => lowerRight.1 up t (Ioo_subset_Ico_self ht) ht.1.ne⟩
    intro t ht
    have bound := upperLeft.1 down.neg t (Ioo_subset_Ioc_self ht) ht.2.ne'
    simp only [Pi.neg_apply,deriv.neg] at bound
    linarith
  · intro up down
    refine ⟨fun t ht => lowerLeft.2 up t (Ioo_subset_Ioc_self ht) ht.2.ne',?_⟩
    intro t ht
    have bound := upperRight.2 down.neg t (Ioo_subset_Ico_self ht) ht.1.ne
    simp only [Pi.neg_apply,deriv.neg] at bound
    linarith
  intro down up
  refine ⟨?_,fun t ht => lowerRight.2 up t (Ioo_subset_Ico_self ht) ht.1.ne⟩
  intro t ht
  have bound := upperLeft.2 down.neg t (Ioo_subset_Ioc_self ht) ht.2.ne'
  simp only [Pi.neg_apply,deriv.neg] at bound
  linarith

-- 267:7-15 claim InflectionDerivativeTests | Necessary and sufficient tests, not a biconditional.
theorem p267_l07 (f : ℝ → ℝ) (c : ℝ) :
    (definition_5_4_3 f c → DifferentiableAt ℝ (deriv f) c →
      IsLocalExtr (deriv f) c ∧ deriv (deriv f) c = 0) ∧
    (∀ a b : ℝ, c ∈ Ioo a b → DifferentiableOn ℝ f (Ioo a b) →
      DifferentiableOn ℝ (deriv f) (Ioo a b) →
      (((∀ x ∈ Ioo a c, 0 ≤ deriv (deriv f) x) ∧ (∀ x ∈ Ioo c b, deriv (deriv f) x ≤ 0)) ∨
       ((∀ x ∈ Ioo a c, deriv (deriv f) x ≤ 0) ∧ (∀ x ∈ Ioo c b, 0 ≤ deriv (deriv f) x))) →
      definition_5_4_3 f c) := by
  constructor
  · rintro ⟨a, b, center, differentiable, curvature⟩ twiceAtCenter
    -- Monotonicity is known only on the punctured sides. Pass to the join by continuity.
    have peak {g : ℝ → ℝ} (continuous : ContinuousAt g c)
        (rising : MonotoneOn g (Ioo a c)) (falling : AntitoneOn g (Ioo c b)) :
        IsLocalMax g c := by
      filter_upwards [Ioo_mem_nhds center.1 center.2] with x inside
      rcases lt_trichotomy x c with left | rfl | right
      · apply ge_of_tendsto (continuous.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c)))
        filter_upwards [Ioo_mem_nhdsLT left] with y between
        exact rising ⟨inside.1, left⟩ ⟨inside.1.trans between.1, between.2⟩ between.1.le
      · exact le_rfl
      · apply ge_of_tendsto (continuous.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi c)))
        filter_upwards [Ioo_mem_nhdsGT right] with y between
        exact falling ⟨between.1, between.2.trans inside.2⟩ ⟨right, inside.2⟩ between.2.le
    have leftDiff (x) (inside : x ∈ Ioo a c) : DifferentiableAt ℝ f x :=
      differentiable.differentiableAt (Ioo_mem_nhds inside.1 (inside.2.trans center.2))
    have rightDiff (x) (inside : x ∈ Ioo c b) : DifferentiableAt ℝ f x :=
      differentiable.differentiableAt (Ioo_mem_nhds (center.1.trans inside.1) inside.2)
    have extremum : IsLocalExtr (deriv f) c := by
      rcases curvature with ⟨convexLeft, concaveRight⟩ | ⟨concaveLeft, convexRight⟩
      · exact .inr (peak twiceAtCenter.continuousAt
          (convexLeft.monotoneOn_deriv leftDiff) (concaveRight.antitoneOn_deriv rightDiff))
      · have negativePeak := peak twiceAtCenter.continuousAt.neg
          (concaveLeft.antitoneOn_deriv leftDiff).neg (convexRight.monotoneOn_deriv rightDiff).neg
        have localMinimum : IsLocalMin (deriv f) c := by
          simpa only [Pi.neg_apply, neg_neg] using negativePeak.neg
        exact .inl localMinimum
    exact ⟨extremum, extremum.deriv_eq_zero⟩
  · intro a b center differentiable twiceDifferentiable signs
    have leftSubset : Ioo a c ⊆ Ioo a b := Ioo_subset_Ioo le_rfl center.2.le
    have rightSubset : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo center.1.le le_rfl
    have concaveSide {u v : ℝ} (side : Ioo u v ⊆ Ioo a b)
        (nonpositive : ∀ x ∈ Ioo u v, deriv (deriv f) x ≤ 0) : ConcaveOn ℝ (Ioo u v) f := by
      have falling := (proposition_5_4_1 (twiceDifferentiable.mono side)).2.2.2.1.mpr nonpositive
      have sideDiff := differentiable.mono side
      exact AntitoneOn.concaveOn_of_deriv (convex_Ioo u v) sideDiff.continuousOn
        (by simpa using sideDiff) (by simpa using falling)
    have convexSide {u v : ℝ} (side : Ioo u v ⊆ Ioo a b) :=
      (corollary_5_4_1 (differentiable.mono side) (twiceDifferentiable.mono side)).1.mpr
    refine ⟨a, b, center, differentiable, ?_⟩
    rcases signs with ⟨left, right⟩ | ⟨left, right⟩
    · exact .inl ⟨convexSide leftSubset left, concaveSide rightSubset right⟩
    · exact .inr ⟨concaveSide leftSubset left, convexSide rightSubset right⟩

-- 267:16-21 example SineInflectionJets | The second derivative vanishes at all integral multiples of π.
theorem example_5_4_15 (k : ℤ) : deriv (deriv sin) (k*π) = 0 := by
  rw [example_5_4_12]; simp

-- 267:16-21 claim SineInflections | The two adjacent half-periods have opposite strict curvatures.
theorem p267_l18 (k : ℤ) :
    let c := (k : ℝ) * π
    definition_5_4_3 sin c ∧
      ((StrictConvexOn ℝ (Ioo (c-π) c) sin ∧ StrictConcaveOn ℝ (Ioo c (c+π)) sin) ∨
       (StrictConcaveOn ℝ (Ioo (c-π) c) sin ∧ StrictConvexOn ℝ (Ioo c (c+π)) sin)) := by
  intro c
  have curvature (x : ℝ) : deriv (deriv sin) x = -((-1 : ℝ)^k * sin (x-c)) := by
    have shifted : sin (x-c+c) = (-1 : ℝ)^k * sin (x-c) := sin_add_int_mul_pi (x-c) k
    rw [sub_add_cancel] at shifted
    rw [example_5_4_12]
    exact congrArg Neg.neg shifted
  have leftSign (x : ℝ) (inside : x ∈ Ioo (c-π) c) : sin (x-c) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr inside.2) (by linarith only [inside.1])
  have rightSign (x : ℝ) (inside : x ∈ Ioo c (c+π)) : 0 < sin (x-c) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr inside.1) (by linarith only [inside.2])
  have center : c ∈ Ioo (c-π) (c+π) := ⟨sub_lt_self _ pi_pos, lt_add_of_pos_right _ pi_pos⟩
  have firstDiff : DifferentiableOn ℝ sin (Ioo (c-π) (c+π)) := by fun_prop
  have secondDiff : DifferentiableOn ℝ (deriv sin) (Ioo (c-π) (c+π)) := by
    rw [Real.deriv_sin]
    fun_prop
  have test := (p267_l07 sin c).2 (c-π) (c+π) center firstDiff secondDiff
  rcases lt_or_gt_of_ne (show (-1 : ℝ)^k ≠ 0 from zpow_ne_zero _ (by norm_num)) with
    negative | positive
  · have left (x) (inside : x ∈ Ioo (c-π) c) : deriv (deriv sin) x < 0 := by
      rw [curvature]
      exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg negative (leftSign x inside))
    have right (x) (inside : x ∈ Ioo c (c+π)) : 0 < deriv (deriv sin) x := by
      rw [curvature]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos negative (rightSign x inside))
    exact ⟨test (.inr ⟨fun x hx => (left x hx).le, fun x hx => (right x hx).le⟩),
      .inr ⟨strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) continuous_sin.continuousOn left,
        strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) continuous_sin.continuousOn right⟩⟩
  · have left (x) (inside : x ∈ Ioo (c-π) c) : 0 < deriv (deriv sin) x := by
      rw [curvature]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg positive (leftSign x inside))
    have right (x) (inside : x ∈ Ioo c (c+π)) : deriv (deriv sin) x < 0 := by
      rw [curvature]
      exact neg_lt_zero.mpr (mul_pos positive (rightSign x inside))
    exact ⟨test (.inl ⟨fun x hx => (left x hx).le, fun x hx => (right x hx).le⟩),
      .inl ⟨strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) continuous_sin.continuousOn left,
        strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) continuous_sin.continuousOn right⟩⟩

-- 267:22-46 example CrossingEnvelope | A cubic ripple crosses zero and has the stated two-sided cubic bound.
theorem example_5_4_16 (x : ℝ) :
    |(2*x^3+x^3*sin (1/x^2))-2*x^3| ≤ |x^3| := by
  rw [add_sub_cancel_left,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

def cubicRipple (x : ℝ) := 2*x^3 + x^3*sin (x^2)⁻¹

private lemma cubicRippleDerivative (x : ℝ) (nonzero : x ≠ 0) :
    HasDerivAt cubicRipple (6*x^2 + 3*x^2*sin (x^2)⁻¹ - 2*cos (x^2)⁻¹) x := by
  have phaseDerivative := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 nonzero)
  convert! ((hasDerivAt_pow 3 x).const_mul 2).add
    ((hasDerivAt_pow 3 x).mul phaseDerivative.sin) using 1
  norm_num [Pi.inv_apply]
  field_simp
  ring

-- Square roots turn the reciprocal phases of Example 5 into inverse-square phases.
private lemma cubicRipplePhase (θ : ℝ) {ε : ℝ} (radiusPositive : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, x^2 < 1/3 ∧
      deriv cubicRipple x = 6*x^2 + 3*x^2*sin θ - 2*cos θ := by
  obtain ⟨u, bounds, sine, cosine⟩ :=
    smallReciprocalPhase θ (show 0 < min (ε^2) (1/3) by positivity)
  have rootPositive := Real.sqrt_pos.mpr bounds.1
  obtain ⟨belowRadius, small⟩ := lt_min_iff.mp bounds.2
  refine ⟨√u, ⟨rootPositive, (Real.sqrt_lt' radiusPositive).mpr belowRadius⟩,
    by rwa [Real.sq_sqrt bounds.1.le], ?_⟩
  rw [(cubicRippleDerivative _ rootPositive.ne').deriv, Real.sq_sqrt bounds.1.le, sine, cosine]

private lemma cubicRippleOscillation (ε : ℝ) (radiusPositive : 0 < ε) :
    (¬ MonotoneOn (deriv cubicRipple) (Ioo 0 ε)) ∧
    (¬ AntitoneOn (deriv cubicRipple) (Ioo 0 ε)) ∧
    (¬ MonotoneOn (deriv cubicRipple) (Ioo (-ε) 0)) ∧
    (¬ AntitoneOn (deriv cubicRipple) (Ioo (-ε) 0)) := by
  obtain ⟨outer, outerBounds, outerSmall, outerValue⟩ := cubicRipplePhase 0 radiusPositive
  obtain ⟨middle, middleBounds, _, middleValue⟩ := cubicRipplePhase π outerBounds.1
  obtain ⟨inner, innerBounds, innerSmall, innerValue⟩ := cubicRipplePhase 0 middleBounds.1
  rw [sin_zero, cos_zero] at innerValue outerValue
  rw [sin_pi, cos_pi] at middleValue
  have rise : deriv cubicRipple inner < deriv cubicRipple middle := by
    nlinarith only [innerValue, innerSmall, middleValue, sq_nonneg middle]
  have fall : deriv cubicRipple outer < deriv cubicRipple middle := by
    nlinarith only [outerValue, outerSmall, middleValue, sq_nonneg middle]
  have middleInside : middle ∈ Ioo 0 ε := ⟨middleBounds.1, middleBounds.2.trans outerBounds.2⟩
  have innerInside : inner ∈ Ioo 0 ε := ⟨innerBounds.1, innerBounds.2.trans middleInside.2⟩
  have mirror {x : ℝ} (inside : x ∈ Ioo 0 ε) : -x ∈ Ioo (-ε) 0 :=
    ⟨neg_lt_neg inside.2, neg_neg_of_pos inside.1⟩
  have reflected (x : ℝ) (positive : 0 < x) : deriv cubicRipple (-x) = deriv cubicRipple x := by
    rw [(cubicRippleDerivative _ (neg_ne_zero.mpr positive.ne')).deriv,
      (cubicRippleDerivative _ positive.ne').deriv, neg_sq]
  refine ⟨fun rising => fall.not_ge (rising middleInside outerBounds middleBounds.2.le),
    fun falling => rise.not_ge (falling innerInside middleInside innerBounds.2.le), ?_, ?_⟩
  · intro rising
    have comparison := rising (mirror middleInside) (mirror innerInside) (neg_le_neg innerBounds.2.le)
    rw [reflected _ middleBounds.1, reflected _ innerBounds.1] at comparison
    exact rise.not_ge comparison
  · intro falling
    have comparison := falling (mirror outerBounds) (mirror middleInside) (neg_le_neg middleBounds.2.le)
    rw [reflected _ middleBounds.1, reflected _ outerBounds.1] at comparison
    exact fall.not_ge comparison

-- 267:22-46 claim CrossingWithoutInflection | The tangent is crossed but neither side has constant convexity.
theorem p267_l30 :
    cubicRipple 0 = 0 ∧ HasDerivAt cubicRipple 0 0 ∧
    (∀ x : ℝ, x < 0 → cubicRipple x < 0) ∧ (∀ x : ℝ, 0 < x → 0 < cubicRipple x) ∧
    (∀ ε : ℝ, 0 < ε →
      (¬ MonotoneOn (deriv cubicRipple) (Ioo 0 ε)) ∧
      (¬ AntitoneOn (deriv cubicRipple) (Ioo 0 ε)) ∧
      (¬ MonotoneOn (deriv cubicRipple) (Ioo (-ε) 0)) ∧
      (¬ AntitoneOn (deriv cubicRipple) (Ioo (-ε) 0))) ∧
    ¬ definition_5_4_3 cubicRipple 0 := by
  have atOrigin : cubicRipple 0 = 0 := by simp [cubicRipple]
  have factor (x : ℝ) : cubicRipple x = x^3 * (2 + sin (x^2)⁻¹) := by
    unfold cubicRipple
    ring
  have positiveFactor (x : ℝ) : 0 < 2 + sin (x^2)⁻¹ := by
    linarith only [(abs_le.mp (abs_sin_le_one (x^2)⁻¹)).1]
  refine ⟨atOrigin, ?_, ?_, ?_, cubicRippleOscillation, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have boundLimit : Tendsto (fun x : ℝ => x^2 * 3) (𝓝[≠] 0) (𝓝 0) := by
      have continuous : Continuous (fun x : ℝ => x^2 * 3) := by fun_prop
      simpa using (continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ boundLimit
    filter_upwards [self_mem_nhdsWithin] with x (nonzero : x ≠ 0)
    have slopeFormula : x⁻¹ * (x^3 * (2 + sin (x^2)⁻¹)) = x^2 * (2 + sin (x^2)⁻¹) := by
      field_simp
    rw [zero_add, atOrigin, sub_zero, smul_eq_mul, factor, slopeFormula, Real.norm_eq_abs,
      abs_of_pos (mul_pos (sq_pos_of_ne_zero nonzero) (positiveFactor x))]
    have upperBound : 2 + sin (x^2)⁻¹ ≤ 3 := by
      linarith only [(abs_le.mp (abs_sin_le_one (x^2)⁻¹)).2]
    exact mul_le_mul_of_nonneg_left upperBound (sq_nonneg x)
  · intro x negative
    rw [factor, pow_succ]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero negative.ne) negative)
      (positiveFactor x)
  · intro x positive
    rw [factor]
    exact mul_pos (pow_pos positive _) (positiveFactor x)
  · rintro ⟨a, b, center, differentiable, sides⟩
    have rightDiff (x) (inside : x ∈ Ioo 0 b) : DifferentiableAt ℝ cubicRipple x :=
      differentiable.differentiableAt (Ioo_mem_nhds (center.1.trans inside.1) inside.2)
    obtain ⟨notRising, notFalling, _⟩ := cubicRippleOscillation b center.2
    rcases sides with ⟨_, concaveRight⟩ | ⟨_, convexRight⟩
    · exact notFalling (concaveRight.antitoneOn_deriv rightDiff)
    · exact notRising (convexRight.monotoneOn_deriv rightDiff)

-- 267:49-268:59 proposition FiniteJensen | (5.95) Nonnegative normalized weights on any finite index set.
abbrev proposition_5_4_7 := @ConvexOn.map_sum_le

-- 268:60-62 claim JensenEquality | Equality iff all positively weighted abscissae coincide, for strictly convex f.
abbrev p268_l60 := @StrictConvexOn.map_sum_eq_iff_of_pos

-- 268:63-67 claim ReverseJensen | (5.96) Concave Jensen.
abbrev p268_l63 := @ConcaveOn.le_map_sum

-- 268:68-269:21 example WeightedAMGM | (5.97) Weighted AM–GM including zero entries; equal weights specialize to (5.98).
abbrev example_5_4_17 := @Real.geom_mean_le_arith_mean_weighted

-- 269:16-20 claim AMGMEquality | Strictly positive weights force all inputs equal.
abbrev p269_l16 := @Real.geom_mean_eq_arith_mean_weighted_iff_of_pos

-- 269:22-70 example PowerJensen | Jensen applied to power functions before the Hölder substitution.
theorem example_5_4_18 {n : ℕ} {w X : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ X i) (hp : 1 < p) :
    (∑ i, w i*X i)^p ≤ ∑ i, w i*(X i)^p := by
  simpa [smul_eq_mul] using (convexOn_rpow hp.le).map_sum_le (fun i _ => hw i) h (p := X)
    (fun i _ => hx i)

-- 269:40-70 open claim p269_l40 | Normalize by positive b powers, remove zero coordinates for forward Hölder and restrict reverse concavity to 0<p<1; negative powers are convex.
-- 269:68-70 counterexample ReciprocalNotConcave | At exponent −1 the midpoint of 1 and 3 violates concavity.
theorem p269_l40_obstruction :
    (-1:ℝ) < 1 ∧ ((1+3:ℝ)/2)^(-1:ℝ) < ((1:ℝ)^(-1:ℝ)+(3:ℝ)^(-1:ℝ))/2 := by
  norm_num [rpow_neg_one]

-- 269:74-270:10 proposition RightZeroHopital | Zero over zero, finite left endpoint, right-hand approach.
abbrev proposition_5_4_8 := @deriv.lhopital_zero_nhdsGT

-- 269:74-270:14 claim LeftZeroHopital | Zero over zero from the left.
abbrev p270_l04 := @deriv.lhopital_zero_nhdsLT

-- 269:74-270:14 claim TopZeroHopital | Zero over zero at positive infinity.
abbrev p270_l05 := @deriv.lhopital_zero_atTop

-- 269:74-270:14 claim BottomZeroHopital | Zero over zero at negative infinity.
abbrev p270_l06 := @deriv.lhopital_zero_atBot

private lemma endpointInterval {side : Filter ℝ}
    (endpoint : side = atTop ∨ side = atBot ∨ (∃ a, side = 𝓝[>] a) ∨ (∃ b, side = 𝓝[<] b))
    {s : Set ℝ} (nearby : s ∈ side) :
    ∃ interval ∈ side, OrdConnected interval ∧ interval ⊆ s := by
  rcases endpoint with rfl | rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨a, tail⟩ := eventually_atTop.mp (show ∀ᶠ x in atTop, x ∈ s from nearby)
    exact ⟨Ici a, eventually_ge_atTop a, inferInstance, fun x hx => tail x hx⟩
  · obtain ⟨b, tail⟩ := eventually_atBot.mp (show ∀ᶠ x in atBot, x ∈ s from nearby)
    exact ⟨Iic b, eventually_le_atBot b, inferInstance, fun x hx => tail x hx⟩
  · obtain ⟨b, order, subset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp nearby
    exact ⟨Ioo a b, Ioo_mem_nhdsGT order, inferInstance, subset⟩
  obtain ⟨a, order, subset⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp nearby
  exact ⟨Ioo a b, Ioo_mem_nhdsLT order, inferInstance, subset⟩

private lemma secantInTarget {g : ℝ → ℝ} {interval target : Set ℝ}
    (connected : OrdConnected interval)
    (regular : ∀ z ∈ interval, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z ∧
      deriv g z ≠ 0 ∧ deriv f z / deriv g z ∈ target)
    {x y : ℝ} (left : x ∈ interval) (right : y ∈ interval) (order : x < y) :
    (f y - f x) / (g y - g x) ∈ target := by
  have between := connected.out left right
  have numerator : DifferentiableOn ℝ f (Icc x y) :=
    fun z hz => (regular z (between hz)).1.differentiableWithinAt
  have denominator : DifferentiableOn ℝ g (Icc x y) :=
    fun z hz => (regular z (between hz)).2.1.differentiableWithinAt
  obtain ⟨z, interiorPoint, _, quotient⟩ := proposition_5_3_2 order
    denominator.continuousOn (denominator.mono Ioo_subset_Icc_self)
    numerator.continuousOn (numerator.mono Ioo_subset_Icc_self)
  have nonzero (u : ℝ) (hu : u ∈ Ioo x y) :=
    (regular u (between (Ioo_subset_Icc_self hu))).2.2.1
  rw [(quotient nonzero).2]
  exact (regular z (between (Ioo_subset_Icc_self interiorPoint))).2.2.2

-- 270:10-44 claim DivergentDenominator | Cauchy's increment formula transfers finite and signed infinite limits when the denominator diverges in magnitude.
theorem p270_l10 {g : ℝ → ℝ} {side target : Filter ℝ}
    (endpoint : side = atTop ∨ side = atBot ∨ (∃ a, side = 𝓝[>] a) ∨ (∃ b, side = 𝓝[<] b))
    (limitType : (∃ A, target = 𝓝 A) ∨ target = atTop ∨ target = atBot)
    (numerator : ∀ᶠ x in side, DifferentiableAt ℝ f x)
    (denominator : ∀ᶠ x in side, DifferentiableAt ℝ g x)
    (nonzero : ∀ᶠ x in side, deriv g x ≠ 0)
    (diverges : Tendsto (fun x => |g x|) side atTop)
    (ratio : Tendsto (fun x => deriv f x / deriv g x) side target) :
    Tendsto (fun x => f x / g x) side target := by
  haveI : NeBot side := by
    rcases endpoint with rfl | rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> infer_instance
  -- First choose y near the endpoint, then take x sufficiently far along the
  -- same approach for both fixed numerators f(y) and g(y) to be negligible.
  let pairs := side.curry side
  have small (h : ℝ → ℝ) : Tendsto (fun p : ℝ × ℝ => h p.1 / g p.2) pairs (𝓝 0) := by
    intro s neighborhood
    apply mem_curry_iff.mpr
    refine Eventually.of_forall fun y => ?_
    have fixed : Tendsto (fun x => h y / g x) side (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs, abs_div] using diverges.const_div_atTop |h y|
    exact fixed.eventually neighborhood
  have distinct : ∀ᶠ p in pairs, g p.2 ≠ 0 ∧ g p.2 ≠ g p.1 := by
    apply eventually_curry_iff.mpr
    refine Eventually.of_forall fun y => ?_
    filter_upwards [diverges.eventually (eventually_gt_atTop |g y|)] with x larger
    exact ⟨abs_pos.mp ((abs_nonneg _).trans_lt larger), fun same => larger.ne (congrArg abs same.symm)⟩
  let secant := fun p : ℝ × ℝ => (f p.2 - f p.1) / (g p.2 - g p.1)
  have secantLimit : Tendsto secant pairs target := by
    intro s neighborhood
    have regular := numerator.and (denominator.and (nonzero.and (ratio.eventually neighborhood)))
    obtain ⟨interval, near, connected, subset⟩ := endpointInterval endpoint regular
    have onInterval (z : ℝ) (hz : z ∈ interval) : DifferentiableAt ℝ f z ∧
        DifferentiableAt ℝ g z ∧ deriv g z ≠ 0 ∧ deriv f z / deriv g z ∈ s := subset hz
    change ∀ᶠ p in pairs, secant p ∈ s
    filter_upwards [prod_mem_curry near near, distinct] with p inInterval separated
    have different : p.1 ≠ p.2 := fun same => separated.2 (congrArg g same.symm)
    unfold secant
    rcases different.lt_or_gt with forward | backward
    · exact secantInTarget connected onInterval inInterval.1 inInterval.2 forward
    rw [← neg_sub (f p.1) (f p.2), ← neg_sub (g p.1) (g p.2), neg_div_neg_eq]
    exact secantInTarget connected onInterval inInterval.2 inInterval.1 backward
  have factor : Tendsto (fun p : ℝ × ℝ => 1 - g p.1 / g p.2) pairs (𝓝 1) := by
    simpa using (small g).const_sub 1
  have reconstructed : Tendsto (fun p : ℝ × ℝ =>
      secant p * (1 - g p.1 / g p.2) + f p.1 / g p.2) pairs target := by
    rcases limitType with ⟨A, rfl⟩ | rfl | rfl
    · simpa using (secantLimit.mul factor).add (small f)
    · exact (secantLimit.atTop_mul_pos zero_lt_one factor).atTop_add (small f)
    exact (secantLimit.atBot_mul_pos zero_lt_one factor).atBot_add (small f)
  have original : Tendsto (fun p : ℝ × ℝ => f p.2 / g p.2) pairs target := by
    apply reconstructed.congr'
    filter_upwards [distinct] with p separated
    have current := separated.1
    have increment := sub_ne_zero.mpr separated.2
    unfold secant
    field_simp
    ring
  intro s neighborhood
  obtain ⟨y, tail⟩ := (mem_curry_iff.mp (original neighborhood)).exists
  exact tail

-- 270:45-58 example SineRatioRevisited | Recompute the punctured ratio from the derivative, not as an independent basis for the sine derivative.
theorem example_5_4_19 : Tendsto (fun x : ℝ => sin x/x) (𝓝[≠] 0) (𝓝 1) := by
  rw [show (fun x : ℝ => sin x/x) = slope sin 0 by ext x; simp [slope_def_field]]
  simpa using (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin 0))

-- 271:4-7 counterexample CotangentRatio | Derivative quotient tends to zero while the original tends to positive infinity on the right.
theorem example_5_4_20 :
    Tendsto (fun x => deriv cos x/deriv sin x) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => cos x/sin x) (𝓝[>] 0) atTop := by
  have h : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_cos.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have k : Tendsto sin (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuous_sin.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)] with x l r
    exact sin_pos_of_pos_of_lt_pi l r
  exact ⟨by simpa [Pi.div_def] using (k.mono_right nhdsWithin_le_nhds).neg.div h one_ne_zero,
    by simpa only [div_eq_mul_inv,Function.comp_def] using
      h.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp k)⟩

-- 271:8-22 example LogOverPower | Positive powers dominate the logarithm.
theorem example_5_4_21 (hp : 0 < p) : Tendsto (fun x : ℝ => log x/x^p) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero

-- 271:23-41 example PowerOverExponential | Any real power against an exponential with base above one.
theorem example_5_4_22 (ha : 1 < a) (p : ℝ) :
    Tendsto (fun x : ℝ => x^p/a^x) atTop (𝓝 0) := (Chapter03.example_3_2_29 ha p).2

abbrev ConvexDown := @definition_5_4_1
abbrev StrictlyConvexDown := @definition_5_4_1_strict
abbrev ChordHeight := @figure_5_11
abbrev ConvexUp := @definition_5_4_2
abbrev AdjacentChords := @p263_l07
abbrev StrictAdjacentChords := @p263_l30
abbrev ConvexDerivativeTest := @proposition_5_4_5
abbrev SecondConvexTest := @corollary_5_4_1
abbrev PowerCurvature := @example_5_4_9
abbrev NegativePowerCurvature := @p264_l28
abbrev ExponentialCurvature := @example_5_4_10
abbrev LogarithmicCurvature := @example_5_4_11
abbrev ReversedLogarithm := @figure_5_13_obstruction
abbrev LogarithmBranches := @figure_5_13_corrected
abbrev ReciprocalNotConcave := @p269_l40_obstruction
abbrev SineCurvature := @example_5_4_12
abbrev JordanStrict := @p265_l07
abbrev SupportingTangents := @proposition_5_4_6
abbrev StrictExpSupport := @example_5_4_13
abbrev StrictLogSupport := @example_5_4_14
abbrev InflectionAt := @definition_5_4_3
abbrev LinearInflection := @p267_l04_obstruction
abbrev InflectionTangentSides := @p267_l04_corrected
abbrev InflectionDerivativeTests := @p267_l07
abbrev SineInflectionJets := @example_5_4_15
abbrev SineInflections := @p267_l18
abbrev CrossingEnvelope := @example_5_4_16
abbrev CrossingWithoutInflection := @p267_l30
abbrev FiniteJensen := @proposition_5_4_7
abbrev JensenEquality := @p268_l60
abbrev ReverseJensen := @p268_l63
abbrev WeightedAMGM := @example_5_4_17
abbrev AMGMEquality := @p269_l16
abbrev PowerJensen := @example_5_4_18
abbrev RightZeroHopital := @proposition_5_4_8
abbrev LeftZeroHopital := @p270_l04
abbrev TopZeroHopital := @p270_l05
abbrev BottomZeroHopital := @p270_l06
abbrev DivergentDenominator := @p270_l10
abbrev SineRatioRevisited := @example_5_4_19
abbrev CotangentRatio := @example_5_4_20
abbrev LogOverPower := @example_5_4_21
abbrev PowerOverExponential := @example_5_4_22

end
end Zorich.MathematicalAnalysis1.Chapter05
