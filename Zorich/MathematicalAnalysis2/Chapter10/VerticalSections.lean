import Zorich.MathematicalAnalysis2.Chapter10.ZeroDerivativeConnected
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

def independentOfSecondVariable (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, (x, y) ∈ U → (x, z) ∈ U → f (x, y) = f (x, z)

def vanishingVerticalPartial (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ U → HasDerivAt (fun t => f (x, t)) 0 y

variable {n : ℕ∞ω}

-- A domain has the property asked for in Problem 4(c) when
-- every smooth mapping with this vanishing partial is independent of y.
def verticalIndependenceProperty (U : Set (ℝ × ℝ)) (n : ℕ∞ω) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ n f U → vanishingVerticalPartial U f →
    independentOfSecondVariable U f

-- On each vertical line use the one-variable partial mapping of
-- (10.44). Its ordinary zero derivative gives zero linear part in (10.31).
private theorem zeroOnVerticalSection (domain : IsOpen U)
    (zero : vanishingVerticalPartial U f) (x : ℝ) :
    ∀ y ∈ {t | (x,t) ∈ U}, definition_10_3_2 {t | (x,t) ∈ U} (fun t => f (x,t)) y
      (0 : continuousLinearSubspace ℝ ℝ ℝ) := by
  intro y member
  have opened : IsOpen {t | (x,t) ∈ U} := domain.preimage (continuous_const.prodMk continuous_id)
  refine ⟨mem_interior_iff_mem_nhds.mpr (opened.mem_nhds member),
    fun h => f (x, y+h) - f (x,y), ?_, ?_⟩
  · intro h _
    change _ = (0 : ℝ) + _
    rw [zero_add]
  have small := hasDerivAt_iff_isLittleO_nhds_zero.mp (zero x y member)
  simp only [smul_zero, sub_zero] at small
  exact small.mono nhdsWithin_le_nhds

-- PDF 96:48–50. A useful geometric condition is connectedness
-- of every vertical section. Apply part (b) separately on each line.
theorem independenceOnConnectedSections (domain : IsOpen U)
    (sections : ∀ x : ℝ, IsPreconnected {t | (x,t) ∈ U}) :
    verticalIndependenceProperty U n := by
  intro f _ zero x y z first second
  have opened : IsOpen {t | (x,t) ∈ U} := domain.preimage (continuous_const.prodMk continuous_id)
  exact exercise_10_4_4_b opened (sections x) (zeroOnVerticalSection domain zero x) y first z second

-- More generally the values must agree whenever the vertical segment
-- joining the points stays in U.
theorem equalOnVerticalInterval (domain : IsOpen U) (zero : vanishingVerticalPartial U f)
    (x y z : ℝ) (segment : ∀ t ∈ uIcc y z, (x,t) ∈ U) : f (x,y) = f (x,z) := by
  have opened : IsOpen {t | (x,t) ∈ U} := domain.preimage (continuous_const.prodMk continuous_id)
  apply equalOnSegmentOfZeroDifferential opened (zeroOnVerticalSection domain zero x)
    (x := y) (y := z)
  intro t parameter
  apply segment
  simp only [segmentPoint, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
  rcases le_total y z with le | ge
  · rw [uIcc_of_le le]
    constructor <;> nlinarith [parameter.1, parameter.2]
  rw [uIcc_of_ge ge]
  constructor <;> nlinarith [parameter.1, parameter.2]

-- Exact test using smooth functions of one variable on horizontal
-- sections. The input condition relates their values only across
-- vertical segments in U. The output tests agreement even across gaps.
def horizontalSectionTest (U : Set (ℝ × ℝ)) (n : ℕ∞ω) : Prop :=
  ∀ u : ℝ → ℝ → ℝ,
    (∀ x y, (x,y) ∈ U → ContDiffAt ℝ n (u y) x) →
    (∀ x y z, (∀ t ∈ uIcc y z, (x,t) ∈ U) → u y x = u z x) →
    ∀ x y z, (x,y) ∈ U → (x,z) ∈ U → u y x = u z x

-- Around each point choose a box in U. Inside that box a compatible
-- family is represented by the single horizontal function at its center.
private theorem nearbyVerticalIntervals (domain : IsOpen U) {x y : ℝ} (point : (x,y) ∈ U) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,y), ∀ t ∈ uIcc p.2 y, (p.1,t) ∈ U := by
  obtain ⟨r, positive, subset⟩ := Metric.isOpen_iff.mp domain _ point
  filter_upwards [Metric.ball_mem_nhds (x,y) positive] with p near
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at near
  intro t member
  apply subset
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨near.1, ?_⟩
  have small := abs_lt.mp near.2
  rcases le_total p.2 y with le | ge
  · rw [uIcc_of_le le] at member
    exact abs_lt.mpr ⟨by linarith [member.1], by linarith [member.2]⟩
  rw [uIcc_of_ge ge] at member
  exact abs_lt.mpr ⟨by linarith [member.1], by linarith [member.2]⟩

theorem verticalIndependenceIffSectionTest (domain : IsOpen U) :
    verticalIndependenceProperty U n ↔ horizontalSectionTest U n := by
  constructor
  · intro property u smooth agrees
    let F := fun p : ℝ × ℝ => u p.2 p.1
    have localForm (x y : ℝ) (point : (x,y) ∈ U) : F =ᶠ[𝓝 (x,y)] (u y ∘ Prod.fst) := by
      filter_upwards [nearbyVerticalIntervals domain point] with p inside
      exact agrees p.1 p.2 y inside
    have regular : ContDiffOn ℝ n F U := by
      rintro ⟨x,y⟩ point
      have horizontal := (smooth x y point).comp (x,y) contDiffAt_fst
      exact (horizontal.congr_of_eventuallyEq (localForm x y point)).contDiffWithinAt
    have zero : vanishingVerticalPartial U F := by
      intro x y point
      have line : Tendsto (fun t => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact (hasDerivAt_const y (u y x)).congr_of_eventuallyEq
        (line.eventually (localForm x y point))
    exact property F regular zero
  intro test f smooth zero
  apply test (fun y x => f (x,y))
  · intro x y point
    exact (smooth.contDiffAt (domain.mem_nhds point)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  exact equalOnVerticalInterval domain zero

-- Connected sections even suffice on a dense set of abscissas:
-- equality at nearby abscissas passes to the limit by continuity.
theorem independenceOnDenseConnectedSections (domain : IsOpen U)
    (sections : Dense {x : ℝ | IsPreconnected {t | (x,t) ∈ U}}) :
    verticalIndependenceProperty U n := by
  intro f regular zero x y z first second
  have line (c : ℝ) : Tendsto (fun s => (s,c)) (𝓝 x) (𝓝 (x,c)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have near := ((line y).eventually (domain.mem_nhds first)).and
    ((line z).eventually (domain.mem_nhds second))
  have agreement : ∃ᶠ s in 𝓝 x, f (s,y) = f (s,z) := by
    apply ((mem_closure_iff_frequently.mp (sections x)).and_eventually near).mono
    rintro s ⟨connected, lower, upper⟩
    have opened : IsOpen {t | (s,t) ∈ U} := domain.preimage (continuous_const.prodMk continuous_id)
    exact exercise_10_4_4_b opened connected (zeroOnVerticalSection domain zero s) y lower z upper
  exact tendsto_nhds_unique_of_frequently_eq
    ((regular.continuousOn.continuousAt (domain.mem_nhds first)).tendsto.comp (line y))
    ((regular.continuousOn.continuousAt (domain.mem_nhds second)).tendsto.comp (line z))
    agreement

-- PDF 96:50. The test characterizes all open domains. The geometric
-- hypotheses give convenient ways to verify the conclusion directly.
theorem exercise_10_4_4_c_domains (domain : IsOpen U) (n : ℕ∞ω) :
    (verticalIndependenceProperty U n ↔ horizontalSectionTest U n) ∧
    ((∀ x : ℝ, IsPreconnected {t | (x,t) ∈ U}) → verticalIndependenceProperty U n) ∧
    (Dense {x : ℝ | IsPreconnected {t | (x,t) ∈ U}} → verticalIndependenceProperty U n) :=
  ⟨verticalIndependenceIffSectionTest domain, independenceOnConnectedSections domain,
    independenceOnDenseConnectedSections domain⟩

abbrev DomainsWithVerticalIndependence := @exercise_10_4_4_c_domains

end
end Zorich.MathematicalAnalysis2.Chapter10
