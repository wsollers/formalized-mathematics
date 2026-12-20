import Trench.IntroductionToRealAnalysis.Chapter05.Radial
import Lebl.BasicAnalysis2.Chapter08.MixedExample
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real Asymptotics
open scoped Topology RealInnerProductSpace
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial staircase p040_l11)
variable {n : ℕ} {x : E n} {f g : E n → ℝ} {a b : ℝ} {i : Fin n}

def definition_5_3_1 (f : E n → ℝ) (x v : E n) (a : ℝ) :=
  ‖v‖ = 1 ∧ HasLineDerivAt ℝ f a x v

theorem p327_l15 (v : E n) :
    definition_5_3_1 f x v a ↔ ‖v‖ = 1 ∧
      Tendsto (fun t : ℝ => (f (x+t • v)-f x)/t) (𝓝[≠] 0) (𝓝 a) := by
  simp only [definition_5_3_1,hasLineDerivAt_iff_tendsto_slope_zero,smul_eq_mul,div_eq_inv_mul]

abbrev p327_l58 := @Lebl.BasicAnalysis2.Chapter08.definition_8_3_8

theorem theorem_5_3_2 (h : HasPartial f a x i) (k : HasPartial g b x i) :
    HasPartial (f+g) (a+b) x i ∧ HasPartial (f*g) (a*g x+f x*b) x i ∧
    (g x ≠ 0 → HasPartial (f/g) ((g x*a-f x*b)/g x^2) x i) := by
  change HasDerivAt (fun t : ℝ => f (x+t • axis i)) a 0 at h
  change HasDerivAt (fun t : ℝ => g (x+t • axis i)) b 0 at k
  refine ⟨h.add k,?_,fun e => ?_⟩
  · simpa [HasPartial,Lebl.BasicAnalysis2.Chapter08.definition_8_3_8,HasLineDerivAt] using! h.mul k
  · simpa [HasPartial,Lebl.BasicAnalysis2.Chapter08.definition_8_3_8,HasLineDerivAt,mul_comm a]
      using! h.div k (by simpa using e)

abbrev p329_l09 := @Lebl.BasicAnalysis2.Chapter08.p060_l27

theorem p333_l04 : (∀ i, HasPartial crossRatio 0 0 i) ∧ ¬ContinuousAt crossRatio 0 ∧
    ¬DifferentiableAt ℝ crossRatio 0 := by
  refine ⟨fun i => ?_,exercise_5_2_11.1,fun h => exercise_5_2_11.1 h.continuousAt⟩
  change HasDerivAt (fun t : ℝ => crossRatio (0+t • axis i)) 0 0
  fin_cases i <;> simpa [crossRatio,axis,EuclideanSpace.single_apply] using
    (hasDerivAt_const (0:ℝ) (0:ℝ))

def definition_5_3_5 (D : Set (E n)) (f : E n → ℝ) (x : E n) :=
  x ∈ interior D ∧ DifferentiableAt ℝ f x

def p335_l10 (m : Fin n → ℝ) : E n →L[ℝ] ℝ :=
  ∑ i, m i • Lebl.BasicAnalysis2.Chapter08.coord i

@[simp] theorem form_eval (m : Fin n → ℝ) (v : E n) : p335_l10 m v = ∑ i, m i*v i := by
  simp [p335_l10,ContinuousLinearMap.sum_apply,Lebl.BasicAnalysis2.Chapter08.coord]

theorem form_axis (m : Fin n → ℝ) (i : Fin n) : p335_l10 m (axis i) = m i := by
  simp [axis,EuclideanSpace.single_apply]

theorem errorTest {L : E n →L[ℝ] ℝ} :
    HasFDerivAt f L x ↔ Tendsto (fun y => (f y-f x-L (y-x))/‖y-x‖) (𝓝 x) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto,tendsto_zero_iff_norm_tendsto_zero (f := fun y =>
    (f y-f x-L (y-x))/‖y-x‖)]
  simp [norm_div,div_eq_inv_mul]

theorem p333_l50 :
    DifferentiableAt ℝ f x ↔ ∃ m : Fin n → ℝ,
      Tendsto (fun y => (f y-f x-∑ i, m i*(y i-x i))/‖y-x‖) (𝓝[≠] x) (𝓝 0) := by
  constructor
  · intro h
    refine ⟨part f x,?_⟩
    simpa [p040_l11 h.hasFDerivAt,smul_eq_mul,mul_comm] using
      (errorTest.mp h.hasFDerivAt).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  · rintro ⟨m,t⟩
    have h : HasFDerivAt f (p335_l10 m) x := by
      rw [errorTest]
      let u := fun y => (f y-f x-p335_l10 m (y-x))/‖y-x‖
      have e : u x = 0 := by simp [u]
      have c : ContinuousAt u x := by
        rw [← continuousWithinAt_univ,← continuousWithinAt_sdiff_self,← compl_eq_univ_sdiff,
          ContinuousWithinAt,e]
        simpa [u] using t
      exact e ▸ c.tendsto
    exact h.differentiableAt

theorem theorem_5_3_6 {m : Fin n → ℝ} (h : HasFDerivAt f (p335_l10 m) x) (i : Fin n) :
    HasPartial f (m i) x i ∧ part f x i = m i := by
  have u := h.hasLineDerivAt (axis i)
  rw [form_axis] at u; exact ⟨u,u.lineDeriv⟩

abbrev theorem_5_3_7 := @DifferentiableAt.continuousAt

theorem p335_l41 (d : DifferentiableAt ℝ f x) :
    ∃! L : E n →L[ℝ] ℝ, HasFDerivAt f L x ∧ ∀ v, L v = ∑ i, part f x i*v i := by
  refine ⟨_,⟨d.hasFDerivAt,fun v => ?_⟩,fun _ h => h.1.unique d.hasFDerivAt⟩
  simpa [smul_eq_mul,mul_comm] using p040_l11 d.hasFDerivAt v

abbrev p336_l16 := @PiLp.hasFDerivAt_apply

theorem lemma_5_3_8 (h : DifferentiableAt ℝ f x) :
    ∃ η : E n → ℝ, η x = 0 ∧ Tendsto η (𝓝 x) (𝓝 0) ∧
      ∀ y, f y-f x = fderiv ℝ f x (y-x) + η y*‖y-x‖ := by
  refine ⟨fun y => (f y-f x-fderiv ℝ f x (y-x))/‖y-x‖,by simp,
    errorTest.mp h.hasFDerivAt,fun y => ?_⟩
  by_cases e : y = x
  · simp [e]
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))]; ring

theorem p335_l14 {L : E n →L[ℝ] ℝ} :
    HasFDerivAt f L x ↔ ∃ η : E n → ℝ, Tendsto η (𝓝 x) (𝓝 0) ∧
      ∀ y, f y-f x = L (y-x) + η y*‖y-x‖ := by
  constructor
  · intro h
    obtain ⟨η,_,t,e⟩ := lemma_5_3_8 h.differentiableAt
    rw [h.fderiv] at e; exact ⟨η,t,e⟩
  · rintro ⟨η,t,e⟩
    rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
    intro ε hε
    filter_upwards [t.abs.eventually (gt_mem_nhds (by simpa using hε : |(0:ℝ)| < ε))] with y hy
    rw [e,add_sub_cancel_left,norm_mul,Real.norm_eq_abs,norm_norm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _)

def rates (f : E n → ℝ) (x : E n) (L : E n → ℝ) :=
  ∀ v, HasLineDerivAt ℝ f (L v) x v

def jet (f : E n → ℝ) (x : E n) (L : E n → ℝ) :=
  DifferentiableAt ℝ f x ∧ ∀ v, fderiv ℝ f x v = L v

theorem jetOf {L : E n → ℝ} (d : DifferentiableAt ℝ f x) (s : rates f x L) : jet f x L :=
  ⟨d,fun v => (d.hasFDerivAt.hasLineDerivAt v).unique (s v)⟩

theorem jet.rate {L : E n → ℝ} (h : jet f x L) : rates f x L := by
  intro v; rw [← h.2 v]; exact h.1.hasFDerivAt.hasLineDerivAt _

theorem theorem_5_3_9 {A B : E n →L[ℝ] ℝ} (h : HasFDerivAt f A x) (k : HasFDerivAt g B x) :
    HasFDerivAt (f+g) (A+B) x ∧ HasFDerivAt (f*g) (f x • B + g x • A) x ∧
    (g x ≠ 0 → jet (f/g) x (fun v => (g x*A v-f x*B v)/g x^2)) := by
  refine ⟨h.add k,h.mul k,fun e => jetOf (show DifferentiableAt ℝ (f/g) x by rw [div_eq_mul_inv]; exact h.differentiableAt.mul (k.differentiableAt.inv e)) ?_⟩
  intro v
  have u := h.hasLineDerivAt v
  have w := k.hasLineDerivAt v
  unfold HasLineDerivAt at *
  simpa [mul_comm (A v)] using! u.div w (by simpa using e)

theorem theorem_5_3_10 (d : ∀ᶠ y in 𝓝 x, ∀ i, HasPartial f (part f y i) y i)
    (c : ∀ i, ContinuousAt (fun y => part f y i) x) : HasFDerivAt f (p335_l10 (part f x)) x := by
  let L := p335_l10 (part f x)
  let r := fun y => f y-L y
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε e
  let b := ε/(n+1:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have k : ∀ᶠ y in 𝓝 x, ∀ i, ∃ a, HasPartial r a y i ∧ |a| ≤ b := by
    apply eventually_all.mpr; intro i
    filter_upwards [d,(c i).tendsto.eventually (ball_mem_nhds _ hb)] with y h hy
    have u := L.hasFDerivAt.hasLineDerivAt (x := y) (axis i)
    rw [show L (axis i) = part f x i from form_axis ..] at u
    exact ⟨_,HasDerivAt.sub (h i) u,by simpa [mem_ball,Real.dist_eq] using
      (show dist (part f y i) (part f x i) ≤ b from le_of_lt hy)⟩
  obtain ⟨δ,hδ,u⟩ := Metric.mem_nhds_iff.mp k
  filter_upwards [ball_mem_nhds (0:E n) (show 0 < δ/(n+1:ℝ) by positivity)] with z hz
  rw [mem_ball,dist_zero_right,lt_div_iff₀ (by positivity)] at hz
  have v := staircase (f := r) x z b hb.le (fun y hy =>
    u (by rw [mem_ball,dist_eq_norm]; nlinarith))
  rw [Real.norm_eq_abs,show f (x+z)-f x-p335_l10 (part f x) z = r (x+z)-r x by
    unfold r L; rw [map_add]; ring]
  refine v.trans ?_
  rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold b; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith

def p339_l37 (f : E n → ℝ) (S : Set (E n)) := ∃ U, IsOpen U ∧ S ⊆ U ∧
  Lebl.BasicAnalysis2.Chapter08.GoodPartials f U

theorem p339_l39 {S : Set (E n)} (h : p339_l37 f S) (hx : x ∈ S) :
    DifferentiableAt ℝ f x := by
  obtain ⟨U,o,a,b⟩ := h
  have u := o.mem_nhds (a hx)
  exact (theorem_5_3_10 ((eventually_mem_set.mpr u).mono fun z hz i => (b i).1 z hz)
    (fun i => (b i).2.continuousAt u)).differentiableAt

abbrev exercise_5_3_13 := @lemma_5_3_8

theorem exercise_5_3_15 {M : ℝ} (p : 0 ≤ M)
    (d : ∀ᶠ y in 𝓝 x, ∀ i, ∃ a, HasPartial f a y i ∧ |a| ≤ M) : ContinuousAt f x := by
  obtain ⟨δ,hδ,u⟩ := Metric.mem_nhds_iff.mp d
  rw [Metric.continuousAt_iff]
  intro ε e
  refine ⟨min (δ/(n+1:ℝ)) (ε/(n*M+1)),by positivity,fun {y} hy => ?_⟩
  rw [dist_eq_norm,lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)] at hy
  have v := staircase (f := f) x (y-x) M p (by
    intro z hz; apply u; rw [mem_ball,dist_eq_norm]
    exact lt_of_le_of_lt hz (by rw [mul_comm]; exact hy.1))
  rw [Real.dist_eq]
  rw [show x+(y-x) = y by abel] at v
  exact lt_of_le_of_lt v (by nlinarith [hy.2,norm_nonneg (y-x)])

theorem exercise_5_3_19_a (h : DifferentiableAt ℝ f x) (v : E n) :
    HasLineDerivAt ℝ f (∑ i, part f x i*v i) x v := by
  have d := h.hasFDerivAt.hasLineDerivAt v
  simpa [p040_l11 h.hasFDerivAt,smul_eq_mul,mul_comm] using d

abbrev TwoSidedUnitDirection := @definition_5_3_1 -- 327:7-17
abbrev UnitSlopeAsADeletedLimit := @p327_l15 -- 327:11-17
abbrev CoordinateSlice := @p327_l58 -- 327:58-328:35
abbrev CoordinateDerivativeAlgebra := @theorem_5_3_2 -- 328:63-329:8
abbrev OrderedPartialsInnermostFirst := @p329_l09 -- 329:9-36
abbrev PartialsDoNotImplyContinuity := @p333_l04 -- 333:4-33
abbrev InteriorTotalDifferentiability := @definition_5_3_5 -- 333:47-59
abbrev CoordinateLinearForm := @p335_l10 -- 335:10-13
abbrev FrechetAndCoordinateErrorEquivalence := @p333_l50 -- 333:50-59
abbrev LinearCoefficientsAreThePartials := @theorem_5_3_6 -- 334:34-335:9
abbrev TotalDerivativeGivesContinuity := @theorem_5_3_7 -- 335:24-35
abbrev UniqueDifferential := @p335_l41 -- 335:41-336:15
abbrev CoordinateDifferentials := @p336_l16 -- 336:16-30
abbrev ContinuousRemainderAtTheBase := @lemma_5_3_8 -- 337:39-43
abbrev VanishingScalarRemainderCriterion := @p335_l14 -- 335:14-23
abbrev DifferentialAlgebra := @theorem_5_3_9 -- 338:3-14
abbrev ContinuousPartialsAtOnePointSuffice := @theorem_5_3_10 -- 338:16-339:36
abbrev ContinuousPartialsOnAnOpenExtension := @p339_l37 -- 339:37-40
abbrev ContinuousPartialBridge := @p339_l39 -- 339:37-40
abbrev RemainderConstruction := @exercise_5_3_13 -- 346:74-75
abbrev BoundedLocalPartialsGiveContinuity := @exercise_5_3_15 -- 347:16-18
abbrev DirectionalDerivativeAsDotProduct := @exercise_5_3_19_a -- 347:48-58

end Trench.IntroductionToRealAnalysis.Chapter05
