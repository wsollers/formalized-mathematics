import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Primitives
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Metric Complex InnerProductSpace Laplacian Chapter02 Chapter03 Chapter04
open scoped Topology ComplexConjugate ContDiff
variable {U V : Set ℂ} {u v : ℂ → ℝ} {F : ℂ → ℂ} {p : ℂ}

abbrev definition_7_1_1 (u : ℂ → ℝ) (U : Set ℂ) := HarmonicOnNhd u U
abbrev Harmonic := definition_7_1_1
abbrev p166_l03 := @laplacian_eq_iteratedFDeriv_complexPlane
abbrev PlaneHessianTrace := @p166_l03
abbrev p166_l94 := @laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
abbrev EuclideanHessianTrace := @p166_l94

theorem p165_l25 (o : IsOpen U) : Harmonic u U ↔
    ContDiffOn ℝ 2 u U ∧ ∀ z ∈ U, Δ u z = 0 :=
  ⟨fun h => ⟨h.contDiffOn,fun z hz => (h z hz).2.eq_of_nhds⟩,
   fun h z hz => ⟨h.1.contDiffAt (o.mem_nhds hz),(o.eventually_mem hz).mono h.2⟩⟩
abbrev ClassicalLaplaceEquation := @p165_l25

def slope (u : ℂ → ℝ) (z : ℂ) : ℂ := fderiv ℝ u z 1 - I * fderiv ℝ u z I

lemma realSlope (d : DifferentiableAt ℂ F p) (e : (re ∘ F) =ᶠ[𝓝 p] u) :
    deriv F p = slope u p := by
  have D := reCLM.hasFDerivAt.comp p d.hasDerivAt.complexToReal_fderiv
  unfold slope
  rw [← e.fderiv_eq,show re ∘ F = reCLM ∘ F from rfl,D.fderiv]
  apply Complex.ext <;> simp

lemma liftFromPrimitive (o : IsOpen U) (c : IsPreconnected U)
    (h : DifferentiableOn ℝ u U) (d : Primitive F (slope u) U) :
    ∃ G, Holomorphic G U ∧ EqOn (re ∘ G) u U := by
  have k (z) (hz : z ∈ U) := reCLM.hasFDerivAt.comp z (d z hz).complexToReal_fderiv
  have zder : EqOn (fderiv ℝ (reCLM ∘ F - u)) 0 U := by
    intro z hz
    rw [((k z hz).sub (h.differentiableAt (o.mem_nhds hz)).hasFDerivAt).fderiv]
    ext w
    have t : fderiv ℝ u z w = w.re * fderiv ℝ u z 1 + w.im * fderiv ℝ u z I := by
      conv_lhs => rw [show w = w.re • (1:ℂ) + w.im • I by simp]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp [slope,t]; ring
  obtain ⟨a,e⟩ := o.exists_is_const_of_fderiv_eq_zero c
    ((show DifferentiableOn ℝ (reCLM ∘ F) U from
      fun z hz => (k z hz).differentiableAt.differentiableWithinAt).sub h) zder
  refine ⟨fun z => F z - a,fun z hz => (d z hz).differentiableAt.sub_const _,fun z hz => ?_⟩
  simpa [← e z hz] using (show (F z).re - ((F z).re - u z) = u z by ring)

theorem p166_l60 (o : IsOpen U) (d : Holomorphic F U) :
    Harmonic (re ∘ F) U ∧ Harmonic (im ∘ F) U := by
  have a := ((p027_l15 o).mp d).analyticOnNhd o
  exact ⟨fun z hz => (a z hz).harmonicAt_re,fun z hz => (a z hz).harmonicAt_im⟩
abbrev HarmonicCoordinates := @p166_l60

lemma harmCongr (o : IsOpen U) (h : Harmonic u U) (e : EqOn u v U) : Harmonic v U :=
  fun z hz => (harmonicAt_congr_nhds (e.eventuallyEq_of_mem (o.mem_nhds hz))).mp (h z hz)

theorem p166_l31 (o : IsOpen U) (h : ContDiffOn ℝ 2 u U) :
    Harmonic u U ↔ Holomorphic (fun z => slope u z / 2) U := by
  refine ⟨fun k z hz => (HarmonicAt.differentiableAt_complex_partial (k z hz)).div_const _,?_⟩
  intro d z hz
  obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp o z hz
  have d' : Holomorphic (slope u) (ball z r) := fun w hw => by
    simpa only [div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] using
      (d w (s hw)).mul_const (2:ℂ)
  obtain ⟨G,g⟩ := ((p027_l15 isOpen_ball).mp d').isExactOn_ball
  obtain ⟨L,l,e⟩ := liftFromPrimitive isOpen_ball (convex_ball z r).isPreconnected
    ((h.differentiableOn two_ne_zero).mono s) g
  exact harmCongr isOpen_ball (p166_l60 isOpen_ball l).1 e _ (mem_ball_self hr)
abbrev ComplexPartialCriterion := @p166_l31

theorem proposition_7_1_2 (s : Simply U) (h : Harmonic u U) :
    ∃ F, Holomorphic F U ∧ EqOn (re ∘ F) u U := by
  obtain ⟨F,d⟩ := theorem_4_3_3 s (f := slope u)
    (fun z hz => HarmonicAt.differentiableAt_complex_partial (h z hz))
  exact liftFromPrimitive s.1.1 s.1.2.isPreconnected (h.contDiffOn.differentiableOn two_ne_zero) d
abbrev SimplyConnectedLift := @proposition_7_1_2

lemma localLift (h : HarmonicAt u p) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ (re ∘ F) =ᶠ[𝓝 p] u := by
  obtain ⟨r,a,b⟩ := Metric.mem_nhds_iff.mp h.eventually
  obtain ⟨F,d,e⟩ := (show HarmonicOnNhd u (ball p r) from fun _ hz => b hz).exists_analyticOnNhd_ball_re_eq
  exact ⟨F,d _ (mem_ball_self a),e.eventuallyEq_of_mem (ball_mem_nhds _ a)⟩

theorem proposition_7_1_3_i (o : IsOpen U) : Harmonic u U ↔
    ∀ p ∈ U, ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ F, Holomorphic F V ∧ EqOn (re ∘ F) u V := by
  constructor
  · intro h p hp
    obtain ⟨r,a,b⟩ := Metric.isOpen_iff.mp o p hp
    obtain ⟨F,d,e⟩ := (h.mono b).exists_analyticOnNhd_ball_re_eq
    exact ⟨_,isOpen_ball,mem_ball_self a,b,F,fun z hz => (d z hz).differentiableAt,e⟩
  · intro h p hp
    obtain ⟨V,v,m,_,F,d,e⟩ := h p hp
    exact harmCongr v (p166_l60 v d).1 e p m
abbrev LocalRealParts := @proposition_7_1_3_i

theorem p166_l33 (h : HarmonicAt u p) :
    ∃ G H : ℂ → ℂ, AnalyticAt ℂ G p ∧ AnalyticAt ℂ H p ∧
      (∀ᶠ z in 𝓝 p, (u z : ℂ) = G z + conj (H z)) ∧
      (∀ᶠ z in 𝓝 p, u z = (I * (G z + H z)).im) ∧ deriv G p = slope u p / 2 := by
  obtain ⟨F,d,e⟩ := localLift h
  refine ⟨fun z => F z / 2,fun z => F z / 2,by fun_prop,by fun_prop,?_,?_,?_⟩
  · filter_upwards [e] with z hz
    rw [← hz]; apply Complex.ext <;> simp [div_re,div_im] <;> ring
  · filter_upwards [e] with z hz
    rw [← hz]; simp [div_re]
  · exact (d.differentiableAt.hasDerivAt.div_const _).deriv.trans (by rw [realSlope d.differentiableAt e])
abbrev LocalSplitAndImaginaryPart := @p166_l33

theorem p167_l15 (h : Harmonic u U) : AnalyticOnNhd ℝ u U :=
  fun z hz => HarmonicAt.analyticAt (h z hz)
abbrev RealAnalyticHarmonic := @p167_l15
theorem proposition_7_1_4 (h : Harmonic u U) : ContDiffOn ℝ ∞ u U :=
  fun z hz => ((p167_l15 h z hz).contDiffAt).contDiffWithinAt
abbrev SmoothHarmonic := @proposition_7_1_4

def pair (u v : ℂ → ℝ) (z : ℂ) : ℂ := u z + v z * I
def definition_7_1_5 (u v : ℂ → ℝ) (U : Set ℂ) :=
  Harmonic u U ∧ Harmonic v U ∧ Holomorphic (pair u v) U
abbrev HarmonicConjugate := definition_7_1_5

lemma ofPair (o : IsOpen U) (d : Holomorphic (pair u v) U) : HarmonicConjugate u v U :=
  ⟨harmCongr o (p166_l60 o d).1 (by intro z _; simp [pair]),
   harmCongr o (p166_l60 o d).2 (by intro z _; simp [pair]),d⟩

theorem p167_l24 (s : Simply U) (h : Harmonic u U) : ∃ v, HarmonicConjugate u v U := by
  obtain ⟨F,d,e⟩ := proposition_7_1_2 s h
  refine ⟨im ∘ F,ofPair s.1.1 fun z hz => (d z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [s.1.1.eventually_mem hz] with w hw
  simp [pair,← e hw]
abbrev ConjugateExists := @p167_l24

theorem proposition_7_1_6 {w : ℂ → ℝ} (o : IsOpen U) (c : IsPreconnected U)
    (d : HarmonicConjugate u v U) (e : HarmonicConjugate u w U) :
    ∃ a : ℝ, ∀ z ∈ U, v z = w z + a := by
  have k : Holomorphic (fun z => ((v z - w z : ℝ) : ℂ)) U := by
    have t : (fun z => ((v z - w z : ℝ) : ℂ)) =
        fun z => (pair u v z - pair u w z) / I := by
      funext z; apply Complex.ext <;> simp [pair,div_re,div_im] <;> ring
    rw [t]; exact fun z hz => ((d.2.2 z hz).sub (e.2.2 z hz)).div_const _
  obtain ⟨a,b⟩ := exercise_2_1_5 o c k (by simp)
  exact ⟨a,fun z hz => by have := ofReal_injective (b z hz); linarith⟩
abbrev ConjugateConstantDifference := @proposition_7_1_6

theorem proposition_7_1_7 (o : IsOpen U) (d : Holomorphic F U) (n : ∀ z ∈ U, F z ≠ 0) :
    Harmonic (fun z => Real.log ‖F z‖) U :=
  fun z hz => (((p027_l15 o).mp d).analyticAt (o.mem_nhds hz)).harmonicAt_log_norm (n z hz)
abbrev LogModulusHarmonic := @proposition_7_1_7
abbrev exercise_7_1_1 := @proposition_7_1_7
abbrev LogModulusExercise := @exercise_7_1_1

theorem p167_l25 : Harmonic (fun z => Real.log ‖z‖) {0}ᶜ ∧
    ¬∃ v, HarmonicConjugate (fun z => Real.log ‖z‖) v {0}ᶜ := by
  refine ⟨proposition_7_1_7 isOpen_compl_singleton (F := id) (fun _ _ => differentiableAt_id)
    (fun _ hz => hz),?_⟩
  rintro ⟨v,h⟩
  apply exercise_3_2_6
  let u := fun z : ℂ => Real.log ‖z‖
  refine ⟨pair u v,fun z hz => ?_⟩
  have nz : z ≠ 0 := hz
  let G := fun w : ℂ => log (w/z) + (u z : ℂ)
  have d : HasDerivAt G z⁻¹ z := by
    simpa [G,div_self nz] using (((hasDerivAt_id' z).div_const z).clog
      (by simpa [div_self nz] using one_mem_slitPlane)).add_const (u z : ℂ)
  have e : re ∘ G =ᶠ[𝓝 z] u := by
    filter_upwards [isOpen_compl_singleton.eventually_mem hz] with w hw
    simp [G,u,log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr (show w ≠ 0 from hw))
      (norm_ne_zero_iff.mpr nz)]
  have l : re ∘ pair u v =ᶠ[𝓝 z] u := Eventually.of_forall fun _ => by simp [pair]
  dsimp only; rw [← d.deriv,realSlope d.differentiableAt e,← realSlope (h.2.2 z hz) l]
  exact (h.2.2 z hz).hasDerivAt
abbrev LogHasNoGlobalConjugate := p167_l25

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
