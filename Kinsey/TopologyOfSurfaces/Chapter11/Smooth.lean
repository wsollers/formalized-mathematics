import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds
import Kinsey.TopologyOfSurfaces.Chapter11.Fields
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set Filter Metric Module Real
open scoped ContDiff Topology Manifold RealInnerProductSpace InnerProductSpace
noncomputable section

variable {n m N : ℕ}

abbrev definition_11_11 (f : Point n → Point m) := ContDiff ℝ ∞ f
abbrev Smooth := @definition_11_11

theorem p239_l08 {f : Point n → Point m} (h : Smooth f) (p : Point n) :
    (fun w => f (p+w) - f p - fderiv ℝ f p w) =o[𝓝 0] fun w => w :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp ((h.differentiable (by simp) p).hasFDerivAt)
abbrev DifferentialApproximation := @p239_l08

def p239_l14 (f : Point n → Point m) (p : Point n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => fderiv ℝ f p (EuclideanSpace.single j 1) i
abbrev Jacobian := @p239_l14

def SmoothAlong {A : Set (Point n)} (g : A → Point m) :=
  ∀ x : A, ∃ G : Point n → Point m, ContDiffAt ℝ ∞ G x.val ∧
    ∀ᶠ y in 𝓝 x, G y.val = g y

def definition_11_12 {A : Set (Point n)} {B : Set (Point m)} (g : A → B) :=
  ∃ e : A ≃ₜ B, (∀ x, e x = g x) ∧ SmoothAlong (fun x => (e x).val) ∧
    SmoothAlong (fun y => (e.symm y).val)
abbrev AmbientDiffeomorphism := @definition_11_12

def definition_11_13 (n : ℕ) (M : Set (Point N)) :=
  Chapter04.Manifold n M ∧ ∀ p ∈ M, ∃ U : Set (Point N), U ⊆ M ∧
    U ∈ 𝓝[M] p ∧ ∃ f : Chapter04.Disc n → U, AmbientDiffeomorphism f
abbrev SmoothSubmanifold := @definition_11_13

theorem p239_l24 (n : ℕ) :
    ∃ g : Chapter04.Disc n → (Set.univ : Set (Point n)), AmbientDiffeomorphism g := by
  let e : Chapter04.Disc n ≃ₜ (Set.univ : Set (Point n)) :=
    Homeomorph.unitBall.symm.trans (Homeomorph.Set.univ _).symm
  refine ⟨e,e,fun _ => rfl,fun x => ?_,fun y => ?_⟩
  · refine ⟨OpenPartialHomeomorph.univUnitBall.symm,?_,Eventually.of_forall fun _ => rfl⟩
    exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds x.property)
  · exact ⟨OpenPartialHomeomorph.univUnitBall,
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).contDiffAt,
      Eventually.of_forall fun _ => rfl⟩
abbrev SmoothOpenDiscEquivalence := p239_l24

def p239_l25 (F : Point n → Point N) (x : Point n) :=
  (fderiv ℝ F x).range
abbrev ChartPlane := @p239_l25

def velocities (M : Set (Point N)) (p : Point N) :=
  {w | ∃ γ : ℝ → Point N, γ 0 = p ∧ HasDerivAt γ w 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ M}

theorem figure_11_18 {M : Set (Point N)} (F : Point n → Point N) (G : Point N → Point n)
    (x : Point n) (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G (F x))
    (hx : G (F x) = x) (hu : ∀ᶠ y in 𝓝 x, F y ∈ M)
    (hv : ∀ᶠ p in 𝓝 (F x), p ∈ M → F (G p) = p) :
    velocities M (F x) = (ChartPlane F x : Set (Point N)) := by
  have df := (hf.differentiableAt (by simp)).hasFDerivAt
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  ext w
  constructor
  · rintro ⟨γ,hγ,h',hm⟩
    have e := dg.comp_hasDerivAt_of_eq 0 h' hγ.symm
    have k := df.comp_hasDerivAt_of_eq 0 e (by simp [hγ,hx])
    have he : γ =ᶠ[𝓝 0] F ∘ G ∘ γ := by
      have H := h'.continuousAt.eventually (show ∀ᶠ p in 𝓝 (γ 0), p ∈ M → F (G p) = p
        by rwa [hγ])
      filter_upwards [hm,H] with t ht ht' using (ht' ht).symm
    exact ⟨_,(k.congr_of_eventuallyEq he).unique h'⟩
  · rintro ⟨u,rfl⟩
    let l (t : ℝ) := x + t • u
    have hl : HasDerivAt l u 0 := by
      simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
    have hl0 : l 0 = x := by simp [l]
    refine ⟨F ∘ l,by simp [hl0],df.comp_hasDerivAt_of_eq 0 hl hl0.symm,?_⟩
    exact hl.continuousAt.eventually (show ∀ᶠ y in 𝓝 (l 0), F y ∈ M by rwa [hl0])
abbrev TangentAsCurveVelocities := @figure_11_18

theorem p240_l03 {M : Set (Point N)} {p : Point N} (hp : p ∈ M)
    (h : ∀ q ∈ M, ∀ i, p i ≤ q i) : velocities M p = {0} := by
  ext w
  constructor
  · rintro ⟨γ,h₀,hγ,hm⟩
    change w = 0
    ext i
    have he : IsLocalMin (fun t => γ t i) 0 := by
      filter_upwards [hm] with t ht
      simpa [h₀] using h (γ t) ht i
    exact he.hasDerivAt_eq_zero
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (γ 0) i).comp_hasDerivAt 0 hγ)
  · rintro (rfl : w = 0)
    exact ⟨fun _ => p,rfl,hasDerivAt_const _ _,Eventually.of_forall (fun _ => hp)⟩
abbrev CornerHasOnlyZeroVelocity := @p240_l03

/-- At any point on two supporting faces, all chart derivatives have at most
one free coordinate. A smooth local inverse would make the derivative injective. -/
theorem p240_l03_cube {U : Set (Point 3)} (hU : ∀ p ∈ U, ∀ l, |p l| ≤ 1)
    (p : U) (i j : Fin 3) (hij : i ≠ j) (hi : |p.val i| = 1) (hj : |p.val j| = 1) :
    ¬ ∃ f : Chapter04.Disc 2 → U, AmbientDiffeomorphism f := by
  rintro ⟨_,e,_,he,hg⟩
  let x := e.symm p
  have hx : e x = p := e.apply_symm_apply p
  obtain ⟨F,hF,heF⟩ := he x
  obtain ⟨G,hG,heG⟩ := hg (e x)
  have hFx : F x.val = (e x).val := heF.self_of_nhds
  rw [← hFx] at hG
  have hloc : ∀ᶠ z in 𝓝 x.val, F z ∈ U ∧ G (F z) = z := by
    rw [← nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds x.property),
      ← eventually_nhds_subtype_iff _ x (fun z => F z ∈ U ∧ G (F z) = z)]
    filter_upwards [heF,e.continuous.continuousAt.eventually heG] with z hz hz'
    rw [hz,hz',e.symm_apply_apply]
    exact ⟨(e z).property,rfl⟩
  let L := fderiv ℝ F x.val
  have df := (hF.differentiableAt (by simp)).hasFDerivAt
  have dg := (hG.differentiableAt (by simp)).hasFDerivAt
  have hgf : id =ᶠ[𝓝 x.val] G ∘ F := hloc.mono fun _ hz => hz.2.symm
  have hinj : Function.Injective L := by
    have hd := ((dg.comp x.val df).congr_of_eventuallyEq hgf).unique
      (hasFDerivAt_id (𝕜 := ℝ) x.val)
    exact Function.LeftInverse.injective
      (show Function.LeftInverse (fderiv ℝ G (F x.val)) L from
        fun u => DFunLike.congr_fun hd u)
  have flat (l : Fin 3) (hl : |p.val l| = 1) (u : Point 2) : L u l = 0 := by
    have h : IsLocalExtr (fun z => F z l) x.val := by
      rw [← hx,← hFx] at hl
      rcases le_total 0 (F x.val l) with h|h
      · right
        rw [abs_of_nonneg h] at hl
        filter_upwards [hloc] with z hz using (le_abs_self _).trans ((hU _ hz.1 l).trans hl.ge)
      · left
        rw [abs_of_nonpos h] at hl
        filter_upwards [hloc] with z hz
        change F x.val l ≤ F z l
        linarith [(abs_le.mp (hU _ hz.1 l)).1]
    exact DFunLike.congr_fun (h.hasFDerivAt_eq_zero
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (F x.val) l).comp x.val df)) u
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  let A : Point 2 →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k).comp L
  have ha : Function.Injective A.toLinearMap := by
    intro u v h
    apply hinj
    ext l
    rcases hk l with hli|hlj|hlk
    · rw [hli,flat i hi,flat i hi]
    · rw [hlj,flat j hj,flat j hj]
    · rw [hlk]; exact h
  have hr := LinearMap.finrank_le_finrank_of_injective ha
  norm_num [Point,Chapter02.p013_l25] at hr
abbrev SupportingFacesExcludeSmoothCharts := @p240_l03_cube

theorem p240_l06 : IsManifold (𝓡 1) ω Circle := inferInstance
abbrev AnalyticCircle := p240_l06

def arc (t : ℝ) := (cos (π*t),sin (π*t))

theorem p240_l08_counterexample : arc 1 = (-1,0) ∧ arc 1 ≠ (1,0) := by
  norm_num [arc]
abbrev HalfTurnAtOne := p240_l08_counterexample

-- Parameter 0, not 1: changed because of Errata Kinsey-048.
theorem p240_l08_corrected :
    arc 0 = (1,0) ∧ ContDiff ℝ ∞ arc ∧
      ∀ t : ℝ, |t| < 1/2 →
        arcsin (arc t).2 / π = t ∧
        ContDiffAt ℝ ∞ (fun p : Chapter02.XY => arcsin p.2 / π) (arc t) := by
  refine ⟨by simp [arc],by unfold arc; fun_prop,fun t ht => ?_⟩
  have hl : -(π/2) < π*t := by nlinarith [mul_lt_mul_of_pos_left (abs_lt.mp ht).1 pi_pos]
  have hu : π*t < π/2 := by nlinarith [mul_lt_mul_of_pos_left (abs_lt.mp ht).2 pi_pos]
  have h := arcsin_sin hl.le hu.le
  have hn : sin (π*t) ≠ -1 := fun e => by rw [e,arcsin_neg_one] at h; linarith
  have hp : sin (π*t) ≠ 1 := fun e => by rw [e,arcsin_one] at h; linarith
  refine ⟨?_, ((contDiffAt_arcsin hn hp).comp (arc t) contDiffAt_snd).div_const π⟩
  change arcsin (sin (π*t)) / π = t
  rw [h,mul_div_cancel_left₀ _ pi_pos.ne']
abbrev SmoothLocalAngleAtOne := p240_l08_corrected

theorem p240_l10 (t : ℝ) :
    (arc t).1 ^ 2 + (arc t).2 ^ 2 = 1 ∧
    HasDerivAt arc (-π * (arc t).2,π * (arc t).1) t := by
  refine ⟨cos_sq_add_sin_sq _,?_⟩
  have h := (hasDerivAt_id' t).const_mul π
  exact (h.cos.congr_deriv (by unfold arc; dsimp; ring)).prodMk
    (h.sin.congr_deriv (by unfold arc; dsimp; ring))
abbrev CircleParametricDerivative := p240_l10

theorem p240_l14 (x y : Point n) : ⟪x,y⟫ = ∑ i, x i*y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
abbrev DotProductInCoordinates := @p240_l14

theorem p240_l16 (x y : ℝ) : x*(-π*y) + y*(π*x) = 0 := by ring
abbrev CircleTangentIsNormalToRadius := p240_l16

theorem p240_l19 [Fact (finrank ℝ (Point N) = n+1)] (p : sphere (0 : Point N) 1) :
    (mfderiv (𝓡 n) 𝓘(ℝ,Point N) ((↑) : sphere (0 : Point N) 1 → Point N) p :
      TangentSpace (𝓡 n) p →L[ℝ] Point N).range = (ℝ ∙ (p : Point N))ᗮ :=
  range_mfderiv_coe_sphere (n := n) p
abbrev SphereTangentHyperplane := @p240_l19

def definition_11_14 {M : Set (Point N)} (_ : SmoothSubmanifold n M)
    (v : M → Point N) :=
  Continuous v ∧ ∀ p, v p ∈ velocities M p.val
abbrev TangentVectorField := @definition_11_14

theorem exercise_11_19 {M : Set (Point N)} [CompactSpace M] {h : SmoothSubmanifold n M}
    {v : M → Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v) :
    {x | Critical v x}.Finite :=
  (isClosed_eq hv.1 (continuous_const (y := (0 : Point N)))).isCompact.finite hi
abbrev FinitelyManyIsolatedZeros := @exercise_11_19

theorem p237_l02 {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace E] [T1Space E] [Zero E] (v : C(X,E)) (hi : IsolatedZeros v) :
    {x | Critical v x}.Finite :=
  (isClosed_singleton.preimage v.continuous).isCompact.finite hi
abbrev CompactZeroSetIsFinite := @p237_l02

end
end Kinsey.TopologyOfSurfaces.Chapter11
