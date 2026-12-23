import Mathlib.Topology.Separation.Connected
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.PolygonCorners
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Polygon
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter07
open scoped Topology ComplexConjugate Real
variable {p u ξ : ℂ} {g h m : ℂ → ℂ} {a : ℝ}

lemma tangent (unit : ‖ξ‖ = 1) (diff : DifferentiableAt ℂ h ξ)
    (line : ∀ᶠ z in 𝓝 ξ, ‖z‖ = 1 → (h z).re = 0) :
    (I * ξ * deriv h ξ).re = 0 := by
  let c := fun t : ℂ => ξ * exp (t * I)
  have D : HasDerivAt c (ξ * I) (↑(0 : ℝ) : ℂ) := by
    simpa [c] using (((hasDerivAt_id' (0 : ℂ)).mul_const I).cexp.const_mul ξ)
  have point : c ↑(0 : ℝ) = ξ := by simp [c]
  have d : HasDerivAt h (deriv h ξ) (c ↑(0 : ℝ)) := by rw [point]; exact diff.hasDerivAt
  have ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (h (c t)).re = 0 := by
    have lim : Tendsto (fun t : ℝ => c t) (𝓝 0) (𝓝 ξ) := by
      simpa only [point] using D.comp_ofReal.continuousAt.tendsto
    filter_upwards [lim.eventually line] with t ht
    exact ht (by simp [c, unit])
  have zero := ((d.comp _ D).real_of_complex).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ev)
  rw [show I * ξ * deriv h ξ = deriv h ξ * (ξ * I) by ring, zero]

lemma straightSide (unit : ‖ξ‖ = 1) (hol : AnalyticAt ℂ m ξ) (reg : deriv m ξ ≠ 0)
    (line : ∀ᶠ z in 𝓝 ξ, ‖z‖ = 1 → (m z).im = 0) :
    (1 + ξ * logDeriv (deriv m) ξ).re = 0 := by
  have first : ∀ᶠ z in 𝓝 ξ, ‖z‖ = 1 → (z * deriv m z).re = 0 := by
    filter_upwards [hol.eventually_analyticAt, eventually_eventually_nhds.mpr line] with z hz near size
    have eq := tangent size (hz.differentiableAt.const_mul (-I)) (near.mono
      fun t ht he => by simp [ht he])
    rw [deriv_const_mul_field, show I * z * (-I * deriv m z) = z * deriv m z by
      linear_combination -z * deriv m z * I_mul_I] at eq
    exact eq
  have d := (hasDerivAt_id' ξ).mul hol.deriv.differentiableAt.hasDerivAt
  have second := tangent unit d.differentiableAt first
  rw [d.deriv, mul_assoc, I_mul_re] at second
  have nz : ξ ≠ 0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  rw [logDeriv_apply, show 1 + ξ * (deriv (deriv m) ξ / deriv m ξ) =
    (ξ * (1 * deriv m ξ + ξ * deriv (deriv m) ξ)) / (ξ * deriv m ξ) by field_simp,
    div_re, first.self_of_nhds unit, neg_eq_zero.mp second]
  simp

lemma logPower {b : ℂ} (diff : DifferentiableAt ℂ m ξ) (cut : m ξ ∈ slitPlane) :
    logDeriv (fun z => m z ^ b) ξ = b * logDeriv m ξ := by
  have nz := slitPlane_ne_zero cut
  have npow : m ξ ^ b ≠ 0 := cpow_ne_zero_iff.mpr (.inl nz)
  rw [logDeriv_apply, (diff.hasDerivAt.cpow_const cut).deriv, cpow_sub _ _ nz, cpow_one,
    logDeriv_apply]
  field_simp

lemma logCongr (same : g =ᶠ[𝓝 ξ] h) : logDeriv g ξ = logDeriv h ξ := by
  rw [logDeriv_apply, logDeriv_apply, same.deriv_eq, same.self_of_nhds]

lemma cornerLog (pos : 0 < a) (nz : u ≠ 0) (hol : AnalyticAt ℂ m ξ)
    (reg : deriv m ξ ≠ 0) (side : 0 < (m ξ).im)
    (same : g =ᶠ[𝓝 ξ] sector p u a ∘ m) :
    logDeriv (deriv g) ξ = ((a : ℂ)-1) * logDeriv m ξ + logDeriv (deriv m) ξ := by
  let P : ℂ → ℂ := fun z => -I * m z
  have hd : DifferentiableAt ℂ P ξ := hol.differentiableAt.const_mul _
  have power := hd.hasDerivAt.cpow_const (c := (a : ℂ)-1) (cut side)
  have eq : deriv g =ᶠ[𝓝 ξ] fun z =>
      (u * (a : ℂ) * -I) * ((P z ^ ((a : ℂ)-1)) * deriv m z) := by
    apply same.deriv.trans
    filter_upwards [hol.eventually_analyticAt,
      (continuous_im.continuousAt.comp hol.continuousAt).eventually (lt_mem_nhds side)] with z az upper
    rw [((sectorDerivative (p := p) (u := u) (a := a) upper).comp z az.differentiableAt.hasDerivAt).deriv]
    unfold P
    ring
  have factor : u * (a : ℂ) * -I ≠ 0 :=
    mul_ne_zero (mul_ne_zero nz (ofReal_ne_zero.mpr pos.ne')) (neg_ne_zero.mpr I_ne_zero)
  have npow : P ξ ^ ((a : ℂ)-1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (cut side)))
  rw [logCongr eq, logDeriv_const_mul _ _ factor,
    logDeriv_mul (f := fun z => P z ^ ((a : ℂ)-1)) ξ npow reg power.differentiableAt hol.deriv.differentiableAt,
    logPower hd (cut side), show logDeriv P ξ = logDeriv m ξ from
      logDeriv_const_mul _ _ (neg_ne_zero.mpr I_ne_zero)]

lemma analyticSlope (hol : AnalyticAt ℂ m ξ) : AnalyticAt ℂ (dslope m ξ) ξ := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hol.eventually_analyticAt
  have d : DifferentiableOn ℂ m (ball ξ r) :=
    fun _ hz => (sub hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (ball_mem_nhds ξ hr)).mpr d).analyticAt
    (ball_mem_nhds ξ hr)

lemma logSlope (zero : m ξ = 0) (hol : AnalyticAt ℂ (dslope m ξ) p)
    (nz : dslope m ξ p ≠ 0) (ne : p ≠ ξ) :
    logDeriv m p = 1 / (p - ξ) + logDeriv (dslope m ξ) p := by
  have eq : m = fun z => (z - ξ) * dslope m ξ z :=
    funext fun z => (sub_smul_dslope_of_zero zero z).symm
  calc
    logDeriv m p = logDeriv (fun z => (z - ξ) * dslope m ξ z) p :=
      congrArg (fun f => logDeriv f p) eq
    _ = _ := by
      rw [logDeriv_mul (f := fun z => z - ξ) p (sub_ne_zero.mpr ne) nz (by fun_prop) hol.differentiableAt,
        logDeriv_apply, ((hasDerivAt_id' p).sub_const ξ).deriv]

lemma analyticLog (hol : AnalyticAt ℂ m ξ) (nz : m ξ ≠ 0) :
    AnalyticAt ℂ (logDeriv m) ξ := hol.deriv.div hol nz

/-- After removing the term contributed by the angle, the logarithmic
derivative extends analytically. On an edge its regular part satisfies
the tangent condition. -/
lemma regularPart (form : AtVertex g p ξ a) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R ξ ∧ (a = 1 → (1 + ξ * R ξ).re = 0) ∧
      ∀ᶠ z in 𝓝[disc] ξ, logDeriv (deriv g) z = ((a : ℂ) - 1) / (z - ξ) + R z := by
  obtain ⟨unit, pos, u, nz, m, hol, zero, reg, chart⟩ := form
  have slope := analyticSlope hol
  have sn : dslope m ξ ξ ≠ 0 := by rwa [dslope_same]
  refine ⟨fun z => ((a : ℂ)-1) * logDeriv (dslope m ξ) z + logDeriv (deriv m) z,
    (analyticAt_const.mul (analyticLog slope sn)).add (analyticLog hol.deriv reg), ?_, ?_⟩
  · intro one
    simpa [one] using straightSide unit hol reg (chart.mono fun _ hz => hz.1)
  have ev : ∀ᶠ z in 𝓝 ξ, z ∈ disc → logDeriv (deriv g) z =
      ((a : ℂ)-1) / (z-ξ) + (((a : ℂ)-1) * logDeriv (dslope m ξ) z + logDeriv (deriv m) z) := by
    filter_upwards [hol.eventually_analyticAt, slope.eventually_analyticAt,
      slope.continuousAt.eventually_ne sn, hol.deriv.continuousAt.eventually_ne reg,
      eventually_eventually_nhds.mpr chart] with z az sz n1 n2 near hz
    have same : g =ᶠ[𝓝 z] sector p u a ∘ m := by
      filter_upwards [near, discOpen.eventually_mem hz] with t ht hd
      exact (ht.2 hd).2
    have ne : z ≠ ξ := fun eq => (show ‖z‖ < 1 from hz).ne ((congrArg norm eq).trans unit)
    rw [cornerLog pos nz az n2 (near.self_of_nhds.2 hz).1 same, logSlope zero sz n1 ne]
    ring
  exact eventually_nhdsWithin_iff.mpr ev

variable {F : ℂ → ℂ} {V : Finset ℂ} {angle : ℂ → ℝ}

def poles (V : Finset ℂ) (F : ℂ → ℂ) (angle : ℂ → ℝ) (z : ℂ) :=
  ∑ p ∈ V, ((angle p : ℂ) - 1) / (z - F p)

def residual (g : ℂ → ℂ) (V : Finset ℂ) (F : ℂ → ℂ) (angle : ℂ → ℝ) (z : ℂ) :=
  1 + z * (logDeriv (deriv g) z - poles V F angle z)

lemma polesAnalytic (away : ∀ p ∈ V, ξ ≠ F p) :
    AnalyticAt ℂ (poles V F angle) ξ := by
  apply Finset.analyticAt_fun_sum
  intro p hp
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (away p hp))

lemma unitPart {z w : ℂ} (a : ‖z‖ = 1) (b : ‖w‖ = 1) (ne : z ≠ w) :
    (z / (z - w)).re = 1/2 := by
  have norm (u : ℂ) (h : ‖u‖ = 1) : u * conj u = 1 := by
    rw [mul_conj', h]
    simp
  have nz := sub_ne_zero.mpr ne
  have cn : conj (z-w) ≠ 0 := (map_ne_zero _).mpr nz
  apply ofReal_injective
  rw [re_eq_add_conj]
  push_cast
  rw [map_div₀]
  have eq : z / (z-w) + conj z / conj (z-w) = 1 := by
    field_simp
    rw [map_sub]
    linear_combination norm z a - norm w b
  rw [eq]

lemma poleReal (unit : ‖ξ‖ = 1) (sizes : ∀ p ∈ V, ‖F p‖ = 1)
    (away : ∀ p ∈ V, ξ ≠ F p) :
    (ξ * poles V F angle ξ).re = ∑ p ∈ V, (angle p - 1) / 2 := by
  rw [poles, Finset.mul_sum, re_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show ξ * ((↑(angle p) - 1) / (ξ - F p)) =
    (↑(angle p - 1) : ℂ) * (ξ / (ξ - F p)) by push_cast; ring,
    mul_re, ofReal_re, ofReal_im, unitPart unit (sizes p hp) (away p hp)]
  ring

variable {U : Set ℂ}

/-- Cancel exactly one polar term at each corner. All remaining terms
are regular since distinct corners have distinct prevertices. -/
lemma boundaryLimit (poly : Polygonal U V angle)
    (bij : BijOn F (frontier U) (sphere 0 1))
    (charts : ∀ p ∈ frontier U, AtVertex g p (F p) (angle p)) (hp : p ∈ frontier U) :
    ∃ w, Tendsto (residual g V F angle) (𝓝[disc] (F p)) (𝓝 w) ∧
      (p ∉ V → w.re = -(∑ q ∈ V, (angle q - 1) / 2)) := by
  classical
  obtain ⟨R, hol, straight, near⟩ := regularPart (charts p hp)
  have away (q) (hq : q ∈ V) (ne : q ≠ p) : F p ≠ F q :=
    fun eq => ne (bij.injOn hp (poly.vertices hq) eq).symm
  have sizes (q) (hq : q ∈ V) := (charts q (poly.vertices hq)).1
  have diff : AnalyticAt ℂ (fun z => 1 + z * (R z - poles (V.erase p) F angle z)) (F p) :=
    analyticAt_const.add (analyticAt_id.mul (hol.sub (polesAnalytic fun q hq =>
      away q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)))
  refine ⟨1 + F p * (R (F p) - poles (V.erase p) F angle (F p)), ?_, ?_⟩
  · apply (diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [near] with z hz
    rw [residual, hz]
    by_cases mem : p ∈ V
    · unfold poles
      rw [← Finset.add_sum_erase V _ mem]
      ring
    rw [Finset.erase_eq_of_notMem mem, poly.edges p hp mem]
    simp
  intro mem
  rw [Finset.erase_eq_of_notMem mem, mul_sub, ← add_sub_assoc, sub_re,
    straight (poly.edges p hp mem), poleReal (charts p hp).1 sizes
      (fun q hq => away q hq fun eq => mem (eq ▸ hq)), zero_sub]

lemma regularInverse (bio : Biholomorphism g disc U) {z : ℂ} (hz : z ∈ disc) :
    deriv g z ≠ 0 := by
  obtain ⟨f, inv, d⟩ := bio.2.2
  exact (p035_l26 discOpen bio.2.1 d bio.1.mapsTo inv.1 hz).2.1

lemma interior (poly : Polygonal U V angle)
    (charts : ∀ p ∈ frontier U, AtVertex g p (F p) (angle p))
    (bio : Biholomorphism g disc U) {z : ℂ} (hz : z ∈ disc) :
    AnalyticAt ℂ (residual g V F angle) z := by
  have az := analytic discOpen bio.2.1 _ hz
  have away (p) (hp : p ∈ V) : z ≠ F p :=
    fun eq => (show ‖z‖ < 1 from hz).ne ((congrArg norm eq).trans (charts p (poly.vertices hp)).1)
  exact analyticAt_const.add (analyticAt_id.mul
    ((analyticLog az.deriv (regularInverse bio hz)).sub (polesAnalytic away)))

lemma circleFrontier : frontier disc = sphere (0 : ℂ) 1 := by
  rw [unitDisc, frontier_ball _ one_ne_zero]

lemma discConn : IsPreconnected disc := by
  rw [unitDisc]
  exact (convex_ball _ _).isPreconnected

lemma extreme (d : Holomorphic h disc) (c : ContinuousOn h (closure disc)) :
    ∃ w ∈ sphere (0 : ℂ) 1, ∀ z ∈ disc, (h z).re ≤ (h w).re := by
  have b : Bornology.IsBounded disc := by rw [unitDisc]; exact isBounded_ball
  have cont : DiffContOnCl ℂ (exp ∘ h) disc :=
    ⟨fun z hz => (d z hz).cexp.differentiableWithinAt, continuous_exp.comp_continuousOn c⟩
  obtain ⟨w, hw, best⟩ := corollary_3_3_7 b ⟨0, zeroDisc⟩ cont
  rw [circleFrontier] at hw
  refine ⟨w, hw, fun z hz => ?_⟩
  simpa only [Function.comp_apply, norm_exp, Real.exp_le_exp] using best z (subset_closure hz)

lemma constantReal (d : Holomorphic h disc) (c : ContinuousOn h (closure disc))
    (finite : ((re ∘ h) '' sphere (0 : ℂ) 1).Finite) : ∀ z ∈ disc, h z = h 0 := by
  have rank : 1 < Module.rank ℝ ℂ :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  have conn := (isPreconnected_sphere rank (0 : ℂ) 1).image (re ∘ h)
    (continuous_re.comp_continuousOn (c.mono (by rw [← circleFrontier]; exact frontier_subset_closure)))
  obtain ⟨w, hw, maxH⟩ := extreme d c
  obtain ⟨v, hv, minH⟩ := extreme (h := fun z => -h z) (fun z hz => (d z hz).neg) c.neg
  have same : (h w).re = (h v).re := by
    by_contra ne
    exact conn.infinite_of_nontrivial ⟨_, mem_image_of_mem _ hw, _, mem_image_of_mem _ hv, ne⟩ finite
  have realPart (z) (hz : z ∈ disc) : (h z).re = (h w).re := by
    refine le_antisymm (maxH z hz) ?_
    rw [same]
    simpa using minH z hz
  have atZero : IsLocalMax (norm ∘ exp ∘ h) 0 := by
    filter_upwards [discOpen.eventually_mem zeroDisc] with z hz
    simp only [Function.comp_apply, norm_exp, realPart z hz, realPart _ zeroDisc, le_refl]
  have value := theorem_3_3_6 discOpen discConn
    (f := exp ∘ h) (fun z hz => (d z hz).cexp.differentiableWithinAt) zeroDisc atZero
  exact fun z hz => JordanBoundary.sameBranch discConn (proposition_2_1_3 d)
    (continuousOn_const (c := h 0)) value zeroDisc rfl hz

/-- The residual extends continuously to the closed disc. Its real part
on the circle has only finitely many possible values, hence is constant.
Evaluation at the center now fixes the entire function on the disc. -/
lemma logarithmicFormula (poly : Polygonal U V angle)
    (bij : BijOn F (frontier U) (sphere 0 1))
    (charts : ∀ p ∈ frontier U, AtVertex g p (F p) (angle p))
    (bio : Biholomorphism g disc U) :
    EqOn (logDeriv (deriv g)) (poles V F angle) disc := by
  let h := residual g V F angle
  let H := extendFrom disc h
  have hol (z) (hz : z ∈ disc) : AnalyticAt ℂ h z := interior poly charts bio hz
  have d : Holomorphic h disc := fun z hz => (hol z hz).differentiableAt
  have ext : EqOn H h disc := fun z hz => extendFrom_extends (proposition_2_1_3 d) z hz
  have D : Holomorphic H disc := fun z hz =>
    (d z hz).congr_of_eventuallyEq ((discOpen.eventually_mem hz).mono fun _ hd => ext hd)
  have cont : ContinuousOn H (closure disc) := by
    apply continuousOn_extendFrom Subset.rfl
    intro z hz
    by_cases inner : z ∈ disc
    · exact ⟨_, (d z inner).continuousAt.continuousWithinAt.tendsto⟩
    have edge : z ∈ sphere (0 : ℂ) 1 := by
      rw [← circleFrontier, discOpen.frontier_eq]
      exact ⟨hz, inner⟩
    obtain ⟨p, hp, rfl⟩ := bij.surjOn edge
    obtain ⟨w, hw, _⟩ := boundaryLimit poly bij charts hp
    exact ⟨w, hw⟩
  have finite : ((re ∘ H) '' sphere (0 : ℂ) 1).Finite := by
    apply ((V.finite_toSet.image (re ∘ H ∘ F)).insert
      (-(∑ q ∈ V, (angle q - 1) / 2))).subset
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, rfl⟩ := bij.surjOn hz
    by_cases vertex : p ∈ V
    · exact .inr ⟨p, vertex, rfl⟩
    obtain ⟨w, hw, value⟩ := boundaryLimit poly bij charts hp
    have eq : H (F p) = w := extendFrom_eq (closeDisc (charts p hp).1) hw
    exact .inl ((congrArg re eq).trans (value vertex))
  have same := constantReal D cont finite
  have away (z) (hz : z ∈ disc) (ne : z ≠ 0) : logDeriv (deriv g) z = poles V F angle z := by
    have eq := same z hz
    rw [ext hz, ext zeroDisc] at eq
    simp only [h, residual, zero_mul, add_zero, add_eq_left, mul_eq_zero, ne, false_or,
      sub_eq_zero] at eq
    exact eq
  intro z hz
  by_cases zero : z = 0
  · subst z
    have diff := analyticLog (analytic discOpen bio.2.1 0 zeroDisc).deriv (regularInverse bio zeroDisc)
    have pole : AnalyticAt ℂ (poles V F angle) 0 := polesAnalytic fun q hq eq => by
      have size := (charts q (poly.vertices hq)).1
      simp [← eq] at size
    exact tendsto_nhds_unique_of_eventuallyEq
      (diff.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto
      pole.continuousAt.continuousWithinAt.tendsto (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (discOpen.mem_nhds zeroDisc), self_mem_nhdsWithin]
          with t ht ne
        exact away t ht ne)
  exact away z hz zero

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Polygon
