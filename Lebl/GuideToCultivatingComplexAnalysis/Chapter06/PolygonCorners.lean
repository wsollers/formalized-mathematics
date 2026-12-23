import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.JordanBoundary
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.AnalyticBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Polygon
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter07
open scoped Topology ComplexConjugate Real
variable {U : Set ℂ} {p q u ξ : ℂ} {f g F h m : ℂ → ℂ} {r a : ℝ}


/-- A map satisfying the Schwarz estimate cannot have zero derivative
where its continuous extension reaches the circle at 1. -/
lemma endSlope (endpt : ‖h 1‖ = 1) (bound : ∀ z ∈ disc, ‖h z‖ ≤ ‖z‖)
    (flat : HasDerivAt h 0 1) : False := by
  obtain ⟨δ, pos, small⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp flat).bound (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨t, ht, tiny⟩ := exists_between (lt_min pos one_pos)
  have lt : t < 1 := tiny.trans_le (min_le_right ..)
  have dist : -(t : ℂ) ∈ ball (0 : ℂ) δ := by
    simpa [mem_ball, abs_of_pos ht] using tiny.trans_le (min_le_left ..)
  have norm : ‖(1 : ℂ) + -↑t‖ = 1-t := by
    rw [← sub_eq_add_neg, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr lt)]
  have estimate : ‖h (1 + -↑t) - h 1‖ ≤ 1/2 * t := by
    simpa [abs_of_pos ht] using small dist
  have inner : 1 + -(t : ℂ) ∈ disc := norm.trans_lt (sub_lt_self _ ht)
  linarith [bound _ inner, norm_sub_norm_le (h 1) (h (1 + -↑t)),
    norm_sub_rev (h 1) (h (1 + -↑t))]

/-- Insert a disc tangent at zero and shift the image of its center
to zero. Schwarz's lemma forces transversality at the point of contact. -/
lemma transverse (hol : AnalyticAt ℂ h 0) (value : ‖h 0‖ = 1)
    (map : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < t.im → h t ∈ disc) : deriv h 0 ≠ 0 := by
  intro flat
  obtain ⟨s, hs, good⟩ := Metric.mem_nhds_iff.mp (hol.eventually_analyticAt.and map)
  let c := (↑(s / 3 : ℝ) : ℂ) * I
  let T := fun z : ℂ => c * (1 - z)
  have image (z : ℂ) (hz : z ∈ disc) : T z ∈ ball 0 s ∧ 0 < (T z).im := by
    have size : ‖z‖ < 1 := hz
    constructor
    · rw [mem_ball, dist_zero_right, show T z = c * (1-z) from rfl, norm_mul]
      have nc : ‖c‖ = s/3 := by simp [c, abs_of_pos hs]
      rw [nc]
      have b := norm_sub_le (1 : ℂ) z
      rw [norm_one] at b
      nlinarith
    · have : z.re < 1 := (re_le_norm z).trans_lt size
      simpa [T, c, mul_im, mul_re] using
        mul_pos (show 0 < s/3 by positivity) (sub_pos.mpr this)
  have hz (z : ℂ) (d : z ∈ disc) := (good (image z d).1).2 (image z d).2
  have center := hz 0 zeroDisc
  let H := Shift (h (T 0)) ∘ h ∘ T
  have atEnd : T 1 = 0 := by simp [T]
  have edge : ‖H 1‖ = 1 := by
    simpa [H, atEnd, mem_sphere] using
      shiftSphere center (show h 0 ∈ sphere (0 : ℂ) 1 by simpa [mem_sphere])
  have D : Holomorphic H disc := by
    intro z d
    exact (shiftD center (show ‖h (T z)‖ ≤ 1 from (show ‖h (T z)‖ < 1 from hz z d).le)).differentiableAt.comp z
      (((good (image z d).1).1.differentiableAt).comp z (by unfold T; fun_prop))
  have zero : H 0 = 0 := (exercise_3_5_4_i center).1
  have estimate := (lemma_3_5_1 D (fun z d => shiftMaps center (hz z d)) zero).1
  apply endSlope edge estimate
  have hd : HasDerivAt h 0 (T 1) := by
    rw [atEnd]
    simpa only [flat] using hol.differentiableAt.hasDerivAt
  have td : DifferentiableAt ℂ T 1 := by unfold T; fun_prop
  have sd := shiftD center (show ‖h (T 1)‖ ≤ 1 by rw [atEnd, value])
  simpa [H] using sd.comp 1 (hd.comp 1 td.hasDerivAt)

/-- A sector of interior angle aπ in coordinates centered at a vertex p.
The principal power is taken on the right half-plane. -/
def sector (p u : ℂ) (a : ℝ) (t : ℂ) := p + u * ((-I*t) ^ (a : ℂ))

lemma center (pos : 0 < a) : sector p u a 0 = p := by
  simp [sector, zero_cpow (ofReal_ne_zero.mpr pos.ne')]

lemma continuousSector (pos : 0 < a) {t : ℂ} (ht : 0 ≤ t.im) :
    ContinuousAt (sector p u a) t := by
  have pow := continuousAt_cpow_const_of_re_pos (z := -I*t) (w := (a : ℂ))
    (.inl (by simpa using ht)) (by simpa using pos)
  exact continuousAt_const.add (continuousAt_const.mul (pow.comp
    (show ContinuousAt (fun t => -I*t) t by fun_prop)))

lemma cut {t : ℂ} (ht : 0 < t.im) : -I*t ∈ slitPlane :=
  .inl (by simpa using ht)

lemma sectorDerivative {t : ℂ} (ht : 0 < t.im) :
    HasDerivAt (sector p u a)
      (u * ((a : ℂ) * (-I*t) ^ ((a : ℂ)-1) * -I)) t :=
  (((((hasDerivAt_id' t).const_mul (-I)).cpow_const (c := (a : ℂ)) (cut ht)).const_mul u).const_add p
    |>.congr_deriv (by ring))

/-- The closed curve consists locally of two rays bounding the indicated
interior sector. An ordinary point of an edge has a = 1. -/
def Corner (U : Set ℂ) (p : ℂ) (a : ℝ) : Prop :=
  0 < a ∧ a < 2 ∧ ∃ u : ℂ, u ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
    0 ≤ t.im → (sector p u a t ∈ U ↔ 0 < t.im)

structure Polygonal (U : Set ℂ) (V : Finset ℂ) (angle : ℂ → ℝ) : Prop where
  bounded : Bornology.IsBounded U
  simple : JordanBoundary.JordanCurve (frontier U)
  vertices : (V : Set ℂ) ⊆ frontier U
  angles : ∀ p ∈ frontier U, Corner U p (angle p)
  edges : ∀ p ∈ frontier U, p ∉ V → angle p = 1

/-- Local form of the inverse at the prevertex ξ. The coordinate m
straightens the circle and vanishes simply. -/
def AtVertex (g : ℂ → ℂ) (p ξ : ℂ) (a : ℝ) : Prop :=
  ‖ξ‖ = 1 ∧ 0 < a ∧ ∃ u : ℂ, u ≠ 0 ∧ ∃ m : ℂ → ℂ, AnalyticAt ℂ m ξ ∧ m ξ = 0 ∧
    deriv m ξ ≠ 0 ∧ ∀ᶠ z in 𝓝 ξ, (‖z‖ = 1 → (m z).im = 0) ∧
      (z ∈ disc → 0 < (m z).im ∧ g z = sector p u a (m z))

lemma chartValue (pos : 0 < a) (hol : AnalyticAt ℂ h 0)
    (hp : p ∈ frontier U) (cont : ContinuousOn F (closure U)) (agree : EqOn F f U)
    (values : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < t.im →
      sector p u a t ∈ U ∧ h t = f (sector p u a t)) : h 0 = F p := by
  let path := fun t : ℝ => (t : ℂ) * I
  have approach : Tendsto path (𝓝[>] 0) (𝓝 0) := by
    simpa [path] using (show Continuous path by unfold path; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), sector p u a (path t) ∈ U ∧
      h (path t) = f (sector p u a (path t)) := by
    filter_upwards [approach.eventually values, self_mem_nhdsWithin] with t v ht
    exact v (by simpa [path] using (show 0 < t from ht))
  have lim : Tendsto (sector p u a ∘ path) (𝓝[>] 0) (𝓝[closure U] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ev.mono fun _ h => subset_closure h.1⟩
    simpa only [center pos] using (continuousSector (p := p) (u := u) pos
      (t := 0) le_rfl).tendsto.comp approach
  exact tendsto_nhds_unique_of_eventuallyEq (hol.continuousAt.tendsto.comp approach)
    ((cont p hp.1).tendsto.comp lim) (ev.mono fun t info => info.2.trans (agree info.1).symm)

lemma atVertex (o : IsOpen U) (bio : Biholomorphism f U disc) (inv : InvOn g f U disc)
    (hp : p ∈ frontier U) (cont : ContinuousOn F (closure U)) (agree : EqOn F f U)
    (angle : Corner U p a) : AtVertex g p (F p) a := by
  obtain ⟨pos, _, u, nz, side⟩ := angle
  obtain ⟨h, hol, info⟩ := AnalyticBoundary.mirrorChart (φ := sector p u a) o bio
    (side.mono fun _ s => ⟨s, continuousSector pos,
      fun ht => (sectorDerivative ht).differentiableAt⟩)
  have value := chartValue (u := u) pos hol hp cont agree ((side.and info).mono
    fun _ hz ht => ⟨(hz.1 ht.le).mpr ht, hz.2.2.2 ht⟩)
  rw [← value]
  have size := info.self_of_nhds.2.1.mpr (show (0 : ℂ).im = 0 from rfl)
  have regular := transverse hol size (info.mono fun _ hz => hz.1.mpr)
  obtain ⟨r, hr, small⟩ := Metric.mem_nhds_iff.mp hol.eventually_analyticAt
  obtain ⟨A, B, _, openB, zero, _, _, bij, m, inverse, d⟩ := theorem_2_2_8 isOpen_ball
    (fun _ hz => (small hz).differentiableAt) (mem_ball_self hr) regular
  have image := bij.mapsTo zero
  have origin := inverse.1 zero
  have analyticM : AnalyticAt ℂ m (h 0) :=
    analytic openB (fun z hz => (d z hz).differentiableAt) _ image
  have limit : Tendsto m (𝓝 (h 0)) (𝓝 0) := by
    simpa only [origin] using analyticM.continuousAt.tendsto
  refine ⟨size, pos, u, nz, m, analyticM, origin, ?_, ?_⟩
  · rw [(d _ image).deriv, origin]
    exact div_ne_zero one_ne_zero regular
  filter_upwards [limit.eventually info, limit.eventually side, openB.eventually_mem image]
    with z i s hz
  rw [inverse.2 hz] at i
  refine ⟨i.2.1.mp, fun inside => ?_⟩
  have ht := i.1.mp inside
  have eq : z = f (sector p u a (m z)) := i.2.2 ht
  exact ⟨ht, (congrArg g eq).trans (inv.1 ((s ht.le).mpr ht))⟩

lemma closeDisc (unit : ‖ξ‖ = 1) : ξ ∈ closure disc := by
  rw [unitDisc, closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, unit]

lemma AtVertex.limit (form : AtVertex g p ξ a) : Tendsto g (𝓝[disc] ξ) (𝓝 p) := by
  obtain ⟨_, pos, u, _, m, hol, zero, _, eq⟩ := form
  have c := continuousSector (p := p) (u := u) (t := m ξ) pos (by simp [zero])
  have t := (c.comp hol.continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s := disc))
  rw [Function.comp_apply, zero, center pos] at t
  apply t.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds eq, self_mem_nhdsWithin] with z hz hd
  exact (hz.2 hd).2.symm

/-- The inverse limits distinguish prevertices. Compactness of the polygon
gives the converse, so every point of the circle has exactly one label. -/
lemma boundaryBijection {angle : ℂ → ℝ} (o : IsOpen U) (b : Bornology.IsBounded U)
    (bio : Biholomorphism f U disc) (cont : ContinuousOn F (closure U)) (agree : EqOn F f U)
    (charts : ∀ p ∈ frontier U, AtVertex g p (F p) (angle p)) :
    BijOn F (frontier U) (sphere 0 1) := by
  refine ⟨fun p hp => by simpa [mem_sphere] using (charts p hp).1, ?_, ?_⟩
  · intro p hp q hq eq
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (closeDisc (charts p hp).1)
    have other := (charts q hq).limit
    rw [← eq] at other
    exact tendsto_nhds_unique (charts p hp).limit other
  intro z hz
  have size : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have sub : disc ⊆ F '' closure U := by
    intro t ht
    obtain ⟨w, hw, we⟩ := bio.1.surjOn ht
    exact ⟨w, subset_closure hw, (agree hw).trans we⟩
  obtain ⟨w, hw, we⟩ := closure_minimal sub
    (b.isCompact_closure.image_of_continuousOn cont).isClosed (closeDisc size)
  refine ⟨w, ?_, we⟩
  rw [o.frontier_eq]
  refine ⟨hw, fun inner => ?_⟩
  have lt : ‖f w‖ < 1 := bio.1.mapsTo inner
  rw [← agree inner, we, size] at lt
  exact lt_irrefl _ lt

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Polygon
