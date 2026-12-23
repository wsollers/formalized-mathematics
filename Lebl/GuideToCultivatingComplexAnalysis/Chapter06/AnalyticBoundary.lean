import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Riemann
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Reflection
import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Curves

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
namespace AnalyticBoundary
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter07
open scoped Topology ComplexConjugate
variable {U V : Set ℂ} {p : ℂ} {f g : ℂ → ℂ} {r : ℝ}

open scoped Classical in
def modulus (U : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  if z ∈ U then ‖f z‖ else 1

lemma inside {z : ℂ} (hz : z ∈ U) : modulus U f z = ‖f z‖ := by
  simp [modulus, hz]

lemma outside {z : ℂ} (hz : z ∉ U) : modulus U f z = 1 := by
  simp [modulus, hz]

/-- The inverse map takes each smaller closed disc to a compact subset
of the domain. Thus the modulus tends to one at every boundary point,
without presupposing a limit for the argument. -/
lemma continuousModulus (o : IsOpen U) (h : Biholomorphism f U disc) :
    Continuous (modulus U f) := by
  obtain ⟨g, hg, inverse⟩ := inverseBio h
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ U
  · exact (h.2.1 z hz).continuousAt.norm.congr
      ((o.eventually_mem hz).mono fun w hw => (inside hw).symm)
  change Tendsto _ _ _
  rw [outside hz, tendsto_order]
  constructor
  · intro a ha
    have sub : closedBall (0 : ℂ) a ⊆ disc := by
      intro w hw
      exact lt_of_le_of_lt (by simpa using mem_closedBall.mp hw) ha
    have compact := (isCompact_closedBall (0 : ℂ) a).image_of_continuousOn
      ((proposition_2_1_3 hg.2.1).mono sub)
    have away : z ∉ g '' closedBall 0 a := by
      rintro ⟨y, hy, rfl⟩
      exact hz (hg.1.mapsTo (sub hy))
    filter_upwards [compact.isClosed.isOpen_compl.eventually_mem away] with w hw
    by_cases member : w ∈ U
    · rw [inside member]
      exact lt_of_not_ge fun le => hw
        ⟨f w, mem_closedBall.mpr (by simpa using le), inverse.1 member⟩
    rwa [outside member]
  · intro a ha
    refine Eventually.of_forall fun w => ?_
    by_cases member : w ∈ U
    · rw [inside member]
      exact lt_trans (show ‖f w‖ < 1 from h.1.mapsTo member) ha
    rwa [outside member]

def upper (r : ℝ) : Set ℂ := ball 0 r ∩ {z | 0 < z.im}

lemma openUpper (r : ℝ) : IsOpen (upper r) :=
  isOpen_ball.inter (isOpen_lt continuous_const continuous_im)

lemma connectedUpper (r : ℝ) : IsPreconnected (upper r) :=
  ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_gt imLm.isLinear 0)).isPreconnected

/-- After reflecting the logarithm of the modulus, exponentiate a local
holomorphic lift. Its quotient with the original map has constant modulus
one, so a single unimodular constant restores the original values. -/
lemma restore {u : ℂ → ℝ} (pos : 0 < r) (d : Holomorphic f (upper r))
    (nz : ∀ z ∈ upper r, f z ≠ 0)
    (harm : Harmonic u (ball 0 r))
    (matchLog : ∀ z ∈ upper r, u z = Real.log ‖f z‖) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      ‖F z‖ = Real.exp (u z) ∧ (0 < z.im → F z = f z) := by
  obtain ⟨g, analyticG, liftG⟩ := localLift (harm 0 (mem_ball_self pos))
  obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.eventually_mem (mem_ball_self (x := (0 : ℂ)) pos)).and
      (analyticG.eventually_analyticAt.and liftG))
  have smaller : upper s ⊆ upper r := fun _ hz => ⟨(sub hz.1).1, hz.2⟩
  let quotient (z : ℂ) := f z / exp (g z)
  have diff : DifferentiableOn ℂ quotient (upper s) := fun z hz =>
    ((d z (smaller hz)).div ((sub hz.1).2.1.differentiableAt.cexp)
      (exp_ne_zero (g z))).differentiableWithinAt
  have normOne (z : ℂ) (hz : z ∈ upper s) : ‖quotient z‖ = 1 := by
    have realPart : (g z).re = u z := (sub hz.1).2.2
    unfold quotient
    rw [norm_div, norm_exp, realPart, matchLog z (smaller hz),
      Real.exp_log (norm_pos_iff.mpr (nz z (smaller hz))), div_self (norm_ne_zero_iff.mpr
        (nz z (smaller hz)))]
  let q : ℂ := (s/2 : ℝ) * I
  have inner : q ∈ upper s := by
    simp [q, upper, mem_ball, abs_of_pos hs, half_lt_self hs, half_pos hs]
  have maxHere : IsLocalMax (norm ∘ quotient) q :=
    ((openUpper s).eventually_mem inner).mono fun z hz =>
      (normOne z hz).le.trans (normOne q inner).ge
  have same := theorem_3_3_6 (openUpper s) (connectedUpper s) diff inner maxHere
  refine ⟨fun z => quotient q * exp (g z), analyticAt_const.mul analyticG.cexp, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hs] with z hz
  refine ⟨?_, fun sign => ?_⟩
  · rw [norm_mul, normOne q inner, one_mul, norm_exp, show (g z).re = u z from (sub hz).2.2]
  exact ((div_eq_iff (exp_ne_zero _)).mp (same z ⟨hz, sign⟩)).symm


/-- Reflect through the target circle after straightening the source.
Only the open upper half of the chart needs to be holomorphic. -/
lemma mirrorChart (o : IsOpen U) (h : Biholomorphism f U disc) {φ : ℂ → ℂ}
    (side : ∀ᶠ z in 𝓝 (0 : ℂ), (0 ≤ z.im → (φ z ∈ U ↔ 0 < z.im)) ∧
      (0 ≤ z.im → ContinuousAt φ z) ∧ (0 < z.im → DifferentiableAt ℂ φ z)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      (‖F z‖ < 1 ↔ 0 < z.im) ∧ (‖F z‖ = 1 ↔ z.im = 0) ∧
      (0 < z.im → F z = f (φ z)) := by
  let m := modulus U f ∘ φ
  have one : m 0 = 1 := outside (by simp [side.self_of_nhds.1 le_rfl])
  have large : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < m z :=
    ((continuousModulus o h).continuousAt.comp (side.self_of_nhds.2.1 le_rfl)).eventually
      (lt_mem_nhds (show 0 < m 0 from one.symm ▸ one_pos))
  obtain ⟨r, pos, good⟩ := Metric.mem_nhds_iff.mp
    (side.and large)
  have toDomain (z) (hz : z ∈ upper r) := ((good hz.1).1.1 (show 0 < z.im from hz.2).le).mpr hz.2
  have diff : Holomorphic (f ∘ φ) (upper r) :=
    fun z hz => (h.2.1 _ (toDomain z hz)).comp z ((good hz.1).1.2.2 hz.2)
  have nz : ∀ z ∈ upper r, (f ∘ φ) z ≠ 0 := by
    intro z hz
    have size : 0 < modulus U f (φ z) := (good hz.1).2
    rw [inside (toDomain z hz)] at size
    exact norm_pos_iff.mp size
  let u := Real.log ∘ m
  have cont : ContinuousOn u (ball 0 r ∩ {z | 0 ≤ z.im}) := by
    intro z hz
    exact (((continuousModulus o h).continuousAt.comp
      ((good hz.1).1.2.1 hz.2)).log (good hz.1).2.ne').continuousWithinAt
  have agrees (z) (hz : z ∈ upper r) : u z = Real.log ‖(f ∘ φ) z‖ :=
    congrArg Real.log (inside (toDomain z hz))
  have harm : Harmonic u (upper r) :=
    harmCongr (openUpper r) (proposition_7_1_7 (openUpper r) diff nz)
      (fun z hz => (agrees z hz).symm)
  have vanish (z : ℂ) (hz : z ∈ ball 0 r) (axis : z.im = 0) : u z = 0 := by
    have away : φ z ∉ U := by rw [(good hz).1.1 axis.ge, axis]; exact lt_irrefl _
    simp [u, m, outside away]
  obtain ⟨mirror, equal⟩ := theorem_7_3_3 isOpen_ball
    (fun z hz => by simpa [mem_ball] using hz) cont harm vanish
  obtain ⟨F, hol, trace⟩ := restore pos diff nz mirror (fun z hz =>
    (equal (show z ∈ ball 0 r ∩ {w | 0 ≤ w.im} from ⟨hz.1, (show 0 < z.im from hz.2).le⟩)).trans (agrees z hz))
  have negative (z) (hz : z ∈ upper r) : u z < 0 := by
    rw [agrees z hz]
    exact Real.log_neg (norm_pos_iff.mpr (nz z hz)) (h.1.mapsTo (toDomain z hz))
  refine ⟨F, hol, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) pos, trace] with z hz info
  refine ⟨?_, ?_, info.2⟩ <;> rw [info.1, OddMirror, p186_l18]
  · rw [Real.exp_lt_one_iff]
    rcases lt_trichotomy z.im 0 with lt | eq | gt
    · rw [if_neg lt.not_ge]
      have below := negative (conj z) ⟨by simpa [mem_ball] using hz, by simp [lt]⟩
      exact iff_of_false (by linarith) lt.not_gt
    · simp [eq, vanish z hz eq]
    rw [if_pos gt.le]
    exact iff_of_true (negative z ⟨hz, gt⟩) gt
  · rw [Real.exp_eq_one_iff]
    rcases lt_trichotomy z.im 0 with lt | eq | gt
    · rw [if_neg lt.not_ge]
      have below := negative (conj z) ⟨by simpa [mem_ball] using hz, by simp [lt]⟩
      exact iff_of_false (neg_ne_zero.mpr below.ne) lt.ne
    · simp [eq, vanish z hz eq]
    rw [if_pos gt.le]
    exact iff_of_false (negative z ⟨hz, gt⟩).ne gt.ne'

def ChartAt (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ φ : ℂ → ℂ, φ 0 = p ∧ AnalyticAt ℂ φ 0 ∧ deriv φ 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), φ w ∈ U ↔ 0 < w.im

lemma localExtension (o : IsOpen U) (h : Biholomorphism f U disc)
    (chart : ChartAt U p) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ ∀ᶠ z in 𝓝 p, z ∈ U → F z = f z := by
  obtain ⟨φ, rfl, analyticφ, regular, side⟩ := chart
  obtain ⟨F, hol, info⟩ := mirrorChart (φ := φ) o h ((side.and
    analyticφ.eventually_analyticAt).mono fun _ hz => ⟨fun _ => hz.1,
      fun _ => hz.2.continuousAt, fun _ => hz.2.differentiableAt⟩)
  have trace := info.mono fun _ hz => hz.2.2
  obtain ⟨r, pos, good⟩ := Metric.mem_nhds_iff.mp analyticφ.eventually_analyticAt
  obtain ⟨A, B, _, openB, zero, _, _, bij, ψ, inverse, derivative⟩ :=
    theorem_2_2_8 isOpen_ball (fun _ hz => (good hz).differentiableAt)
      (mem_ball_self pos) regular
  have image := bij.mapsTo zero
  have inv : ∀ᶠ z in 𝓝 (φ 0), φ (ψ z) = z :=
    (openB.eventually_mem image).mono fun _ hz => inverse.2 hz
  have origin : ψ (φ 0) = 0 := inverse.1 zero
  have analyticψ : AnalyticAt ℂ ψ (φ 0) :=
    analytic openB (fun z hz => (derivative z hz).differentiableAt) _ image
  refine ⟨F ∘ ψ, (show AnalyticAt ℂ F (ψ (φ 0)) by rwa [origin]).comp analyticψ, ?_⟩
  have limit : Tendsto ψ (𝓝 (φ 0)) (𝓝 0) := by
    simpa only [origin] using analyticψ.continuousAt.tendsto
  filter_upwards [inv, limit.eventually side, limit.eventually trace] with z back member agree hz
  exact (agree (member.mp (by rwa [back]))).trans (congrArg f back)

/-- Shrink all extension discs by a factor of three. When two smaller
discs meet, the larger original disc contains the other centre. The two
original discs thus intersect the domain in a nonempty open set, which
determines the analytic continuation throughout their convex overlap. -/
lemma glue (o : IsOpen U)
    (extend : ∀ p ∈ closure U, ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧
      ∀ᶠ z in 𝓝 p, z ∈ U → F z = f z) :
    ∃ V : Set ℂ, IsOpen V ∧ closure U ⊆ V ∧ ∃ F, Holomorphic F V ∧ EqOn F f U := by
  classical
  have localData (p : closure U) : ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ F (ball p.val r) ∧ ∀ z ∈ ball p.val r, z ∈ U → F z = f z := by
    obtain ⟨F, hol, onU⟩ := extend p p.property
    obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp (hol.eventually_analyticAt.and onU)
    exact ⟨r, F, pos, fun _ hz => (sub hz).1, fun _ hz => (sub hz).2⟩
  choose r F pos hol onU using localData
  let B (p : closure U) := ball p.val (r p / 3)
  let V := ⋃ p, B p
  have sub (p) : B p ⊆ ball p.val (r p) :=
    ball_subset_ball (by linarith [pos p])
  have agree (p q : closure U) (z : ℂ) (hp : z ∈ B p) (hq : z ∈ B q) : F p z = F q z := by
    let W := ball p.val (r p) ∩ ball q.val (r q)
    have openW : IsOpen W := isOpen_ball.inter isOpen_ball
    have common : ∃ x ∈ W, x ∈ closure U := by
      have near : dist p.val q.val < r p / 3 + r q / 3 := by
        refine (dist_triangle _ z _).trans_lt (add_lt_add ?_ (mem_ball.mp hq))
        rw [dist_comm]
        exact mem_ball.mp hp
      rcases le_total (r p) (r q) with h | h
      · exact ⟨p, ⟨mem_ball_self (pos _), mem_ball.mpr (by linarith [pos q])⟩, p.property⟩
      · refine ⟨q, ⟨mem_ball.mpr ?_, mem_ball_self (pos _)⟩, q.property⟩
        rw [dist_comm]
        linarith [pos p]
    obtain ⟨x, hx, closureX⟩ := common
    obtain ⟨y, hy, member⟩ := mem_closure_iff.mp closureX W openW hx
    have agreeNear : F p =ᶠ[𝓝 y] F q :=
      ((openW.eventually_mem hy).and (o.eventually_mem member)).mono fun w hw =>
        (onU p w hw.1.1 hw.2).trans (onU q w hw.1.2 hw.2).symm
    exact ((hol p).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hol q).mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        hy agreeNear ⟨sub p hp, sub q hq⟩
  have consistent (z) (hz : z ∈ V) : ∃ v, ∀ p, z ∈ B p → v = F p z := by
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    exact ⟨F p z, fun q hq => agree p q z hp hq⟩
  choose! G matchG using consistent
  have covers : closure U ⊆ V :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (div_pos (pos _) (by norm_num))⟩
  refine ⟨V, isOpen_iUnion fun _ => isOpen_ball, covers, G, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    exact (hol p z (sub p hp)).differentiableAt.congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hp).mono fun w hw => matchG w (mem_iUnion.mpr ⟨p, hw⟩) p hw)
  · intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp (covers (subset_closure hz))
    exact (matchG z (covers (subset_closure hz)) p hp).trans (onU p z (sub p hp) hz)

/-- In coordinates centred at the boundary point, with a free choice
of direction, the domain locally lies above a real analytic graph. -/
def GraphAt (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ (c : ℂ) (g : ℝ → ℝ), c ≠ 0 ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), p + c * z ∈ U ↔ g z.re < z.im

lemma complexify {g : ℝ → ℝ} (hol : AnalyticAt ℝ g 0) (zero : g 0 = 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ AnalyticAt ℂ F 0 ∧ deriv F 0 ≠ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, F t = t + (g t : ℂ) * I := by
  let curve (t : ℝ) := (t : ℂ) + (g t : ℂ) * I
  have smooth : AnalyticAt ℝ curve 0 :=
    (ofRealCLM.analyticAt 0).add (((ofRealCLM.analyticAt (g 0)).comp hol).mul
      (analyticAt_const (v := I)))
  obtain ⟨F, h, same⟩ := Chapter10.p221_l42.mp smooth
  have origin : F 0 = 0 := by simpa [curve, zero] using same.eq_of_nhds
  have realDeriv := h.differentiableAt.hasDerivAt.real_of_complex
  have coordinate : (fun x : ℝ => (F x).re) =ᶠ[𝓝 0] id := by
    filter_upwards [same] with x hx
    change F x = curve x at hx
    simp [hx, curve]
  have one := (realDeriv.congr_of_eventuallyEq coordinate.symm).unique (hasDerivAt_id _)
  rw [ofReal_zero] at h one
  refine ⟨F, origin, h, ?_, same⟩
  intro vanish
  simp [vanish] at one

lemma halfSigns {δ : ℂ → ℝ} (cont : ContinuousOn δ (ball 0 r))
    (axis : ∀ z ∈ ball 0 r, δ z = 0 ↔ z.im = 0)
    (above : ∃ z ∈ ball (0 : ℂ) r, 0 < δ z)
    (below : ∃ z ∈ ball (0 : ℂ) r, δ z < 0) :
    ∃ σ : ℂ, σ ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) r, 0 < δ (σ * z) ↔ 0 < z.im := by
  have parallel (x y : ℂ) (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r)
      (h : 0 < δ x) (k : δ y < 0) : ¬ (0 < x.im ↔ 0 < y.im) := by
    intro eq
    have nx : x.im ≠ 0 := (axis x hx).not.mp h.ne'
    have ny : y.im ≠ 0 := (axis y hy).not.mp k.ne
    by_cases right : 0 < x.im
    · obtain ⟨w, hw, zero⟩ := (connectedUpper r).intermediate_value
        (show y ∈ upper r from ⟨hy, eq.mp right⟩)
        (show x ∈ upper r from ⟨hx, right⟩) (cont.mono inter_subset_left)
        (show (0 : ℝ) ∈ Icc (δ y) (δ x) from ⟨k.le, h.le⟩)
      exact (show 0 < w.im from hw.2).ne' ((axis w hw.1).mp zero)
    have left : x.im < 0 := lt_of_le_of_ne (not_lt.mp right) nx
    have other : y.im < 0 := lt_of_le_of_ne (not_lt.mp (mt eq.mpr right)) ny
    let V := ball (0 : ℂ) r ∩ {z | z.im < 0}
    have connected : IsPreconnected V :=
      ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_lt imLm.isLinear 0)).isPreconnected
    obtain ⟨w, hw, zero⟩ := connected.intermediate_value
      (show y ∈ V from ⟨hy, other⟩) (show x ∈ V from ⟨hx, left⟩)
      (cont.mono inter_subset_left) (show (0 : ℝ) ∈ Icc (δ y) (δ x) from ⟨k.le, h.le⟩)
    exact (show w.im < 0 from hw.2).ne ((axis w hw.1).mp zero)
  obtain ⟨x, hx, high⟩ := above
  obtain ⟨y, hy, low⟩ := below
  have negSide := parallel x y hx hy high low
  by_cases plus : 0 < x.im
  · have minus : ¬ 0 < y.im := fun h => negSide (iff_of_true plus h)
    refine ⟨1, one_ne_zero, fun z hz => ?_⟩
    rw [one_mul]
    constructor
    · intro good
      by_contra bad
      exact parallel z y hz hy good low (iff_of_false bad minus)
    intro good
    by_contra bad
    have strict := lt_of_le_of_ne (not_lt.mp bad) ((axis z hz).not.mpr good.ne')
    exact parallel x z hx hz high strict (iff_of_true plus good)
  have minus : 0 < y.im := by
    by_contra h
    exact negSide (iff_of_false plus h)
  refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun z hz => ?_⟩
  rw [neg_one_mul]
  have member : -z ∈ ball (0 : ℂ) r := by simpa [mem_ball] using hz
  constructor
  · intro good
    have sign : ¬ 0 < (-z).im := fun h => parallel _ _ member hy good low (iff_of_true h minus)
    have ne := (axis _ member).not.mp good.ne'
    simpa using lt_of_le_of_ne (not_lt.mp sign) ne
  intro good
  by_contra bad
  have left : (-z).im < 0 := by simpa using good
  have strict := lt_of_le_of_ne (not_lt.mp bad) ((axis _ member).not.mpr left.ne)
  exact parallel _ _ hx member high strict (iff_of_false plus left.not_gt)

/-- Complexify the graph parametrization. Local injectivity shows that the
preimage of the graph is exactly the real axis. Each half-disc is connected
and openness supplies both signs, so reversing the parameter if necessary
puts the domain on the upper side. -/
lemma straighten (graph : GraphAt U p) : ChartAt U p := by
  obtain ⟨c, height, scale, hol, zero, region⟩ := graph
  obtain ⟨F, origin, smooth, regular, trace⟩ := complexify hol zero
  have strict := smooth.hasStrictDerivAt
  let G := strict.localInverse F _ _ regular
  have left : ∀ᶠ z in 𝓝 (0 : ℂ), G (F z) = z := strict.eventually_left_inverse regular
  have coord : Tendsto (fun z => (F z).re) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply, origin, zero_re] using! (continuous_re.continuousAt.comp smooth.continuousAt).tendsto
  have realLeft : ∀ᶠ x : ℝ in 𝓝 0, G (F x) = x :=
    (show Tendsto ofReal (𝓝 0) (𝓝 0) by simpa using (continuous_ofReal.tendsto 0)).eventually left
  have inChart : ∀ᶠ z in 𝓝 (0 : ℂ),
      p + c * F z ∈ U ↔ height (F z).re < (F z).im :=
    (show Tendsto F (𝓝 0) (𝓝 0) by simpa [origin] using smooth.continuousAt.tendsto).eventually region
  let δ (z : ℂ) := (F z).im - height (F z).re
  have axis : ∀ᶠ z in 𝓝 (0 : ℂ), δ z = 0 ↔ z.im = 0 := by
    filter_upwards [left, coord.eventually trace, coord.eventually realLeft,
      (continuous_re.tendsto (0 : ℂ)).eventually trace] with z inv graphPoint realInv onAxis
    constructor
    · intro eq
      have point : F ((F z).re) = F z := by
        rw [graphPoint, ← sub_eq_zero.mp (show (F z).im - height (F z).re = 0 from eq)]
        exact re_add_im _
      rw [point, inv] at realInv
      exact (congrArg im realInv).trans (ofReal_im _)
    · intro eq
      have real : (z.re : ℂ) = z := by apply Complex.ext <;> simp [eq]
      rw [real] at onAxis
      simp [δ, onAxis, eq]
  obtain ⟨r, pos, enough⟩ := Metric.mem_nhds_iff.mp
    (axis.and (inChart.and (smooth.eventually_analyticAt.and
      (coord.eventually hol.eventually_analyticAt))))
  have cont : ContinuousOn δ (ball 0 r) := by
    intro z hz
    have d := (enough hz).2.2.1.continuousAt
    have heightPart : ContinuousAt (fun w => height (F w).re) z :=
      ((enough hz).2.2.2.continuousAt.comp (continuous_re.continuousAt (x := F z))).comp d
    exact ((continuous_im.continuousAt.comp d).sub heightPart).continuousWithinAt
  have image : F '' ball 0 r ∈ 𝓝 (0 : ℂ) := by
    have e := strict.map_nhds_eq regular
    rw [origin] at e
    rw [← e]
    exact image_mem_map (ball_mem_nhds _ pos)
  obtain ⟨s, a, near⟩ := Metric.mem_nhds_iff.mp image
  let w := (s/2 : ℝ) * I
  have small : w ∈ ball (0 : ℂ) s := by
    simp [w, mem_ball, abs_of_pos a, half_lt_self a]
  obtain ⟨x, hx, up⟩ := near small
  obtain ⟨y, hy, down⟩ := near (show -w ∈ ball (0 : ℂ) s by simpa [mem_ball] using small)
  have high : 0 < δ x := by simp [δ, up, w, zero, half_pos a]
  have low : δ y < 0 := by simp [δ, down, w, zero, half_pos a]
  obtain ⟨σ, nz, signs⟩ := halfSigns cont (fun _ hz => (enough hz).1)
    ⟨x, hx, high⟩ ⟨y, hy, low⟩
  have multiply : AnalyticAt ℂ (fun z => σ * z) 0 := analyticAt_const.mul analyticAt_id
  have outer : AnalyticAt ℂ F (σ * 0) := by rwa [mul_zero]
  refine ⟨fun z => p + c * F (σ * z), by simp [origin],
    analyticAt_const.add (analyticAt_const.mul (outer.comp multiply)), ?_, ?_⟩
  · have derivative := (((outer.differentiableAt.hasDerivAt.comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_mul σ)).const_mul c).const_add p).deriv
    exact derivative.trans_ne (show c * (deriv F (σ * 0) * (σ * 1)) ≠ 0 by
      simp [scale, nz, regular])
  · have limit : Tendsto (fun z => σ * z) (𝓝 0) (𝓝 0) := by
      simpa using multiply.continuousAt.tendsto
    filter_upwards [ball_mem_nhds (0 : ℂ) pos, limit.eventually inChart] with z hz member
    exact member.trans (sub_pos.symm.trans (signs z hz))

end AnalyticBoundary

open AnalyticBoundary Chapter02 Set

theorem remark_6_3_3_analytic {U : Set ℂ} {f : ℂ → ℂ} (o : IsOpen U)
    (h : Biholomorphism f U disc) (graphs : ∀ p ∈ frontier U, GraphAt U p) :
    ∃ V : Set ℂ, IsOpen V ∧ closure U ⊆ V ∧ ∃ F, Holomorphic F V ∧ EqOn F f U := by
  apply glue o
  intro p hp
  by_cases inside : p ∈ U
  · exact ⟨f, Chapter05.analytic o h.2.1 _ inside, Filter.Eventually.of_forall fun _ _ => rfl⟩
  exact localExtension o h (straighten (graphs p (by rw [o.frontier_eq]; exact ⟨hp, inside⟩)))

abbrev ExtendPastAnalyticGraphs := @remark_6_3_3_analytic

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
