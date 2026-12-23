import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.PolygonLogarithm
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Topology

noncomputable section

namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Polygon
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter07
open scoped Topology ComplexConjugate Real
variable {U : Set ℂ} {p ξ : ℂ} {f g F : ℂ → ℂ} {V : Finset ℂ} {angle : ℂ → ℝ}

/-- In a separation of the complement one side misses the whole
boundary. That side would be clopen in the ambient space. -/
lemma complementary {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {S K : Set X}
    (o : IsOpen S) (present : S.Nonempty) (conn : IsPreconnected K)
    (part : K ⊆ Sᶜ) (wrap : frontier S ⊆ K) : IsPreconnected Sᶜ := by
  intro A B oa ob cover left right
  by_contra none
  have force {V W : Set X} (v : IsOpen V) (w : IsOpen W) (hit : (Sᶜ ∩ V).Nonempty)
      (union : Sᶜ ⊆ V ∪ W) (disj : ¬(Sᶜ ∩ (V ∩ W)).Nonempty) : (K ∩ V).Nonempty := by
    by_contra miss
    have closed : Sᶜ ∩ V = Sᶜ ∩ Wᶜ := by
      ext z
      exact ⟨fun h => ⟨h.1, fun k => disj ⟨z, h.1, h.2, k⟩⟩,
        fun h => ⟨h.1, (union h.1).resolve_right h.2⟩⟩
    have opened : Sᶜ ∩ V = (closure S)ᶜ ∩ V := by
      ext z
      exact ⟨fun h => ⟨fun k => miss ⟨z, wrap ⟨k, fun i => h.1 (interior_subset i)⟩, h.2⟩, h.2⟩,
        fun h => ⟨fun k => h.1 (subset_closure k), h.2⟩⟩
    have clopen : IsClopen (Sᶜ ∩ V) :=
      ⟨by rw [closed]; exact o.isClosed_compl.inter w.isClosed_compl,
       by rw [opened]; exact isClosed_closure.isOpen_compl.inter v⟩
    obtain ⟨x, hx⟩ := present
    exact (show x ∈ Sᶜ ∩ V by rw [clopen.eq_univ hit]; trivial).1 hx
  have l := force oa ob left cover none
  have r := force ob oa right (by rw [union_comm]; exact cover) (by rwa [inter_comm B A])
  obtain ⟨z, hz, both⟩ := conn A B oa ob (part.trans cover) l r
  exact none ⟨z, part hz, both⟩

lemma simplyConnected (poly : Polygonal U V angle) (o : PlaneDomain U) : Simply U := by
  have connected : IsPreconnected (frontier U) := by
    obtain ⟨γ, cont, _, _, trace⟩ := poly.simple
    rw [← trace]
    exact isPreconnected_range cont
  have image := connected.image finPt OnePoint.continuous_coe.continuousOn
  have openImage : IsOpen (finPt '' U) := OnePoint.isOpenMap_coe _ o.1
  apply proposition_4_3_7 o
  refine ⟨⟨_, OnePoint.infty_notMem_image_coe⟩,
    complementary openImage (o.2.nonempty.image _) image ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have outside : x ∉ U := fun h => hx.2 (mem_interior_iff_mem_nhds.mpr (o.1.mem_nhds h))
    simpa [finPt] using outside
  · intro z hz
    have sub : closure (finPt '' U) ⊆ finPt '' closure U := closure_minimal
      (image_mono subset_closure) (poly.bounded.isCompact_closure.image OnePoint.continuous_coe).isClosed
    obtain ⟨x, hx, rfl⟩ := sub hz.1
    exact ⟨x, ⟨hx, fun inside => hz.2 (mem_interior_iff_mem_nhds.mpr
      (openImage.mem_nhds (mem_image_of_mem _ (interior_subset inside))))⟩, rfl⟩

def factor (ξ : ℂ) (a : ℝ) (z : ℂ) := (1 - z/ξ) ^ ((a : ℂ) - 1)

def integrand (V : Finset ℂ) (F : ℂ → ℂ) (angle : ℂ → ℝ) (z : ℂ) :=
  ∏ p ∈ V, factor (F p) (angle p) z

lemma factorLog {z : ℂ} (hz : z ∈ disc) (unit : ‖ξ‖ = 1) (a : ℝ) :
    factor ξ a z ≠ 0 ∧ DifferentiableAt ℂ (factor ξ a) z ∧
      logDeriv (factor ξ a) z = ((a : ℂ)-1) / (z-ξ) := by
  have slit : 1 - z/ξ ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    rwa [norm_neg, norm_div, unit, div_one]
  have nz : ξ ≠ 0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have d : HasDerivAt (fun z => 1-z/ξ) (-(1/ξ)) z :=
    ((hasDerivAt_id' z).div_const ξ).const_sub _
  refine ⟨cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero slit)),
    (d.cpow_const slit).differentiableAt, ?_⟩
  unfold factor
  rw [logPower d.differentiableAt slit, logDeriv_apply, d.deriv]
  have ne : z - ξ ≠ 0 := sub_ne_zero.mpr fun eq =>
    (show ‖z‖ < 1 from hz).ne ((congrArg norm eq).trans unit)
  rw [show 1 - z / ξ = -(z - ξ) / ξ by field_simp; ring]
  field_simp

lemma integrandData (sizes : ∀ p ∈ V, ‖F p‖ = 1) {z : ℂ} (hz : z ∈ disc) :
    integrand V F angle z ≠ 0 ∧ DifferentiableAt ℂ (integrand V F angle) z ∧
      logDeriv (integrand V F angle) z = poles V F angle z := by
  have data := fun p hp => factorLog hz (sizes p hp) (angle p)
  have nz := fun p hp => (data p hp).1
  have diff := fun p hp => (data p hp).2.1
  refine ⟨Finset.prod_ne_zero_iff.mpr nz, DifferentiableAt.fun_finsetProd diff, ?_⟩
  unfold integrand poles
  rw [logDeriv_prod (f := fun p => factor (F p) (angle p)) nz diff]
  exact Finset.sum_congr rfl fun p hp => (data p hp).2.2

/-- The disc form of the Schwarz–Christoffel integral, taken on the
straight segment from zero. All the powers use the principal branch. -/
def formula (V : Finset ℂ) (F : ℂ → ℂ) (angle : ℂ → ℝ) (p c z : ℂ) :=
  p + c * ∫ t : ℝ in (0 : ℝ)..1, integrand V F angle (↑t * z) * z

lemma primitive (poly : Polygonal U V angle)
    (bij : BijOn F (frontier U) (sphere 0 1))
    (charts : ∀ p ∈ frontier U, AtVertex g p (F p) (angle p))
    (bio : Biholomorphism g disc U) :
    ∃ c : ℂ, c ≠ 0 ∧ EqOn g (formula V F angle (g 0) c) disc := by
  have sizes (p) (hp : p ∈ V) := (charts p (poly.vertices hp)).1
  have data := fun z hz => integrandData (angle := angle) sizes (z := z) hz
  have diff : DifferentiableOn ℂ (deriv g) disc :=
    fun z hz => (analytic discOpen bio.2.1 _ hz).deriv.differentiableAt.differentiableWithinAt
  obtain ⟨c, nz, eq⟩ := (logDeriv_eqOn_iff diff
    (show DifferentiableOn ℂ (integrand V F angle) disc from
      fun z hz => (data z hz).2.1.differentiableWithinAt) discOpen discConn
    (fun z hz => (data z hz).1) (fun z hz => regularInverse bio hz)).mp
      ((logarithmicFormula poly bij charts bio).trans fun z hz => (data z hz).2.2.symm)
  refine ⟨c, nz, ?_⟩
  intro z hz
  let path := fun t : ℝ => (t : ℂ) * z
  have along (t) (ht : t ∈ uIcc (0 : ℝ) 1) : path t ∈ disc := by
    rw [uIcc_of_le zero_le_one] at ht
    change ‖(t : ℂ) * z‖ < 1
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
  have d (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (g ∘ path) (c * (integrand V F angle (path t) * z)) t := by
    have der := ((bio.2.1 _ (along t ht)).hasDerivAt.comp (↑t : ℂ)
      ((hasDerivAt_id' (↑t : ℂ)).mul_const z)).comp_ofReal
    have value : deriv g (path t) = c * integrand V F angle (path t) := eq (along t ht)
    rw [value, one_mul, mul_assoc] at der
    exact der
  have cont : ContinuousOn (fun t => c * (integrand V F angle (path t) * z)) (uIcc 0 1) :=
    continuousOn_const.mul (((show ContinuousOn (integrand V F angle) disc from fun z hz =>
      (data z hz).2.1.continuousAt.continuousWithinAt).comp
        (show Continuous path by unfold path; fun_prop).continuousOn along).mul continuousOn_const)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt d cont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at ftc
  simpa [formula, path] using (show g (path 1) = g (path 0) +
    c * ∫ t : ℝ in (0 : ℝ)..1, integrand V F angle (path t) * z by
    rw [ftc]; simp)


end Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Polygon

namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Chapter01 Chapter02 Chapter03 Chapter04 Polygon Set Metric

/-- Remark 6.3.2. The inverse of a Riemann map of a polygon is a
Schwarz–Christoffel integral with its prevertices on the unit circle. -/
theorem remark_6_3_2 {U : Set ℂ} {p : ℂ} {V : Finset ℂ} {angle : ℂ → ℝ}
    (domain : PlaneDomain U) (poly : Polygonal U V angle) (hp : p ∈ U) :
    ∃ f F : ℂ → ℂ, RiemannMap U p f ∧ ContinuousOn F (closure U) ∧ EqOn F f U ∧
      BijOn F (frontier U) (sphere 0 1) ∧ ∃ c : ℂ, c ≠ 0 ∧
      Biholomorphism (formula V F angle p c) disc U ∧ InvOn (formula V F angle p c) f U disc := by
  have proper : U ≠ univ := by
    intro eq
    obtain ⟨γ, _, _, _, trace⟩ := poly.simple
    rw [eq, frontier_univ] at trace
    exact (range_nonempty γ).ne_empty trace
  obtain ⟨f, riemann, _⟩ := theorem_6_3_1 (simplyConnected poly domain) proper hp
  obtain ⟨F, cont, agree⟩ := remark_6_3_3_jordan domain.1 poly.simple riemann.1
  obtain ⟨g, bio, inv⟩ := inverseBio riemann.1
  have charts (q) (hq : q ∈ frontier U) :=
    atVertex domain.1 riemann.1 inv hq cont agree (poly.angles q hq)
  have bij := boundaryBijection domain.1 poly.bounded riemann.1 cont agree charts
  obtain ⟨c, nz, same⟩ := primitive poly bij charts bio
  have center : g 0 = p := by rw [← riemann.2.1]; exact inv.1 hp
  rw [center] at same
  have inverse : InvOn (formula V F angle p c) f U disc :=
    ⟨fun z hz => (same (riemann.1.1.mapsTo hz)).symm.trans (inv.1 hz),
      fun z hz => (congrArg f (same hz).symm).trans (inv.2 hz)⟩
  refine ⟨f, F, riemann, cont, agree, bij, c, nz, ⟨?_, ?_, f, inverse.symm, riemann.1.2.1⟩, inverse⟩
  · exact ⟨fun z hz => same hz ▸ bio.1.mapsTo hz, inverse.2.injOn,
      inverse.1.surjOn riemann.1.1.mapsTo⟩
  · intro z hz
    exact (bio.2.1 z hz).congr_of_eventuallyEq ((discOpen.eventually_mem hz).mono
      fun _ h => (same h).symm)

abbrev SchwarzChristoffelIntegral := @remark_6_3_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
