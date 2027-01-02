import Kinsey.TopologyOfSurfaces.Chapter11.PatchChange
import Kinsey.TopologyOfSurfaces.Chapter11.PlaneForms

/-! The classical circulation theorem for compact oriented surfaces with boundary in
three-space, and for the image of a plane region with piecewise smooth boundary. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology
noncomputable section
namespace Flux

/-- Every point of the surface, including its boundary points, lies in an oriented patch. -/
def OrientedSurface (S : Set R3) (ν : R3 → R3) : Prop :=
  (∀ p ∈ S, ν p ≠ 0) ∧ ∀ p ∈ S, ∃ B : SurfacePatch S ν, p ∈ B.room

/-- Finitely many patches with weights that add up to one near the surface. -/
structure SurfaceAtlas (S : Set R3) (ν : R3 → R3) where
  count : ℕ
  patch : Fin count → SurfacePatch S ν
  weight : Fin count → R3 → ℝ
  smooth : ∀ j, ContDiff ℝ 1 (weight j)
  inside : ∀ j, tsupport (weight j) ⊆ (patch j).room
  total : ∀ᶠ x in 𝓝ˢ S, ∑ j, weight j x = 1

theorem atlas_exists {S : Set R3} {ν : R3 → R3} (hS : IsCompact S) (h : OrientedSurface S ν) :
    Nonempty (SurfaceAtlas S ν) := by
  choose B hB using fun p : S => h.2 p.val p.property
  obtain ⟨t,cover⟩ := hS.elim_nhds_subcover' (fun p hp => (B ⟨p,hp⟩).room) fun p hp =>
    (B ⟨p,hp⟩).room_open.mem_nhds (hB ⟨p,hp⟩)
  let e := t.equivFin
  have cover' : S ⊆ ⋃ j, (B (e.symm j).val).room := fun x hx => by
    obtain ⟨p,hp,k⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion.mpr ⟨e ⟨p,hp⟩,by simpa using k⟩
  obtain ⟨K,hK,low,high⟩ := exists_compact_between hS
    (isOpen_iUnion fun j => (B (e.symm j).val).room_open) cover'
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,R3) hK.isClosed
    (fun j => (B (e.symm j).val).room) (fun j => (B _).room_open) high
  exact ⟨{
    count := t.card
    patch := fun j => B (e.symm j).val
    weight := fun j => f j
    smooth := fun j => (f j).contMDiff.contDiff.of_le (by norm_num)
    inside := hf
    total := (eventually_nhdsSet_iff_exists.mpr ⟨interior K,isOpen_interior,low,fun x hx => by
      rw [← finsum_eq_sum_of_fintype]
      exact f.sum_eq_one (interior_subset hx)⟩) }⟩

lemma curl_congr {F G : R3 → R3} {x : R3} (h : F =ᶠ[𝓝 x] G) : curl F x = curl G x := by
  have e (i k : Fin 3) : partialD i (fun x => F x k) x = partialD i (fun x => G x k) x :=
    congrArg (fun l : R3 →L[ℝ] ℝ => l (Pi.single i 1)) (h.fun_comp (· k)).fderiv_eq
  funext k
  fin_cases k <;> simp [curl,fieldOf,dOne,e]

lemma curl_sum {m : ℕ} {G : Fin m → R3 → R3} {x : R3} (h : ∀ j, ContDiff ℝ 1 (G j)) :
    curl (fun x => ∑ j, G j x) x = ∑ j, curl (G j) x := by
  have e (i k : Fin 3) : partialD i (fun x => (∑ j, G j x) k) x =
      ∑ j, partialD i (fun x => G j x k) x := by
    unfold partialD
    rw [show (fun x => (∑ j, G j x) k) = fun x => ∑ j, G j x k from funext fun x => Finset.sum_apply ..,
      fderiv_fun_sum fun j _ => (contDiff_pi.mp (h j) k).differentiable one_ne_zero x]
    exact _root_.sum_apply ..
  have d (i j k l : Fin 3) : partialD i (fun x => (∑ j, G j x) k) x -
      partialD j (fun x => (∑ j, G j x) l) x =
      ∑ q, (partialD i (fun x => G q x k) x - partialD j (fun x => G q x l) x) := by
    rw [e,e,Finset.sum_sub_distrib]
  funext k
  rw [Finset.sum_apply]
  fin_cases k
  · exact d 1 2 2 1
  · exact d 2 0 0 2
  · exact d 0 1 1 0

lemma curl_cont {F : R3 → R3} (hF : ContDiff ℝ 1 F) : Continuous (curl F) := by
  have e (i k : Fin 3) : Continuous (partialD i fun x => F x k) :=
    ((contDiff_pi.mp hF k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact (e 1 2).sub (e 2 1)
  · exact (e 2 0).sub (e 0 2)
  · exact (e 0 1).sub (e 1 0)

lemma curl_zero {F : R3 → R3} {x : R3} (h : x ∉ tsupport F) : curl F x = 0 := by
  rw [curl_congr (G := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.mp h)]
  funext k
  fin_cases k <;> simp [curl,fieldOf,dOne,partialD]

namespace SurfacePatch
variable {S : Set R3} {ν : R3 → R3} (B : SurfacePatch S ν)

lemma flux_congr {h k : R3 → R3} (e : ∀ x ∈ S, h x = k x) : B.flux h = B.flux k :=
  setIntegral_congr_fun B.piece_measurable fun z hz => by
    rw [e _ (B.map_mem hz).1]

lemma circulation_congr {h k : R3 → R3} (e : ∀ x ∈ S, h x = k x) :
    B.circulation h = B.circulation k := by
  have o : IsOpen {t : ℝ | (0,t) ∈ B.domain} := B.isOpen.preimage (by fun_prop)
  refine setIntegral_congr_fun o.measurableSet fun t ht => ?_
  rw [e _ (B.map_mem ⟨ht,le_refl (0:ℝ)⟩).1]

end SurfacePatch

namespace SurfaceAtlas
variable {S : Set R3} {ν : R3 → R3} (A : SurfaceAtlas S ν)

/-- The flux of a field through the whole surface. -/
def flux (h : R3 → R3) : ℝ := ∑ j, (A.patch j).flux fun x => A.weight j x • h x

/-- The circulation of a field along the whole boundary. -/
def circulation (h : R3 → R3) : ℝ := ∑ j, (A.patch j).circulation fun x => A.weight j x • h x

lemma total_on {x : R3} (h : x ∈ S) : ∑ j, A.weight j x = 1 :=
  A.total.self_of_nhdsSet x h

lemma flux_congr {h k : R3 → R3} (e : ∀ x ∈ S, h x = k x) : A.flux h = A.flux k :=
  Finset.sum_congr rfl fun j _ => (A.patch j).flux_congr fun x hx => by rw [e x hx]

lemma circulation_congr {h k : R3 → R3} (e : ∀ x ∈ S, h x = k x) :
    A.circulation h = A.circulation k :=
  Finset.sum_congr rfl fun j _ => (A.patch j).circulation_congr fun x hx => by rw [e x hx]

lemma weight_off {j : Fin A.count} {x : R3} (h : x ∉ (A.patch j).room) : A.weight j x = 0 :=
  image_eq_zero_of_notMem_tsupport fun k => h (A.inside j k)

lemma weighted (hS : IsCompact S) (j : Fin A.count) {h : R3 → R3} (ch : ContinuousOn h S) :
    IntegrableOn (fun z => dot (A.weight j ((A.patch j).map z) • h ((A.patch j).map z))
      ((A.patch j).across z)) (A.patch j).piece :=
  (A.patch j).flux_integrable hS (h := fun x => A.weight j x • h x)
    ((A.smooth j).continuous.continuousOn.smul ch) (isClosed_tsupport _) (A.inside j)
    fun x _ k => by rw [image_eq_zero_of_notMem_tsupport k,zero_smul]

lemma flux_sum (hS : IsCompact S) {m : ℕ} {h : Fin m → R3 → R3} (ch : ∀ i, ContinuousOn (h i) S) :
    A.flux (fun x => ∑ i, h i x) = ∑ i, A.flux (h i) := by
  unfold flux
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold SurfacePatch.flux
  rw [← integral_finsetSum _ fun i _ => A.weighted hS j (ch i)]
  congr 1
  funext z
  simp only [dot,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

/-- A field that lives in one patch has the same flux through that patch and the surface. -/
lemma flux_local (hS : IsCompact S) (hν : ∀ x ∈ S, ν x ≠ 0) (B : SurfacePatch S ν) {h : R3 → R3}
    (ch : ContinuousOn h S) {C : Set R3} (hC : IsClosed C) (sub : C ⊆ B.room)
    (zero : ∀ x ∈ S, x ∉ C → h x = 0) : B.flux h = A.flux h := by
  have e : B.flux h = ∑ j, B.flux fun x => A.weight j x • h x := by
    unfold SurfacePatch.flux
    rw [← integral_finsetSum _ fun j _ => B.flux_integrable hS
      (h := fun x => A.weight j x • h x)
      ((A.smooth j).continuous.continuousOn.smul ch) hC sub fun x hx k => by rw [zero x hx k,smul_zero]]
    refine setIntegral_congr_fun B.piece_measurable fun z hz => ?_
    have t := A.total_on (B.map_mem hz).1
    change dot (h (B.map z)) (B.across z) =
      ∑ j, dot (A.weight j (B.map z) • h (B.map z)) (B.across z)
    have u (j) : dot (A.weight j (B.map z) • h (B.map z)) (B.across z) =
        A.weight j (B.map z) * dot (h (B.map z)) (B.across z) := by
      simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => u j,← Finset.sum_mul,t,one_mul]
  rw [e]
  refine Finset.sum_congr rfl fun j _ => B.flux_change (A.patch j) hν fun x hx k => ?_
  by_cases l : x ∈ C
  · rw [A.weight_off fun m => k ⟨sub l,m⟩,zero_smul]
  · rw [zero x hx l,smul_zero]

/-- The flux does not depend on the patches or the weights. -/
theorem flux_unique (hS : IsCompact S) (hν : ∀ x ∈ S, ν x ≠ 0) (A' : SurfaceAtlas S ν)
    {h : R3 → R3} (ch : ContinuousOn h S) : A'.flux h = A.flux h := by
  have c j : ContinuousOn (fun x => A'.weight j x • h x) S :=
    (A'.smooth j).continuous.continuousOn.smul ch
  refine (Finset.sum_congr rfl fun j _ => A.flux_local hS hν (A'.patch j) (c j)
    (isClosed_tsupport (A'.weight j)) (A'.inside j) fun x _ k => by
      rw [image_eq_zero_of_notMem_tsupport k,zero_smul]).trans ?_
  rw [← A.flux_sum hS c]
  exact A.flux_congr fun x hx => by rw [← Finset.sum_smul,A'.total_on hx,one_smul]

/-- The circulation theorem for a field smooth on all of space. -/
theorem circulates (hS : IsCompact S) (hν : ∀ x ∈ S, ν x ≠ 0) {F : R3 → R3}
    (hF : ContDiff ℝ 1 F) : A.flux (curl F) = A.circulation F := by
  have sm j : ContDiff ℝ 1 fun x => A.weight j x • F x := (A.smooth j).smul hF
  have supp j : tsupport (fun x => A.weight j x • F x) ⊆ tsupport (A.weight j) :=
    closure_mono fun x hx k => hx (by simp only [k,zero_smul])
  unfold circulation
  rw [← Finset.sum_congr rfl fun j _ => (A.patch j).circulates hS (sm j) ((supp j).trans (A.inside j)),
    Finset.sum_congr rfl fun j _ => A.flux_local hS hν (A.patch j) (curl_cont (sm j)).continuousOn
      (isClosed_tsupport (A.weight j)) (A.inside j) fun x _ k => curl_zero fun l => k (supp j l),
    ← A.flux_sum hS fun j => (curl_cont (sm j)).continuousOn]
  refine A.flux_congr fun x hx => ?_
  rw [← curl_sum sm]
  refine (curl_congr ?_).symm
  filter_upwards [eventually_nhdsSet_iff_forall.mp A.total x hx] with y hy
  rw [← Finset.sum_smul,hy,one_smul]

/-- The integral of a two-form over the oriented surface. -/
def area (a : Triple) : ℝ := ∑ j, ∫ z in (A.patch j).piece, A.weight j ((A.patch j).map z) *
  areaAt a ((A.patch j).map z) (fderiv ℝ (A.patch j).map z (1,0)) (fderiv ℝ (A.patch j).map z (0,1))

/-- The integral of a one-form along the oriented boundary. -/
def line (a : Triple) : ℝ := ∑ j, ∫ t in {t : ℝ | (0,t) ∈ (A.patch j).domain},
  A.weight j ((A.patch j).map (0,t)) *
    dot (fun k => a k ((A.patch j).map (0,t))) (fderiv ℝ (A.patch j).map (0,t) (0,1))

lemma dot_smul (c : ℝ) (u v : R3) : dot (c • u) v = c * dot u v := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma area_eq (a : Triple) : A.area a = A.flux (fieldOf a) := by
  unfold area flux SurfacePatch.flux
  simp only [areaAt_normal,dot_smul]
  rfl

lemma line_eq (a : Triple) : A.line a = A.circulation fun x k => a k x := by
  unfold line circulation SurfacePatch.circulation
  simp only [dot_smul]

end SurfaceAtlas

/-- A triple of functions smooth near a compact set agrees near it with one smooth everywhere. -/
lemma extend_field {F : R3 → R3} {U K : Set R3} (hK : IsCompact K) (hU : IsOpen U) (sub : K ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) : ∃ G : R3 → R3, ContDiff ℝ 1 G ∧ ∀ x ∈ K, G =ᶠ[𝓝 x] F := by
  obtain ⟨L,hL,low,high⟩ := exists_compact_between hK hU sub
  obtain ⟨χ,one,zero,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    𝓘(ℝ,R3) hK.isClosed low
  refine ⟨fun x => χ x • F x,contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx => ?_⟩
  · by_cases k : x ∈ L
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (high k)))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds k] with y hy
      simp [zero y hy]
  · filter_upwards [eventually_nhdsSet_iff_forall.mp one x hx] with y hy
    simp [hy]

/-- The line integral of a one-form along a curve in space. -/
def runs (c : ℝ → R3) (a : Triple) : ℝ := ∫ t in (0:ℝ)..1, dot (fun k => a k (c t)) (deriv c t)

lemma runs_image {γ : ℝ → ℂ} (h : Green.ClosedCurve γ) {W : Set ℂ} (hW : IsOpen W)
    (sub : Green.trace γ ⊆ W) {m : ℂ → R3} (hm : ContDiffOn ℝ 2 m W) (a : Triple) :
    runs (m ∘ γ) a = Green.along γ (pull m (fun x k => a k x) 1) (pull m (fun x k => a k x) Complex.I) := by
  obtain ⟨C,hC,d⟩ := h.smooth
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hC.ae_notMem volume,(countable_singleton (1:ℝ)).ae_notMem volume] with t ht t1 inside
  rw [uIoc_of_le zero_le_one] at inside
  have io : t ∈ Ioo (0:ℝ) 1 := ⟨inside.1,inside.2.lt_of_ne t1⟩
  have dm : DifferentiableAt ℝ m (γ t) :=
    (hm.contDiffAt (hW.mem_nhds (sub ⟨t,⟨io.1.le,io.2.le⟩,rfl⟩))).differentiableAt (by norm_num)
  have e : deriv (m ∘ γ) t = fderiv ℝ m (γ t) (deriv γ t) :=
    (dm.hasFDerivAt.comp_hasDerivAt t (d t ⟨io,ht⟩).hasDerivAt).deriv
  have l : fderiv ℝ m (γ t) (deriv γ t) =
      (deriv γ t).re • fderiv ℝ m (γ t) 1 + (deriv γ t).im • fderiv ℝ m (γ t) Complex.I := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [e,l]
  simp only [pull,dot,comp_apply,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Flux

-- Continuous differentiability near the surface is added because of Errata Kinsey-007.
/-- The circulation theorem for the image of a plane region with piecewise smooth boundary. -/
theorem p251_l02_region (R : Green.Region) {W : Set ℂ} (hW : IsOpen W) (sub : R.carrier ⊆ W)
    {m : ℂ → R3} (hm : ContDiffOn ℝ 2 m W) {U : Set R3} (hU : IsOpen U) (into : MapsTo m W U)
    {a : Triple} (ha : ∀ k, ContDiffOn ℝ 1 (a k) U) :
    ∫ z in R.carrier, Flux.areaAt (dOne a) (m z) (fderiv ℝ m z 1) (fderiv ℝ m z Complex.I) =
      Flux.runs (m ∘ R.outer) a + ∑ i, Flux.runs (m ∘ Green.back (R.hole i)) a := by
  let F (x : R3) (k : Fin 3) : ℝ := a k x
  have hF : ContDiffOn ℝ 1 F U := contDiffOn_pi.mpr ha
  have M {z} (hz : z ∈ W) := hm.contDiffAt (hW.mem_nhds hz)
  have N {z} (hz : z ∈ W) := hF.contDiffAt (hU.mem_nhds (into hz))
  have g := theorem_11_27_corrected R hW sub (P := Flux.pull m F 1) (Q := Flux.pull m F Complex.I)
    (fun z hz => (Flux.pull_smooth (M hz) (N hz) _).contDiffWithinAt)
    (fun z hz => (Flux.pull_smooth (M hz) (N hz) _).contDiffWithinAt)
  rw [Flux.runs_image R.outer_simple.toClosedCurve hW (R.outer_sub.trans sub) hm,
    Finset.sum_congr rfl fun i _ => Flux.runs_image (R.hole_simple i).toClosedCurve.back hW
      (by rw [Green.back_trace]; exact (R.hole_sub i).trans sub) hm a]
  refine (g.trans (setIntegral_congr_fun R.compact.measurableSet fun z hz => ?_)).symm
  rw [Flux.areaAt_normal]
  exact Flux.pull_curl (M (sub hz)) (N (sub hz)) 1 Complex.I
abbrev CirculationOnAPlaneRegion := @p251_l02_region

-- Continuous differentiability near the surface is added because of Errata Kinsey-007.
/-- The circulation theorem for compact oriented surfaces with boundary. The boundary runs with
the surface on its left. -/
theorem p251_l02_stokes {S : Set R3} {ν : R3 → R3} (hS : IsCompact S)
    (h : Flux.OrientedSurface S ν) {U : Set R3} (hU : IsOpen U) (sub : S ⊆ U) {a : Triple}
    (ha : ∀ k, ContDiffOn ℝ 1 (a k) U) :
    Nonempty (Flux.SurfaceAtlas S ν) ∧
      (∀ A : Flux.SurfaceAtlas S ν, A.area (dOne a) = A.line a) ∧
      ∀ A B : Flux.SurfaceAtlas S ν, A.area (dOne a) = B.area (dOne a) ∧ A.line a = B.line a := by
  let F (x : R3) (k : Fin 3) : ℝ := a k x
  obtain ⟨G,hG,near⟩ := Flux.extend_field hS hU sub (F := F) (contDiffOn_pi.mpr ha)
  have eq (x) (hx : x ∈ S) : Flux.curl G x = Flux.fieldOf (dOne a) x := Flux.curl_congr (near x hx)
  have main (A : Flux.SurfaceAtlas S ν) : A.area (dOne a) = A.line a := by
    rw [A.area_eq,A.line_eq,← A.flux_congr eq,A.circulates hS h.1 hG]
    exact A.circulation_congr fun x hx => (near x hx).self_of_nhds
  have same (A B : Flux.SurfaceAtlas S ν) : A.area (dOne a) = B.area (dOne a) := by
    rw [A.area_eq,B.area_eq,← A.flux_congr eq,← B.flux_congr eq]
    exact B.flux_unique hS h.1 A (Flux.curl_cont hG).continuousOn
  exact ⟨Flux.atlas_exists hS h,main,fun A B => ⟨same A B,by rw [← main,← main,same A B]⟩⟩
abbrev CirculationTheorem := @p251_l02_stokes

end
end Kinsey.TopologyOfSurfaces.Chapter11
