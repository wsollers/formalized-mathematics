import Kinsey.TopologyOfSurfaces.Chapter11.GraphFlux
import Kinsey.TopologyOfSurfaces.Chapter11.Forms
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The divergence theorem for a compact solid whose boundary is locally the graph of a
continuously differentiable function over one of the coordinate planes. The flux through the
boundary is added up over finitely many graphs by a partition of unity. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology
noncomputable section
namespace Flux

variable {n : ℕ}

/-- A piece of the boundary: inside an open set the solid is one side of a graph. -/
structure Wall (T : Set (Fin (n+1) → ℝ)) where
  axis : Fin (n+1)
  above : Bool
  height : (Fin n → ℝ) → ℝ
  smooth : ContDiff ℝ 1 height
  room : Set (Fin (n+1) → ℝ)
  isOpen : IsOpen room
  fits : T ∩ room = side axis above height ∩ room

/-- The boundary is locally a graph over a coordinate plane. -/
def SmoothBoundary (T : Set (Fin (n+1) → ℝ)) : Prop := ∀ p ∈ frontier T, ∃ W : Wall T, p ∈ W.room

/-- Finitely many walls, with smooth weights adding to one near the boundary. -/
structure Walls (T : Set (Fin (n+1) → ℝ)) where
  count : ℕ
  wall : Fin count → Wall T
  weight : Fin count → (Fin (n+1) → ℝ) → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (weight j)
  compact : ∀ j, HasCompactSupport (weight j)
  inside : ∀ j, tsupport (weight j) ⊆ (wall j).room
  total : ∀ᶠ x in 𝓝ˢ (frontier T), ∑ j, weight j x = 1

/-- The outward flux of a field through the boundary. -/
def Walls.flux {T : Set (Fin (n+1) → ℝ)} (W : Walls T) (F : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ) : ℝ :=
  ∑ j, outer (W.wall j).above * ∫ y,
    W.weight j (graphPoint (W.wall j).axis (W.wall j).height y) *
      ∑ k, F (graphPoint (W.wall j).axis (W.wall j).height y) k *
        upward (W.wall j).axis (W.wall j).height y k

theorem walls_exist {T : Set (Fin (n+1) → ℝ)} (hT : IsCompact T) (h : SmoothBoundary T) :
    Nonempty (Walls T) := by
  have hF : IsCompact (frontier T) := hT.of_isClosed_subset isClosed_frontier hT.isClosed.frontier_subset
  choose W hW using fun p : frontier T => h p.val p.property
  let U (p : frontier T) := (W p).room ∩ Metric.ball p.val 1
  have oU p : IsOpen (U p) := (W p).isOpen.inter Metric.isOpen_ball
  obtain ⟨t,cover⟩ := hF.elim_nhds_subcover' (fun p hp => U ⟨p,hp⟩) fun p hp =>
    (oU ⟨p,hp⟩).mem_nhds ⟨hW ⟨p,hp⟩,Metric.mem_ball_self one_pos⟩
  let e := t.equivFin
  have cover' : frontier T ⊆ ⋃ j, U (e.symm j).val := fun x hx => by
    obtain ⟨p,hp,k⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion.mpr ⟨e ⟨p,hp⟩,by simpa using k⟩
  obtain ⟨K,hK,low,high⟩ := exists_compact_between hF (isOpen_iUnion fun j => oU (e.symm j).val) cover'
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Fin (n+1) → ℝ) hK.isClosed
    (fun j => U (e.symm j).val) (fun j => oU _) high
  exact ⟨{
    count := t.card
    wall := fun j => W (e.symm j).val
    weight := fun j => f j
    smooth := fun j => (f j).contMDiff.contDiff
    compact := fun j => Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (Metric.isBounded_ball.subset ((hf j).trans inter_subset_right))
    inside := fun j => (hf j).trans inter_subset_left
    total := (eventually_nhdsSet_iff_exists.mpr ⟨interior K,isOpen_interior,low,fun x hx => by
      rw [← finsum_eq_sum_of_fintype]
      exact f.sum_eq_one (interior_subset hx)⟩) }⟩

lemma divergence_congr {F G : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (h : F =ᶠ[𝓝 x] G) :
    divergence F x = divergence G x :=
  Finset.sum_congr rfl fun k _ => congrArg (fun l : (Fin n → ℝ) →L[ℝ] ℝ => l (Pi.single k 1))
    (h.fun_comp (· k)).fderiv_eq

lemma divergence_zero {F : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (h : x ∉ tsupport F) :
    divergence F x = 0 := by
  rw [divergence_congr (G := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.mp h)]
  simp [divergence]

lemma divergence_sum {m : ℕ} {G : Fin m → (Fin n → ℝ) → Fin n → ℝ} (h : ∀ j, ContDiff ℝ 1 (G j))
    (x : Fin n → ℝ) : divergence (fun x => ∑ j, G j x) x = ∑ j, divergence (G j) x := by
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun x => (∑ j, G j x) k) = fun x => ∑ j, G j x k := by
    funext x
    exact Finset.sum_apply ..
  rw [e,fderiv_fun_sum fun j _ => (contDiff_pi.mp (h j) k).differentiable one_ne_zero x]
  exact _root_.sum_apply ..

lemma divergence_cont {G : (Fin n → ℝ) → Fin n → ℝ} (h : ContDiff ℝ 1 G) :
    Continuous (divergence G) :=
  continuous_finsetSum _ fun k _ => deriv_cont (contDiff_pi.mp h k) _

lemma divergence_whole {G : (Fin n → ℝ) → Fin n → ℝ} (h : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) : ∫ x, divergence G x = 0 := by
  have c (k) : HasCompactSupport (G · k) := hc.comp_left (g := fun v : Fin n → ℝ => v k) rfl
  unfold divergence
  rw [integral_finsetSum _ fun k _ => (deriv_cont (contDiff_pi.mp h k) _).integrable_of_hasCompactSupport
    (deriv_compact (c k) _)]
  exact Finset.sum_eq_zero fun k _ => whole (contDiff_pi.mp h k) (c k) _

/-- A field vanishing near the boundary has no total divergence. -/
lemma divergence_inner {T : Set (Fin n → ℝ)} (hT : IsCompact T) {G : (Fin n → ℝ) → Fin n → ℝ}
    (h : ContDiff ℝ 1 G) (zero : ∀ᶠ x in 𝓝ˢ (frontier T), G x = 0) :
    ∫ x in T, divergence G x = 0 := by
  classical
  let H := T.indicator G
  have near (x) : (x ∈ interior T ∧ H =ᶠ[𝓝 x] G) ∨ H =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases a : x ∈ interior T
    · exact .inl ⟨a,mem_of_superset (isOpen_interior.mem_nhds a) fun y hy =>
        indicator_of_mem (interior_subset hy) _⟩
    · refine .inr ?_
      by_cases b : x ∈ T
      · have c : x ∈ frontier T := ⟨subset_closure b,a⟩
        filter_upwards [eventually_nhdsSet_iff_forall.mp zero x c] with y hy
        by_cases k : y ∈ T
        · exact (indicator_of_mem k _).trans hy
        · exact indicator_of_notMem k _
      · exact mem_of_superset (hT.isClosed.isOpen_compl.mem_nhds b) fun y hy =>
          indicator_of_notMem hy _
  have sH : ContDiff ℝ 1 H := contDiff_iff_contDiffAt.mpr fun x => by
    rcases near x with ⟨_,k⟩ | k
    · exact h.contDiffAt.congr_of_eventuallyEq k
    · exact contDiffAt_const.congr_of_eventuallyEq k
  have cH : HasCompactSupport H := .intro hT fun x hx => indicator_of_notMem hx _
  have sub : tsupport H ⊆ T := closure_minimal (fun x hx => by
    by_contra k
    exact hx (indicator_of_notMem k _)) hT.isClosed
  rw [← divergence_whole sH cH,← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx => divergence_zero fun k => hx (sub k)]
  refine setIntegral_congr_fun hT.measurableSet fun x hx => ?_
  rcases near x with ⟨_,k⟩ | k
  · exact (divergence_congr k).symm
  · by_cases a : x ∈ interior T
    · refine (divergence_congr ?_).symm
      exact mem_of_superset (isOpen_interior.mem_nhds a) fun y hy =>
        indicator_of_mem (interior_subset hy) _
    · refine (divergence_congr ?_).symm
      exact k.trans ((eventually_nhdsSet_iff_forall.mp zero x ⟨subset_closure hx,a⟩).mono
        fun _ hy => hy.symm)

/-- A field supported in the room of one wall. -/
lemma Wall.flux {T : Set (Fin (n+1) → ℝ)} (hT : IsClosed T) (W : Wall T)
    {G : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ} (h : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (inside : tsupport G ⊆ W.room) :
    ∫ x in T, divergence G x = outer W.above * ∫ y,
      ∑ k, G (graphPoint W.axis W.height y) k * upward W.axis W.height y k := by
  have closedSide : IsClosed (side W.axis W.above W.height) := by
    have c : Continuous fun x : Fin (n+1) → ℝ => W.height (W.axis.removeNth x) :=
      W.smooth.continuous.comp (continuous_pi fun j => continuous_apply _)
    unfold side
    cases W.above
    · exact isClosed_le (continuous_apply _) c
    · exact isClosed_le c (continuous_apply _)
  rw [← graph_flux W.axis W.above W.smooth h hc,← integral_indicator hT.measurableSet,
    ← integral_indicator closedSide.measurableSet]
  congr 1
  funext x
  by_cases r : x ∈ W.room
  · have e : x ∈ T ↔ x ∈ side W.axis W.above W.height :=
      ⟨fun k => (W.fits.le ⟨k,r⟩).1,fun k => (W.fits.ge ⟨k,r⟩).1⟩
    by_cases k : x ∈ T
    · rw [indicator_of_mem k,indicator_of_mem (e.mp k)]
    · rw [indicator_of_notMem k,indicator_of_notMem (e.not.mp k)]
  · have z := divergence_zero (F := G) fun k => r (inside k)
    rw [indicator_apply_eq_zero.mpr fun _ => z,indicator_apply_eq_zero.mpr fun _ => z]

lemma graph_side (i : Fin (n+1)) (b : Bool) (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    graphPoint i g y ∈ side i b g := by
  cases b <;> simp [side,graphPoint]

/-- The divergence theorem. The field is defined and continuously differentiable near the solid. -/
theorem solid_flux {T : Set (Fin (n+1) → ℝ)} (hT : IsCompact T) (W : Walls T)
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U) (sub : T ⊆ U)
    {F : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T, divergence F x = W.flux F := by
  obtain ⟨K,hK,low,high⟩ := exists_compact_between hT hU sub
  obtain ⟨χ,one,off,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    𝓘(ℝ,Fin (n+1) → ℝ) hT.isClosed low
  let G (x : Fin (n+1) → ℝ) := χ x • F x
  have sG : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases k : x ∈ K
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds (high k)))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds k] with y hy
      simp [G,off y hy]
  have cG : HasCompactSupport G := .intro hK fun x hx => by simp [G,off x hx]
  have same (x) (hx : x ∈ T) : G =ᶠ[𝓝 x] F := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp one x hx] with y hy
    simp [G,hy]
  let P (j : Fin W.count) (x : Fin (n+1) → ℝ) := W.weight j x • G x
  have sP j : ContDiff ℝ 1 (P j) := ((W.smooth j).of_le (by simp)).smul sG
  have cP j : HasCompactSupport (P j) := (W.compact j).smul_right
  let Q (x : Fin (n+1) → ℝ) := G x - ∑ j, P j x
  have sQ : ContDiff ℝ 1 Q := sG.sub (ContDiff.sum fun j _ => sP j)
  have zQ : ∀ᶠ x in 𝓝ˢ (frontier T), Q x = 0 := W.total.mono fun x hx => by
    simp only [Q,P]
    rw [← Finset.sum_smul,hx,one_smul,sub_self]
  have parts (x) : divergence G x = divergence Q x + ∑ j, divergence (P j) x := by
    rw [← divergence_sum sP]
    unfold divergence
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have a := (contDiff_pi.mp sQ k).differentiable one_ne_zero x
    have b := (contDiff_pi.mp (ContDiff.sum fun j (_ : j ∈ Finset.univ) => sP j) k).differentiable
      one_ne_zero x
    have e : (G · k) = fun x => Q x k + (∑ j, P j x) k := by
      funext x
      simp [Q]
    rw [e,fderiv_fun_add a b]
    rfl
  have iD {H : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ} (h : ContDiff ℝ 1 H) :
      IntegrableOn (divergence H) T := (divergence_cont h).continuousOn.integrableOn_compact hT
  rw [setIntegral_congr_fun (g := divergence G) hT.measurableSet
    fun x hx => (divergence_congr (same x hx)).symm]
  simp_rw [parts]
  rw [integral_add (iD sQ) (integrable_finsetSum _ fun j _ => iD (sP j)),
    integral_finsetSum _ fun j _ => iD (sP j),divergence_inner hT sQ zQ,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(W.wall j).flux hT.isClosed (sP j) (cP j)
    ((closure_mono (support_smul_subset_left _ _)).trans (W.inside j))]
  congr 2
  funext y
  set p := graphPoint (W.wall j).axis (W.wall j).height y
  by_cases z : W.weight j p = 0
  · simp [P,z]
  · have inT : p ∈ T := ((W.wall j).fits.ge ⟨graph_side _ _ _ y,
      W.inside j (subset_tsupport _ z)⟩).1
    have e : G p = F p := (same p inT).self_of_nhds
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [P,e,mul_assoc]

/-- The value of a two-form on two vectors, for coefficients defined near the point. -/
def areaAt (a : Triple) (p u v : R3) : ℝ :=
  a 0 p * minor 0 1 u v + a 1 p * minor 2 0 u v + a 2 p * minor 1 2 u v

lemma areaAt_eq (a : Triple) (h : ∀ i, Differentiable ℝ (a i)) (p u v : R3) :
    areaAt a p u v = AreaFormValue a h p u v := rfl

/-- The field that goes with a two-form. -/
def fieldOf (a : Triple) (p : R3) : R3 := ![a 2 p,a 1 p,a 0 p]

lemma divergence_form (a : Triple) : divergence (fieldOf a) = dTwo a := by
  funext p
  rw [divergence,Fin.sum_univ_three]
  change partialD 0 (a 2) p + partialD 1 (a 1) p + partialD 2 (a 0) p =
    partialD 2 (a 0) p + partialD 1 (a 1) p + partialD 0 (a 2) p
  ring

/-- The sign that turns the coordinate order of a graph into the outward order. -/
def turnOut (i : Fin 3) (above : Bool) : ℝ := outer above * (-1)^i.val

/-- The integral of a two-form over the boundary with its outward orientation. -/
def Walls.integral {T : Set R3} (W : Walls T) (a : Triple) : ℝ :=
  ∑ j, turnOut (W.wall j).axis (W.wall j).above * ∫ y,
    W.weight j (graphPoint (W.wall j).axis (W.wall j).height y) *
      areaAt a (graphPoint (W.wall j).axis (W.wall j).height y)
        (fderiv ℝ (graphPoint (W.wall j).axis (W.wall j).height) y (Pi.single 0 1))
        (fderiv ℝ (graphPoint (W.wall j).axis (W.wall j).height) y (Pi.single 1 1))

lemma graph_deriv (i : Fin (n+1)) {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (y v : Fin n → ℝ) :
    fderiv ℝ (graphPoint i g) y v = i.insertNth (fderiv ℝ g y v) v := by
  have e : graphPoint i g = shear i hg.continuous ∘ fun y => ((0:ℝ),y) := by
    funext y
    simp [graphPoint,shear]
  have d := ((shear_smooth i hg).differentiable one_ne_zero (0,y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (0:ℝ) y).prodMk (hasFDerivAt_id y))
  rw [e,d.fderiv]
  change fderiv ℝ (shear i hg.continuous) (0,y) (0,v) = _
  rw [shear_deriv i hg,zero_add]

lemma insert_first (t : ℝ) (v : Fin 2 → ℝ) : (0 : Fin 3).insertNth t v = ![t,v 0,v 1] := by
  funext k
  fin_cases k <;> rfl

lemma insert_second (t : ℝ) (v : Fin 2 → ℝ) : (1 : Fin 3).insertNth t v = ![v 0,t,v 1] := by
  funext k
  fin_cases k <;> rfl

lemma insert_third (t : ℝ) (v : Fin 2 → ℝ) : (2 : Fin 3).insertNth t v = ![v 0,v 1,t] := by
  funext k
  fin_cases k <;> rfl

lemma area_upward (i : Fin 3) {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (a : Triple)
    (y : Fin 2 → ℝ) (p : R3) :
    (-1)^i.val * areaAt a p (fderiv ℝ (graphPoint i g) y (Pi.single 0 1))
      (fderiv ℝ (graphPoint i g) y (Pi.single 1 1)) = ∑ k, fieldOf a p k * upward i g y k := by
  rw [graph_deriv i hg,graph_deriv i hg,Fin.sum_univ_three,upward]
  fin_cases i
  · simp only [Fin.zero_eta,insert_first]
    simp [areaAt,minor,fieldOf]
    ring
  · simp only [Fin.mk_one,insert_second]
    simp [areaAt,minor,fieldOf]
    ring
  · simp only [Fin.reduceFinMk,insert_third]
    simp [areaAt,minor,fieldOf]
    ring

lemma Walls.integral_eq {T : Set R3} (W : Walls T) (a : Triple) :
    W.integral a = W.flux (fieldOf a) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [turnOut,mul_assoc,← integral_const_mul]
  congr 2
  funext y
  rw [← area_upward _ (W.wall j).smooth]
  ring

end Flux

/-- The divergence theorem for a compact solid in three-space with smooth boundary. The integral
of `dω` over the solid is the outward flux of the field of `ω`, which is the integral of `ω` over
the outward oriented boundary. -/
-- continuous differentiability near the solid is added because of Errata Kinsey-007.
theorem p251_l02_divergence {T : Set R3} (hT : IsCompact T) (h : Flux.SmoothBoundary T)
    {U : Set R3} (hU : IsOpen U) (sub : T ⊆ U) {a : Triple} (ha : ∀ i, ContDiffOn ℝ 1 (a i) U) :
    Nonempty (Flux.Walls T) ∧ ∀ W : Flux.Walls T,
      ∫ x in T, dTwo a x = W.flux (Flux.fieldOf a) ∧ ∫ x in T, dTwo a x = W.integral a := by
  refine ⟨Flux.walls_exist hT h,fun W => ?_⟩
  have e := Flux.solid_flux hT W hU sub (F := Flux.fieldOf a) (contDiffOn_pi.mpr fun k => by
    fin_cases k
    · exact ha 2
    · exact ha 1
    · exact ha 0)
  rw [Flux.divergence_form] at e
  exact ⟨e,e.trans (W.integral_eq a).symm⟩
abbrev DivergenceTheorem := @p251_l02_divergence

end
end Kinsey.TopologyOfSurfaces.Chapter11
