import Kinsey.TopologyOfSurfaces.Chapter11.SolidFlux

/-! Oriented patches of a surface with boundary in three-space, and the circulation theorem on
one patch. Each patch is modelled on the half plane where the first coordinate is at most zero;
its boundary line runs in the direction of the second coordinate. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology
noncomputable section
namespace Flux

def left : Set (ℝ × ℝ) := {z | z.1 ≤ 0}

lemma left_half : left = half false ×ˢ univ := by
  ext z
  simp [left,half]

lemma left_measurable : MeasurableSet left :=
  (isClosed_le continuous_fst continuous_const).measurableSet

/-- Green's formula on the half plane. -/
lemma left_green {P Q : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (cP : HasCompactSupport P) (cQ : HasCompactSupport Q) :
    ∫ z in left, (fderiv ℝ Q z (1,0) - fderiv ℝ P z (0,1)) = ∫ t, Q (0,t) := by
  have iP := (deriv_cont hP (0,1)).integrable_of_hasCompactSupport (μ := volume) (deriv_compact cP _)
  have iQ := (deriv_cont hQ (1,0)).integrable_of_hasCompactSupport (μ := volume) (deriv_compact cQ _)
  rw [integral_sub iQ.integrableOn iP.integrableOn,left_half,Measure.volume_eq_prod,
    half_zero false hP cP (1:ℝ),sub_zero]
  have e := half_top (μ := (volume : Measure ℝ)) false hQ cQ (w := fun _ => 1) continuous_const
  simpa [outer] using e

/-- The cross product, in the order used for area forms. -/
def normal (u v : R3) : R3 := ![minor 1 2 u v,minor 2 0 u v,minor 0 1 u v]

/-- The curl of a field. -/
def curl (F : R3 → R3) : R3 → R3 := fieldOf (dOne fun k x => F x k)

def dot (u v : R3) : ℝ := ∑ k, u k * v k

lemma areaAt_normal (a : Triple) (p u v : R3) : areaAt a p u v = dot (fieldOf a p) (normal u v) := by
  simp only [areaAt,dot,fieldOf,normal,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val]
  ring

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The component of a pulled back field in a direction of the parameter space. -/
def pull (m : E → R3) (F : R3 → R3) (v z : E) : ℝ := dot (F (m z)) (fderiv ℝ m z v)

lemma linear_three (L : R3 →L[ℝ] ℝ) (u : R3) :
    L u = u 0 * L (Pi.single 0 1) + u 1 * L (Pi.single 1 1) + u 2 * L (Pi.single 2 1) := by
  have e : u = ∑ k, u k • (Pi.single k (1:ℝ) : R3) := by
    funext l
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum,Fin.sum_univ_three]
  simp only [map_smul,smul_eq_mul]

lemma pull_smooth {m : E → R3} {F : R3 → R3} {z : E} (hm : ContDiffAt ℝ 2 m z)
    (hF : ContDiffAt ℝ 1 F (m z)) (v : E) : ContDiffAt ℝ 1 (pull m F v) z := by
  have d : ContDiffAt ℝ 1 (fun z => fderiv ℝ m z v) z :=
    (hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have f : ContDiffAt ℝ 1 (fun z => F (m z)) z := hF.comp z (hm.of_le (by norm_num))
  unfold pull dot
  exact ContDiffAt.sum fun k _ => (contDiffAt_pi.mp f k).mul (contDiffAt_pi.mp d k)

lemma pull_deriv {m : E → R3} {F : R3 → R3} {z : E} (hm : ContDiffAt ℝ 2 m z)
    (hF : ContDiffAt ℝ 1 F (m z)) (v w : E) : fderiv ℝ (pull m F v) z w = ∑ k,
      (F (m z) k * fderiv ℝ (fderiv ℝ m) z w v k +
        fderiv ℝ m z v k * fderiv ℝ (F · k) (m z) (fderiv ℝ m z w)) := by
  have dm := (hm.differentiableAt (by norm_num)).hasFDerivAt
  have dd : HasFDerivAt (fderiv ℝ m) (fderiv ℝ (fderiv ℝ m) z) z :=
    ((hm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have d (k : Fin 3) := (((contDiffAt_pi.mp hF k).differentiableAt one_ne_zero).hasFDerivAt.comp
    z dm).mul ((hasFDerivAt_apply (𝕜 := ℝ) k (fderiv ℝ m z v)).comp z
      (dd.clm_apply (hasFDerivAt_const v z)))
  have s := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => d k
  refine (congrArg (· w) s.fderiv).trans ?_
  simp

/-- The chain rule behind the circulation theorem. -/
lemma pull_curl {m : E → R3} {F : R3 → R3} {z : E} (hm : ContDiffAt ℝ 2 m z)
    (hF : ContDiffAt ℝ 1 F (m z)) (v w : E) :
    fderiv ℝ (pull m F w) z v - fderiv ℝ (pull m F v) z w =
      dot (curl F (m z)) (normal (fderiv ℝ m z v) (fderiv ℝ m z w)) := by
  have sym : fderiv ℝ (fderiv ℝ m) z v w = fderiv ℝ (fderiv ℝ m) z w v :=
    (hm.isSymmSndFDerivAt (by simp)).eq _ _
  rw [pull_deriv hm hF,pull_deriv hm hF,sym]
  generalize fderiv ℝ (fderiv ℝ m) z w v = q
  simp only [dot,curl,fieldOf,normal,dOne,minor,partialD,Fin.sum_univ_three,
    linear_three _ (fderiv ℝ m z _),Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Pi.sub_apply]
  ring

end

/-- An oriented patch of a surface `S`. The vector `ν` at a point of `S` is a normal there. -/
structure SurfacePatch (S : Set R3) (ν : R3 → R3) where
  map : ℝ × ℝ → R3
  domain : Set (ℝ × ℝ)
  isOpen : IsOpen domain
  smooth : ContDiffOn ℝ 2 map domain
  injective : InjOn map (domain ∩ left)
  room : Set R3
  room_open : IsOpen room
  image : map '' (domain ∩ left) = S ∩ room
  inverse : ∀ A, IsOpen A → ∃ V, IsOpen V ∧ map '' (A ∩ (domain ∩ left)) = S ∩ V
  turn : ∀ z ∈ domain ∩ left, ∃ c : ℝ, 0 < c ∧
    normal (fderiv ℝ map z (1,0)) (fderiv ℝ map z (0,1)) = c • ν (map z)

namespace SurfacePatch
variable {S : Set R3} {ν : R3 → R3} (B : SurfacePatch S ν)

/-- The part of the half plane that the patch uses. -/
def piece : Set (ℝ × ℝ) := B.domain ∩ left

/-- The normal of the parametrization, with the length of its area element. -/
def across (z : ℝ × ℝ) : R3 := normal (fderiv ℝ B.map z (1,0)) (fderiv ℝ B.map z (0,1))

lemma piece_measurable : MeasurableSet B.piece :=
  B.isOpen.measurableSet.inter left_measurable

def back : R3 → ℝ × ℝ := invFunOn B.map B.piece

lemma back_mem {x : R3} (h : x ∈ S ∩ B.room) : B.back x ∈ B.piece ∧ B.map (B.back x) = x := by
  have k : x ∈ B.map '' B.piece := B.image.ge h
  exact ⟨invFunOn_mem k,invFunOn_eq k⟩

lemma map_mem {z : ℝ × ℝ} (h : z ∈ B.piece) : B.map z ∈ S ∩ B.room := B.image.le ⟨z,h,rfl⟩

lemma back_map {z : ℝ × ℝ} (h : z ∈ B.piece) : B.back (B.map z) = z :=
  B.injective (B.back_mem (B.map_mem h)).1 h (B.back_mem (B.map_mem h)).2

lemma back_cont : ContinuousOn B.back (S ∩ B.room) := by
  intro x hx W hW
  obtain ⟨A,sub,oA,mem⟩ := mem_nhds_iff.mp hW
  obtain ⟨V,oV,e⟩ := B.inverse A oA
  have inV : x ∈ S ∩ V := e.le ⟨B.back x,⟨mem,(B.back_mem hx).1⟩,(B.back_mem hx).2⟩
  change B.back ⁻¹' W ∈ 𝓝[S ∩ B.room] x
  filter_upwards [mem_nhdsWithin_of_mem_nhds (oV.mem_nhds inV.2),self_mem_nhdsWithin] with y hy hyS
  obtain ⟨w,⟨hw,hp⟩,rfl⟩ := e.ge ⟨hyS.1,hy⟩
  exact sub (by rw [B.back_map hp]; exact hw)

lemma map_cont : ContinuousOn B.map B.domain := B.smooth.continuousOn

lemma across_cont : ContinuousOn B.across B.domain := by
  have d (v) : ContinuousOn (fun z => fderiv ℝ B.map z v) B.domain :=
    (B.smooth.continuousOn_fderiv_of_isOpen B.isOpen (by norm_num)).clm_apply continuousOn_const
  have e (v) (k : Fin 3) : ContinuousOn (fun z => fderiv ℝ B.map z v k) B.domain :=
    (continuous_apply k).comp_continuousOn (d v)
  refine continuousOn_pi.mpr fun k => ?_
  fin_cases k
  · exact ((e _ 1).mul (e _ 2)).sub ((e _ 2).mul (e _ 1))
  · exact ((e _ 2).mul (e _ 0)).sub ((e _ 0).mul (e _ 2))
  · exact ((e _ 0).mul (e _ 1)).sub ((e _ 1).mul (e _ 0))

/-- The points of the patch over a compact part of the surface. -/
lemma over_compact (hS : IsCompact S) {C : Set R3} (hC : IsClosed C) (sub : C ⊆ B.room) :
    IsCompact (B.piece ∩ B.map ⁻¹' C) := by
  have e : B.piece ∩ B.map ⁻¹' C = B.back '' (S ∩ C) := by
    ext z
    constructor
    · rintro ⟨h,k⟩
      exact ⟨B.map z,⟨(B.map_mem h).1,k⟩,B.back_map h⟩
    · rintro ⟨x,⟨h,k⟩,rfl⟩
      have m := B.back_mem ⟨h,sub k⟩
      exact ⟨m.1,by rw [mem_preimage,m.2]; exact k⟩
  rw [e]
  exact (hS.inter_right hC).image_of_continuousOn
    (B.back_cont.mono (inter_subset_inter_right _ sub))

/-- The flux of a field through the patch. -/
def flux (h : R3 → R3) : ℝ := ∫ z in B.piece, dot (h (B.map z)) (B.across z)

lemma flux_integrable (hS : IsCompact S) {h : R3 → R3} (ch : ContinuousOn h S) {C : Set R3}
    (hC : IsClosed C) (sub : C ⊆ B.room) (zero : ∀ x ∈ S, x ∉ C → h x = 0) :
    IntegrableOn (fun z => dot (h (B.map z)) (B.across z)) B.piece := by
  have K := B.over_compact hS hC sub
  have c : ContinuousOn (fun z => dot (h (B.map z)) (B.across z)) B.piece :=
    continuousOn_finsetSum _ fun k _ =>
      ((continuous_apply k).comp_continuousOn (ch.comp (B.map_cont.mono inter_subset_left)
        fun z hz => (B.map_mem hz).1)).mul
        ((continuous_apply k).comp_continuousOn (B.across_cont.mono inter_subset_left))
  refine ((c.mono inter_subset_left).integrableOn_compact K).of_forall_sdiff_eq_zero
    B.piece_measurable fun z hz => ?_
  have e : h (B.map z) = 0 := zero _ (B.map_mem hz.1).1 fun k => hz.2 ⟨hz.1,k⟩
  simp [dot,e]

/-- The circulation of a field along the boundary line of the patch. -/
def circulation (F : R3 → R3) : ℝ :=
  ∫ t in {t : ℝ | (0,t) ∈ B.domain}, dot (F (B.map (0,t))) (fderiv ℝ B.map (0,t) (0,1))

/-- The circulation theorem for a field supported in the room of one patch. -/
theorem circulates (hS : IsCompact S) {F : R3 → R3} (hF : ContDiff ℝ 1 F)
    (sub : tsupport F ⊆ B.room) : B.flux (curl F) = B.circulation F := by
  have hK := B.over_compact hS (isClosed_tsupport F) sub
  set K := B.piece ∩ B.map ⁻¹' tsupport F with eK
  obtain ⟨L,hL,low,high⟩ := exists_compact_between hK B.isOpen fun z hz => hz.1.1
  obtain ⟨χ,one,off,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    𝓘(ℝ,ℝ × ℝ) hK.isClosed low
  let P (v z : ℝ × ℝ) : ℝ := χ z * pull B.map F v z
  have sP v : ContDiff ℝ 1 (P v) := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases k : z ∈ L
    · exact χ.contMDiff.contDiff.contDiffAt.mul (pull_smooth (B.smooth.contDiffAt (B.isOpen.mem_nhds (high k)))
        hF.contDiffAt v)
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds k] with y hy
      simp [P,off y hy]
  have cP v : HasCompactSupport (P v) := .intro hL fun x hx => by simp [P,off x hx]
  have gone (v) {z : ℝ × ℝ} (hz : z ∈ B.piece) (k : z ∉ K) : pull B.map F v z = 0 := by
    have e : F (B.map z) = 0 := image_eq_zero_of_notMem_tsupport fun h => k ⟨hz,h⟩
    simp [pull,dot,e]
  have same (v) {z : ℝ × ℝ} (hz : z ∈ B.piece) : P v z = pull B.map F v z := by
    by_cases k : z ∈ K
    · simp [P,eventually_nhdsSet_iff_forall.mp one z k |>.self_of_nhds]
    · simp [P,gone v hz k]
  have near (v) {z : ℝ × ℝ} (hz : z ∈ B.domain) (neg : z.1 < 0) : P v =ᶠ[𝓝 z] pull B.map F v := by
    have o : IsOpen (B.domain ∩ {z : ℝ × ℝ | z.1 < 0}) :=
      B.isOpen.inter (isOpen_lt continuous_fst continuous_const)
    filter_upwards [o.mem_nhds ⟨hz,neg⟩] with y hy
    exact same v ⟨hy.1,show y.1 ≤ 0 from le_of_lt hy.2⟩
  have nul : (volume : Measure (ℝ × ℝ)) {z | z.1 = 0} = 0 := by
    have e : {z : ℝ × ℝ | z.1 = 0} = {0} ×ˢ univ := by
      ext z
      simp
    rw [e,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_singleton,zero_mul]
  have ae0 : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 := by
    rw [ae_iff]
    simpa using nul
  have g := left_green (sP (1,0)) (sP (0,1)) (cP _) (cP _)
  have inner : ∫ z in left, (fderiv ℝ (P (0,1)) z (1,0) - fderiv ℝ (P (1,0)) z (0,1)) =
      B.flux (curl F) := by
    rw [flux,← integral_indicator B.piece_measurable,
      ← integral_indicator left_measurable]
    refine integral_congr_ae ?_
    filter_upwards [ae0] with z nz
    by_cases a : z ∈ left
    · have neg : z.1 < 0 := lt_of_le_of_ne a nz
      by_cases b : z ∈ B.domain
      · rw [indicator_of_mem (show z ∈ B.piece from ⟨b,a⟩)]
        refine (indicator_of_mem a _).trans ?_
        rw [(near _ b neg).fderiv_eq,(near _ b neg).fderiv_eq,pull_curl (B.smooth.contDiffAt (B.isOpen.mem_nhds b)) hF.contDiffAt]
        rfl
      · rw [indicator_of_notMem (show z ∉ B.piece from fun k => b k.1)]
        refine (indicator_of_mem a _).trans ?_
        have e v : P v =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun k => b (high k)] with y hy
          simp [P,off y hy]
        rw [(e _).fderiv_eq,(e _).fderiv_eq]
        simp
    · rw [indicator_of_notMem (show z ∉ B.piece from fun k => a k.2)]
      exact indicator_of_notMem a _
  rw [← inner,g,circulation]
  have o : IsOpen {t : ℝ | (0,t) ∈ B.domain} := B.isOpen.preimage (by fun_prop)
  rw [← integral_indicator o.measurableSet]
  congr 1
  funext t
  by_cases k : (0,t) ∈ B.domain
  · rw [indicator_of_mem (show t ∈ {t : ℝ | (0,t) ∈ B.domain} from k)]
    exact same _ ⟨k,le_refl (0:ℝ)⟩
  · rw [indicator_of_notMem (show t ∉ {t : ℝ | (0,t) ∈ B.domain} from k)]
    simp [P,off _ fun h => k (high h)]

end SurfacePatch
end Flux
end
end Kinsey.TopologyOfSurfaces.Chapter11
