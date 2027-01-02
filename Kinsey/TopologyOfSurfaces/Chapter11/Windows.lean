import Kinsey.TopologyOfSurfaces.Chapter11.Smooth
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Smooth charts of a submanifold defined on a whole Euclidean space, and the
coordinates in which they read tangent vectors. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set Filter Metric Module Topology
open scoped ContDiff Topology InnerProductSpace
noncomputable section

variable {n N : ℕ}

/-- A smooth chart defined on all of Euclidean space, with open range and
smooth local inverses. -/
structure Window (n : ℕ) (M : Set (Point N)) where
  map : Point n → M
  opened : IsOpenEmbedding map
  smooth : ContDiff ℝ ∞ fun y => (map y).val
  back : ∀ y, ∃ G : Point N → Point n, ContDiffAt ℝ ∞ G (map y).val ∧
    ∀ᶠ z in 𝓝 y, G (map z).val = z

theorem window_exists {M : Set (Point N)} (h : SmoothSubmanifold n M) (p : M) :
    ∃ W : Window n M, W.map 0 = p := by
  obtain ⟨U,sub,near,f,e,-,se,sb⟩ := h.2 p.val p.2
  obtain ⟨O,oO,pO,hO⟩ := mem_nhdsWithin.mp near
  have pU : p.val ∈ U := hO ⟨pO,p.2⟩
  let y₀ := e.symm ⟨p.val,pU⟩
  have ey : (e y₀).val = p.val := congrArg Subtype.val (e.apply_symm_apply _)
  have open₁ : IsOpen {y : Chapter04.Disc n | (e y).val ∈ O} :=
    oO.preimage (continuous_subtype_val.comp e.continuous)
  obtain ⟨O₂,oO₂,hO₂⟩ := isOpen_induced_iff.mp open₁
  have y₂ : y₀.val ∈ O₂ := by
    have : y₀ ∈ Subtype.val ⁻¹' O₂ := hO₂ ▸ (show (e y₀).val ∈ O from ey ▸ pO)
    exact this
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (oO₂.mem_nhds y₂) (isOpen_ball.mem_nhds y₀.2))
  let b := OpenPartialHomeomorph.univBall (E := Point n) y₀.val r
  have src : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tgt : b.target = ball y₀.val r := OpenPartialHomeomorph.univBall_target _ hr
  have inb (y : Point n) : b y ∈ ball y₀.val r := tgt ▸ b.map_source (src ▸ mem_univ y)
  have bo : IsOpenEmbedding b := b.to_isOpenEmbedding src
  have left (y : Point n) : b.symm (b y) = y := b.left_inv (src ▸ mem_univ y)
  let k (y : Point n) : Chapter04.Disc n := ⟨b y,(br (inb y)).2⟩
  have ko : IsOpenEmbedding k := IsOpenEmbedding.of_comp k isOpen_ball.isOpenEmbedding_subtypeVal bo
  have kO (y : Point n) : (e (k y)).val ∈ O := by
    have : k y ∈ Subtype.val ⁻¹' O₂ := (br (inb y)).1
    rw [hO₂] at this
    exact this
  let g (y : Point n) : M := ⟨(e (k y)).val,sub (e (k y)).2⟩
  have gk : IsEmbedding g := (IsEmbedding.inclusion sub).comp (e.isEmbedding.comp ko.isEmbedding)
  have open₃ : IsOpen (e '' range k) := e.isOpenMap _ ko.isOpen_range
  obtain ⟨O₄,oO₄,hO₄⟩ := isOpen_induced_iff.mp open₃
  have rg : range g = Subtype.val ⁻¹' (O ∩ O₄) := by
    ext q
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨kO y,?_⟩
      have : e (k y) ∈ Subtype.val ⁻¹' O₄ := hO₄ ▸ ⟨_,⟨y,rfl⟩,rfl⟩
      exact this
    · rintro ⟨q₁,q₂⟩
      have : (⟨q.val,hO ⟨q₁,q.2⟩⟩ : U) ∈ e '' range k := hO₄ ▸ (show q.val ∈ O₄ from q₂)
      obtain ⟨_,⟨y,rfl⟩,hy⟩ := this
      exact ⟨y,Subtype.ext (show (e (k y)).val = q.val from congrArg Subtype.val hy)⟩
  have go : IsOpenEmbedding g :=
    ⟨gk,rg ▸ (oO.inter oO₄).preimage continuous_subtype_val⟩
  have bs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  refine ⟨⟨g,go,contDiff_iff_contDiffAt.mpr fun y => ?_,fun y => ?_⟩,Subtype.ext ?_⟩
  · obtain ⟨G,hG,eG⟩ := se (k y)
    have c : ContDiffAt ℝ ∞ (G ∘ b) y := ContDiffAt.comp y hG bs.contDiffAt
    refine c.congr_of_eventuallyEq ?_
    filter_upwards [ko.continuous.continuousAt.eventually eG] with z hz using hz.symm
  · obtain ⟨H,hH,eH⟩ := sb (e (k y))
    have at' : H (e (k y)).val = b y := by
      refine eH.self_of_nhds.trans ?_
      exact congrArg Subtype.val (e.symm_apply_apply (k y))
    have sm : ContDiffAt ℝ ∞ b.symm (H (e (k y)).val) := by
      rw [at']
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (inb y))
    refine ⟨b.symm ∘ H,ContDiffAt.comp _ sm hH,?_⟩
    have c : Continuous fun y => e (k y) := e.continuous.comp ko.continuous
    filter_upwards [c.continuousAt.eventually eH] with z hz
    change b.symm (H (e (k z)).val) = z
    rw [hz,e.symm_apply_apply]
    exact left z
  · change (e (k 0)).val = p.val
    rw [← ey]
    congr 2
    exact Subtype.ext (OpenPartialHomeomorph.univBall_apply_zero _ _)

namespace Window
variable {M : Set (Point N)} (W : Window n M)

def slope (y : Point n) : Point n →L[ℝ] Point N := fderiv ℝ (fun y => (W.map y).val) y

lemma slope_at (y : Point n) : HasFDerivAt (fun y => (W.map y).val) (W.slope y) y :=
  (W.smooth.differentiable (by simp) y).hasFDerivAt

lemma slope_cont : Continuous W.slope := W.smooth.continuous_fderiv (by simp)

lemma slope_inj (y : Point n) : Function.Injective (W.slope y) := by
  obtain ⟨G,hG,eG⟩ := W.back y
  have dg := (hG.differentiableAt (by simp)).hasFDerivAt
  have := ((dg.comp y (W.slope_at y)).congr_of_eventuallyEq
    (eG.mono fun z hz => hz.symm)).unique (hasFDerivAt_id (𝕜 := ℝ) y)
  exact Function.LeftInverse.injective (g := fderiv ℝ G (W.map y).val)
    fun u => DFunLike.congr_fun this u

lemma planes (y : Point n) :
    velocities M (W.map y).val = ((W.slope y).range : Set (Point N)) := by
  obtain ⟨G,hG,eG⟩ := W.back y
  refine figure_11_18 (fun y => (W.map y).val) G y W.smooth.contDiffAt hG eG.self_of_nhds
    (Eventually.of_forall fun z => (W.map z).2) ?_
  have near : W.map '' {z | G (W.map z).val = z} ∈ 𝓝 (W.map y) := W.opened.image_mem_nhds.mpr eG
  rw [nhds_subtype_eq_comap] at near
  obtain ⟨O,hO,sub⟩ := near
  filter_upwards [hO] with p hp pM
  obtain ⟨z,hz,ez⟩ := sub (show (⟨p,pM⟩ : M) ∈ Subtype.val ⁻¹' O from hp)
  have e : (W.map z).val = p := congrArg Subtype.val ez
  rw [← e]
  exact congrArg (fun t => (W.map t).val) hz

private def gram (y : Point n) : Point n →L[ℝ] Point n :=
  (ContinuousLinearMap.adjoint (W.slope y)).comp (W.slope y)

private lemma gram_unit (y : Point n) :
    ∃ e : Point n ≃L[ℝ] Point n, (e : Point n →L[ℝ] Point n) = W.gram y := by
  have inj : Function.Injective (W.gram y).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    have k : ⟪W.slope y c,W.slope y c⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (congrArg (fun t => ⟪t,c⟫_ℝ) hc).trans (inner_zero_left _)
    exact W.slope_inj y ((inner_self_eq_zero.mp k).trans (map_zero _).symm)
  refine ⟨(LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv,?_⟩
  ext1 c
  rfl

/-- Chart coordinates of the tangential part of a vector at a point. -/
def read (y : Point n) : Point N →L[ℝ] Point n :=
  (W.gram y).inverse.comp (ContinuousLinearMap.adjoint (W.slope y))

lemma read_slope (y c : Point n) : W.read y (W.slope y c) = c := by
  obtain ⟨e,he⟩ := W.gram_unit y
  change (W.gram y).inverse (W.gram y c) = c
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply c

lemma read_cont : Continuous W.read := by
  have a : Continuous fun y => ContinuousLinearMap.adjoint (W.slope y) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Point n) (F := Point N)).continuous.comp W.slope_cont
  have g : Continuous W.gram := a.clm_comp W.slope_cont
  refine Continuous.clm_comp (continuous_iff_continuousAt.mpr fun y => ?_) a
  obtain ⟨e,he⟩ := W.gram_unit y
  have c := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
  rw [he] at c
  exact ContinuousAt.comp (f := W.gram) c g.continuousAt

lemma slope_read (y : Point n) (u : Point N) :
    W.slope y (W.read y u) = (Submodule.span ℝ (velocities M (W.map y).val)).starProjection u := by
  rw [W.planes,Submodule.span_eq]
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨_,rfl⟩ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨c,rfl⟩
  obtain ⟨e,he⟩ := W.gram_unit y
  have k : W.gram y (W.read y u) = ContinuousLinearMap.adjoint (W.slope y) u := by
    change W.gram y ((W.gram y).inverse _) = _
    rw [← he,ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _
  change ⟪W.slope y c,u - W.slope y (W.read y u)⟫_ℝ = 0
  rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right]
  rw [← k]
  exact sub_self _

/-- A field on the manifold in the coordinates of a chart. -/
def pull (v : M → Point N) (y : Point n) : Point n := W.read y (v (W.map y))

variable {v : M → Point N}

lemma pull_cont (hv : Continuous v) : Continuous (W.pull v) :=
  W.read_cont.clm_apply (hv.comp W.opened.continuous)

lemma slope_pull (y : Point n) (h : v (W.map y) ∈ velocities M (W.map y).val) :
    W.slope y (W.pull v y) = v (W.map y) := by
  rw [W.planes] at h
  obtain ⟨c,hc⟩ := h
  rw [pull,← hc]
  exact congrArg _ (W.read_slope y c)

lemma pull_zero (y : Point n) (h : v (W.map y) ∈ velocities M (W.map y).val) :
    W.pull v y = 0 ↔ v (W.map y) = 0 := by
  constructor
  · intro e
    rw [← W.slope_pull y h,e,map_zero]
  · intro e
    rw [pull,e,map_zero]

end Window
end
end Kinsey.TopologyOfSurfaces.Chapter11
