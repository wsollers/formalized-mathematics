import Kinsey.TopologyOfSurfaces.Chapter11.SphereIndex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth maps of a Euclidean space into a surface with injective derivative,
and a tangent field read in such a system of coordinates. The map need not be
injective: the plane may be rolled up many times. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology Module
open scoped ContDiff InnerProductSpace
noncomputable section

variable {n N : ℕ} {M : Set (Point N)} {F : Point n → M}

/-- The derivative of `F` in the surrounding space. -/
def steep (F : Point n → M) (y : Point n) : Point n →L[ℝ] Point N :=
  fderiv ℝ (fun y => (F y).val) y

/-- A smooth map with injective derivative everywhere. -/
structure Immersed (F : Point n → M) : Prop where
  smooth : ContDiff ℝ ∞ fun y => (F y).val
  inj : ∀ y, Function.Injective (steep F y)

lemma injective_equiv {A : Point n →L[ℝ] Point n} (inj : Function.Injective A) :
    ∃ e : Point n ≃L[ℝ] Point n, (e : Point n →L[ℝ] Point n) = A :=
  ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv,by ext1 c; rfl⟩

namespace Immersed
variable (hF : Immersed F)
include hF

lemma cont : Continuous F := continuous_induced_rng.mpr hF.smooth.continuous

lemma der (y : Point n) : HasFDerivAt (fun y => (F y).val) (steep F y) y :=
  (hF.smooth.differentiable (by simp) y).hasFDerivAt

lemma steep_cont : Continuous (steep F) := hF.smooth.continuous_fderiv (by simp)

/-- A smooth local inverse defined in the surrounding space. -/
lemma back (y : Point n) : ∃ G : Point N → Point n, ContDiffAt ℝ ∞ G (F y).val ∧
    ∀ᶠ z in 𝓝 y, G (F z).val = z := by
  let A := steep F y
  let B : Point N →L[ℝ] Point n := ContinuousLinearMap.adjoint A
  have inj : Function.Injective (B.comp A) := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    have k : ⟪A c,A c⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (congrArg (fun t => ⟪t,c⟫_ℝ) hc).trans (inner_zero_left _)
    exact hF.inj y ((inner_self_eq_zero.mp k).trans (map_zero _).symm)
  obtain ⟨e,he⟩ := injective_equiv inj
  let k (z : Point n) : Point n := B (F z).val
  have sk : ContDiffAt ℝ ∞ k y := (B.contDiff.comp hF.smooth).contDiffAt
  have dk : HasFDerivAt k (e : Point n →L[ℝ] Point n) y := by
    rw [he]
    exact B.hasFDerivAt.comp y (hF.der y)
  have st := sk.hasStrictFDerivAt' dk (by simp)
  refine ⟨st.localInverse k e y ∘ B,?_,st.eventually_left_inverse⟩
  exact ContDiffAt.comp (F y).val (sk.to_localInverse dk (by simp)) B.contDiff.contDiffAt

/-- Into a submanifold of the same dimension such a map is open. -/
lemma opened (h : SmoothSubmanifold n M) : IsOpenMap F := by
  refine IsOpenMap.of_nhds_le fun y => ?_
  obtain ⟨W,hW⟩ := window_exists h (F y)
  obtain ⟨G,hG,eG⟩ := W.back 0
  rw [hW] at hG
  have g0 : G (F y).val = 0 := by rw [← hW]; exact eG.self_of_nhds
  let k (z : Point n) : Point n := G (F z).val
  have sk : ContDiffAt ℝ ∞ k y := ContDiffAt.comp y hG hF.smooth.contDiffAt
  have near : ∀ᶠ z in 𝓝 y, W.map (k z) = F z := by
    have a : W.map '' {z | G (W.map z).val = z} ∈ 𝓝 (F y) :=
      hW ▸ W.opened.image_mem_nhds.mpr eG
    filter_upwards [hF.cont.continuousAt a] with z hz
    obtain ⟨t,ht,et⟩ := hz
    change W.map (G (F z).val) = F z
    rw [← et]
    exact congrArg W.map ht
  have dk := (sk.differentiableAt (by simp)).hasFDerivAt
  have chain : steep F y = (W.slope 0).comp (fderiv ℝ k y) := by
    have a : HasFDerivAt (fun z => (W.map z).val) (W.slope 0) (k y) := by
      rw [show k y = 0 from g0]; exact W.slope_at 0
    exact (hF.der y).unique ((a.comp y dk).congr_of_eventuallyEq
      (near.mono fun z hz => (congrArg Subtype.val hz).symm))
  have inj : Function.Injective (fderiv ℝ k y) := by
    have := hF.inj y
    rw [chain] at this
    exact Function.Injective.of_comp this
  obtain ⟨e,he⟩ := injective_equiv inj
  have st := sk.hasStrictFDerivAt' (he ▸ dk) (by simp)
  have a := st.map_nhds_eq_of_equiv
  calc 𝓝 (F y) = map W.map (𝓝 (k y)) := by
        rw [show k y = 0 from g0,W.opened.map_nhds_eq,hW]
    _ = map F (𝓝 y) := by
        rw [← a,Filter.map_map]
        exact Filter.map_congr near
    _ ≤ _ := le_rfl

end Immersed

/-- The smooth parametrization of a round disc by the whole space. -/
def blow (y : Point n) (r : ℝ) : Point n → Point n := OpenPartialHomeomorph.univBall y r

lemma blow_smooth (y : Point n) (r : ℝ) : ContDiff ℝ ∞ (blow y r) :=
  OpenPartialHomeomorph.contDiff_univBall
lemma blow_zero (y : Point n) (r : ℝ) : blow y r 0 = y := OpenPartialHomeomorph.univBall_apply_zero _ _

section
variable (y : Point n) {r : ℝ} (hr : 0 < r)
include hr

lemma blow_in (z : Point n) : blow y r z ∈ ball y r := by
  rw [← OpenPartialHomeomorph.univBall_target y hr]
  exact (OpenPartialHomeomorph.univBall y r).map_source
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

lemma blow_open : IsOpenEmbedding (blow y r) :=
  (OpenPartialHomeomorph.univBall y r).to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)

lemma blow_back (z : Point n) : ∃ G : Point n → Point n, ContDiffAt ℝ ∞ G (blow y r z) ∧
    ∀ t, G (blow y r t) = t :=
  ⟨(OpenPartialHomeomorph.univBall y r).symm,
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds (blow_in y hr z)),
    fun t => (OpenPartialHomeomorph.univBall y r).left_inv
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)⟩

lemma blow_der (z : Point n) : HasFDerivAt (blow y r) (fderiv ℝ (blow y r) z) z :=
  ((blow_smooth y r).differentiable (by simp) z).hasFDerivAt

lemma blow_inj (z : Point n) : Function.Injective (fderiv ℝ (blow y r) z) := by
  obtain ⟨G,hG,eG⟩ := blow_back y hr z
  have dg := (hG.differentiableAt (by simp)).hasFDerivAt
  have := ((dg.comp z (blow_der y hr z)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (eG t).symm)).unique (hasFDerivAt_id (𝕜 := ℝ) z)
  exact Function.LeftInverse.injective (g := fderiv ℝ G (blow y r z))
    fun u => DFunLike.congr_fun this u
end

namespace Immersed
variable (hF : Immersed F)
include hF

lemma local_inj (y : Point n) : ∃ r : ℝ, 0 < r ∧ InjOn F (ball y r) := by
  obtain ⟨G,-,eG⟩ := hF.back y
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp eG
  exact ⟨r,hr,fun a ha b hb e => (sub ha).symm.trans ((congrArg (fun p : M => G p.val) e).trans (sub hb))⟩

/-- Small discs of the parameter space are charts. -/
lemma window (op : IsOpenMap F) (y : Point n) {r : ℝ} (hr : 0 < r) (inj : InjOn F (ball y r)) :
    ∃ τ : Window n M, ∀ z, τ.map z = F (blow y r z) := by
  refine ⟨⟨fun z => F (blow y r z),?_,hF.smooth.comp (blow_smooth y r),fun z => ?_⟩,fun _ => rfl⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hF.cont.comp (blow_open y hr).continuous) (fun a b e => ?_) (op.comp (blow_open y hr).isOpenMap)
    exact (blow_open y hr).injective (inj (blow_in y hr a) (blow_in y hr b) e)
  · obtain ⟨G,hG,eG⟩ := hF.back (blow y r z)
    obtain ⟨H,hH,eH⟩ := blow_back y hr z
    refine ⟨H ∘ G,ContDiffAt.comp _ ?_ hG,?_⟩
    · rw [eG.self_of_nhds]; exact hH
    · filter_upwards [(blow_open y hr).continuous.continuousAt.eventually eG] with t ht
      change H (G (F (blow y r t)).val) = t
      rw [ht,eH]

lemma window_slope {y : Point n} {r : ℝ} (hr : 0 < r) {τ : Window n M}
    (e : ∀ z, τ.map z = F (blow y r z)) (z : Point n) :
    τ.slope z = (steep F (blow y r z)).comp (fderiv ℝ (blow y r) z) :=
  (τ.slope_at z).unique <| by
    have := (hF.der (blow y r z)).comp z (blow_der y hr z)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact congrArg Subtype.val (e t)

lemma planes (op : IsOpenMap F) (y : Point n) :
    velocities M (F y).val = ((steep F y).range : Set (Point N)) := by
  obtain ⟨r,hr,inj⟩ := hF.local_inj y
  obtain ⟨τ,e⟩ := hF.window op y hr inj
  have k := τ.planes 0
  rw [e,hF.window_slope hr e,blow_zero] at k
  rw [k]
  obtain ⟨g,hg⟩ := injective_equiv (blow_inj y hr 0)
  rw [← hg]
  ext w
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨g c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨g.symm c,congrArg (steep F y) (g.apply_symm_apply c)⟩

end Immersed

/-- The coordinates of a tangent field in the parameter space. -/
def unroll (F : Point n → M) (v : M → Point N) (y : Point n) : Point n :=
  Function.invFun (steep F y) (v (F y))

namespace Immersed
variable (hF : Immersed F) (op : IsOpenMap F) {v : M → Point N}
include hF op

lemma steep_unroll (tan : ∀ p, v p ∈ velocities M p.val) (y : Point n) :
    steep F y (unroll F v y) = v (F y) := by
  have := tan (F y)
  rw [hF.planes op] at this
  exact Function.invFun_eq this

omit op in
lemma unroll_eq {y c : Point n} (e : steep F y c = v (F y)) : unroll F v y = c := by
  rw [unroll,← e]
  exact Function.leftInverse_invFun (hF.inj y) c

lemma unroll_cont (hv : Continuous v) (tan : ∀ p, v p ∈ velocities M p.val) :
    Continuous (unroll F v) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨r,hr,inj⟩ := hF.local_inj y
  obtain ⟨τ,e⟩ := hF.window op y hr inj
  have k : unroll F v ∘ blow y r = fun z => fderiv ℝ (blow y r) z (τ.pull v z) := by
    funext z
    refine hF.unroll_eq ?_
    have := τ.slope_pull z (tan _)
    rw [hF.window_slope hr e,e] at this
    exact this
  have c : ContinuousAt (unroll F v ∘ blow y r) 0 := by
    rw [k]
    exact (((blow_smooth y r).continuous_fderiv (by simp)).clm_apply (τ.pull_cont hv)).continuousAt
  have := (blow_open y hr).continuousAt_iff.mp c
  rwa [blow_zero] at this

end Immersed

/-- The index of a tangent field is the index of its coordinates in the parameter space. -/
theorem site_unrolled {M : Set (Point N)} {F : Point 2 → M} (h : SmoothSubmanifold 2 M)
    (hF : Immersed F) {v : M → Point N} (hv : TangentVectorField h v) {g : Point 2 → Point 2}
    (hg : Continuous g) {y : Point 2} (near : ∀ᶠ z in 𝓝 y, steep F z (g z) = v (F z))
    (l : Lone v (F y)) : site (m := 0) h v (F y) = index (m := 0) g y := by
  obtain ⟨s,hs,inj'⟩ := hF.local_inj y
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem near (inter_mem (ball_mem_nhds y hs) (hF.cont.continuousAt.eventually l)))
  have inj : InjOn F (ball y r) := inj'.mono fun z hz => (sub hz).2.1
  obtain ⟨τ,e⟩ := hF.window (hF.opened h) y hr inj
  have at' : τ.map 0 = F y := by rw [e,blow_zero]
  have k := site_eq (m := 0) h hv τ 0 (by rw [at']; exact l)
  rw [at'] at k
  rw [k]
  have alone : Alone (m := 0) g (blow y r 0) (r/2) := by
    rw [blow_zero]
    intro z hz ez
    have hz' : z ∈ ball y r := closedBall_subset_ball (half_lt_self hr) hz
    have a := (sub hz').1
    change steep F z (g z) = v (F z) at a
    rw [ez,map_zero] at a
    exact inj hz' (mem_ball_self hr) ((sub hz').2.2 a.symm)
  have := index_change (m := 0) (V := τ.pull v) (W := g) (τ.pull_cont hv.1) hg (φ := blow y r)
    (O := univ) (y := 0) univ_mem (blow_open y hr).continuous.continuousOn
    (blow_open y hr).injective.injOn (A := fun z => fderiv ℝ (blow y r) z)
    ((blow_smooth y r).continuous_fderiv (by simp)).continuousAt (blow_der y hr 0)
    (fun c hc => blow_inj y hr 0 (hc.trans (map_zero _).symm)) (fun x _ => ?_) (half_pos hr) alone
  · rwa [blow_zero] at this
  · apply hF.inj (blow y r x)
    have a := τ.slope_pull x (hv.2 _)
    rw [hF.window_slope hr e,e] at a
    exact (sub (blow_in y hr x)).1.trans a.symm

end
end Kinsey.TopologyOfSurfaces.Chapter11
