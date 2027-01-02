import Kinsey.TopologyOfSurfaces.Chapter11.SphereIndex

/-! Lifting a tangent field through a local diffeomorphism, and the index count
on the projective plane by way of the sphere. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology
open scoped ContDiff
noncomputable section

variable {n K N : ℕ} {A : Set (Point K)} {M : Set (Point N)}

/-- Two charts that match under `q`. -/
def Over (q : A → M) (σ : Window n A) (τ : Window n M) := ∀ z, q (σ.map z) = τ.map z

/-- Near every point `q` is the identity in suitable smooth charts. -/
def LocalDiffeomorphism (n : ℕ) (q : A → M) :=
  ∀ x, ∃ (σ : Window n A) (τ : Window n M), x ∈ range σ.map ∧ Over q σ τ

variable {q : A → M}

lemma LocalDiffeomorphism.cont (loc : LocalDiffeomorphism n q) : Continuous q := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨σ,τ,⟨y,rfl⟩,c⟩ := loc x
  refine σ.opened.continuousAt_iff.mp ?_
  rw [show q ∘ σ.map = τ.map from funext c]
  exact τ.opened.continuous.continuousAt

/-- Passing to another pair of matching charts changes both frames in the same way. -/
private lemma recoordinate {σ σ' : Window n A} {τ τ' : Window n M} (c : Over q σ τ)
    (c' : Over q σ' τ') {y y' : Point n} (e : σ.map y = σ'.map y') :
    ∃ D : Point n →L[ℝ] Point n, σ.slope y = (σ'.slope y').comp D ∧
      τ.slope y = (τ'.slope y').comp D := by
  obtain ⟨G,hG,eG⟩ := σ'.back y'
  rw [← congrArg Subtype.val e] at hG
  have at' : G (σ.map y).val = y' := (congrArg (fun p : A => G p.val) e).trans eG.self_of_nhds
  have der := ((hG.differentiableAt (by simp)).hasFDerivAt).comp y (σ.slope_at y)
  have near : ∀ᶠ z in 𝓝 y, σ'.map (G (σ.map z).val) = σ.map z := by
    have k : σ'.map '' {z | G (σ'.map z).val = z} ∈ 𝓝 (σ.map y) :=
      e ▸ σ'.opened.image_mem_nhds.mpr eG
    filter_upwards [σ.opened.continuous.continuousAt k] with z hz
    obtain ⟨t,ht,et⟩ := hz
    rw [← et]
    exact congrArg σ'.map ht
  let D := (fderiv ℝ G (σ.map y).val).comp (σ.slope y)
  have der' : HasFDerivAt (fun z => G (σ.map z).val) D y := der
  have step {L : ℕ} {B : Set (Point L)} (ρ ρ' : Window n B)
      (k : ∀ᶠ z in 𝓝 y, ρ'.map (G (σ.map z).val) = ρ.map z) :
      ρ.slope y = (ρ'.slope y').comp D := by
    have s : HasFDerivAt (fun z => (ρ'.map z).val) (ρ'.slope y') (G (σ.map y).val) := by
      rw [at']; exact ρ'.slope_at y'
    exact (ρ.slope_at y).unique ((s.comp (g := fun t => (ρ'.map t).val) y der').congr_of_eventuallyEq
      (k.mono fun z hz => (congrArg Subtype.val hz).symm))
  refine ⟨D,step σ σ' near,step τ τ' (near.mono fun z hz => ?_)⟩
  rw [← c',hz,c]

section lift
variable (loc : LocalDiffeomorphism n q) (v : M → Point N)

/-- The field that `q` carries to `v`. -/
def lift (x : A) : Point K :=
  (loc x).choose.slope (loc x).choose_spec.choose_spec.1.choose
    ((loc x).choose_spec.choose.pull v (loc x).choose_spec.choose_spec.1.choose)

variable {v} (tan : ∀ p, v p ∈ velocities M p.val)
include tan

lemma lift_eq {σ : Window n A} {τ : Window n M} (c : Over q σ τ) (y : Point n) :
    lift loc v (σ.map y) = σ.slope y (τ.pull v y) := by
  let x := σ.map y
  let σ' := (loc x).choose
  let τ' := (loc x).choose_spec.choose
  let y' := (loc x).choose_spec.choose_spec.1.choose
  have e : σ'.map y' = x := (loc x).choose_spec.choose_spec.1.choose_spec
  have c' : Over q σ' τ' := (loc x).choose_spec.choose_spec.2
  obtain ⟨D,h,k⟩ := recoordinate c' c e
  have p : τ'.map y' = τ.map y := by rw [← c',e,← c]
  have eq : D (τ'.pull v y') = τ.pull v y := by
    apply τ.slope_inj y
    rw [τ.slope_pull y (tan _),← p,← τ'.slope_pull y' (tan _),k]
    rfl
  change σ'.slope y' (τ'.pull v y') = _
  rw [h,← eq]
  rfl

/-- In matching charts the lift and the original field read the same. -/
lemma pull_lift {σ : Window n A} {τ : Window n M} (c : Over q σ τ) (y : Point n) :
    σ.pull (lift loc v) y = τ.pull v y := by
  rw [Window.pull,lift_eq loc tan c,σ.read_slope]

lemma lift_zero (x : A) : lift loc v x = 0 ↔ v (q x) = 0 := by
  obtain ⟨σ,τ,⟨y,rfl⟩,c⟩ := loc x
  rw [lift_eq loc tan c,c,← τ.pull_zero y (tan _)]
  exact ⟨fun e => σ.slope_inj y (e.trans (map_zero _).symm),fun e => by rw [e,map_zero]⟩

lemma lift_tangent (x : A) : lift loc v x ∈ velocities A x.val := by
  obtain ⟨σ,τ,⟨y,rfl⟩,c⟩ := loc x
  rw [lift_eq loc tan c,σ.planes]
  exact ⟨_,rfl⟩

lemma lift_cont (hv : Continuous v) : Continuous (lift loc v) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨σ,τ,⟨y,rfl⟩,c⟩ := loc x
  refine σ.opened.continuousAt_iff.mp ?_
  have : lift loc v ∘ σ.map = fun y => σ.slope y (τ.pull v y) := funext (lift_eq loc tan c)
  rw [this]
  exact (σ.slope_cont.clm_apply (τ.pull_cont hv)).continuousAt
end lift

/-- The lift has the index of the original field at the image point. -/
lemma lift_site {m : ℕ} {q : A → M} (loc : LocalDiffeomorphism (m+1+1) q)
    (hA : SmoothSubmanifold (m+1+1) A) (hM : SmoothSubmanifold (m+1+1) M) {v : M → Point N}
    (hv : TangentVectorField hM v) {x : A} (l : Lone v (q x)) (l' : Lone (lift loc v) x) :
    site hA (lift loc v) x = site hM v (q x) := by
  obtain ⟨σ,τ,⟨y,rfl⟩,c⟩ := loc x
  rw [c] at l ⊢
  rw [site_eq hA ⟨lift_cont loc hv.2 hv.1,lift_tangent loc hv.2⟩ σ y l',site_eq hM hv τ y l]
  exact congrArg (fun f => index f y) (funext (pull_lift loc hv.2 c))

/-- The projective plane (p. 237, PDF 243). Let `q` be a local diffeomorphism of
the sphere onto `M` which identifies exactly the opposite points, and `v` a
tangent field on `M` with isolated zeros. Then `v` lifts to a tangent field `w`
on the sphere: in charts that match under `q` the two fields read the same. The
zeros of `w` are the points over the zeros of `v`, two over each, and the index
of `v` at `q x` is the index of `w` at `x` and at `-x`. So the sum of these pairs
of indices is two, and the indices of `v` add up to one. -/
theorem p243_l15 {M : Set (Point N)} (h : SmoothSubmanifold 2 M) {q : UnitTwoSphere → M}
    (loc : LocalDiffeomorphism 2 q) (onto : Function.Surjective q)
    (two : ∀ x y, q x = q y ↔ y = x ∨ y = -x) {v : M → Point N} (hv : TangentVectorField h v)
    (hi : IsolatedZeros v) :
    ∃ w : UnitTwoSphere → Point 3, TangentVectorField sphere_smooth w ∧
      (∀ (σ : Window 2 _) (τ : Window 2 M), Over q σ τ → σ.pull w = τ.pull v) ∧
      (∀ x, w x = 0 ↔ v (q x) = 0) ∧
      (∀ x, v (q x) = 0 → site h v (q x) = site sphere_smooth w x ∧
        site h v (q x) = site sphere_smooth w (-x)) ∧
      ∃ Z : Finset M, (∀ p, p ∈ Z ↔ v p = 0) ∧ (∀ x : M → UnitTwoSphere, (∀ p, q (x p) = p) →
        2 = ∑ p ∈ Z, (site sphere_smooth w (x p) + site sphere_smooth w (-x p))) ∧
          ∑ p ∈ Z, site h v p = 1 := by
  classical
  have cont := loc.cont
  have : CompactSpace M := ⟨by
    rw [← onto.range_eq]
    exact isCompact_range cont⟩
  have fin : {p | v p = 0}.Finite := exercise_11_19 hv hi
  let w := lift loc v
  have hw : TangentVectorField sphere_smooth w := ⟨lift_cont loc hv.2 hv.1,lift_tangent loc hv.2⟩
  have z (x) : w x = 0 ↔ v (q x) = 0 := lift_zero loc hv.2 x
  have anti (x) : q (-x) = q x := ((two x (-x)).mpr (.inr rfl)).symm
  have mem (p) : p ∈ fin.toFinset ↔ v p = 0 := fin.mem_toFinset
  have cover (x : M → UnitTwoSphere) (hx : ∀ p, q (x p) = p) (p) (hp : w p = 0) :
      p ∈ fin.toFinset.image x ∪ fin.toFinset.image fun t => -x t := by
    have a : q p ∈ fin.toFinset := (mem _).mpr ((z p).mp hp)
    rcases (two (x (q p)) p).mp (hx (q p)) with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,a,e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,a,e.symm⟩)
  have fw : {x | w x = 0}.Finite := by
    obtain ⟨x,hx⟩ := onto.hasRightInverse
    exact (Finset.finite_toSet _).subset fun p hp => Finset.mem_coe.mpr (cover x hx p hp)
  have iw : IsolatedZeros w := (isolated_iff w).mpr fun x hx => ⟨hx,lone_of fw x⟩
  have same (x) : site h v (q x) = site sphere_smooth w x :=
    (lift_site (m := 0) loc sphere_smooth h hv (lone_of fin _) (lone_of fw _)).symm
  have pairs (x : M → UnitTwoSphere) (hx : ∀ p, q (x p) = p) : 2 = ∑ p ∈ fin.toFinset,
      (site sphere_smooth w (x p) + site sphere_smooth w (-x p)) := by
    have inj : Function.Injective x := fun a b e => (hx a).symm.trans ((congrArg q e).trans (hx b))
    rw [← round_total hw iw,total_eq sphere_smooth hw (cover x hx),Finset.sum_union ?_,
      Finset.sum_image inj.injOn,Finset.sum_image fun a _ b _ e => inj (neg_injective e),
      Finset.sum_add_distrib]
    refine Finset.disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,-,e⟩ := Finset.mem_image.mp ht'
    have ab : a = b := by rw [← hx a,← e,anti,hx]
    rw [ab] at e
    exact ne_neg_of_mem_unit_sphere ℝ (x b) e.symm
  have twin (x) : site h v (q x) = site sphere_smooth w (-x) := by
    rw [← anti x]; exact same (-x)
  refine ⟨w,hw,fun σ τ c => funext (pull_lift loc hv.2 c),z,
    fun x _ => ⟨same x,twin x⟩,fin.toFinset,mem,pairs,?_⟩
  obtain ⟨x,hx⟩ := onto.hasRightInverse
  have t := pairs x hx
  rw [Finset.sum_congr rfl fun p _ => show _ = site h v p + site h v p by
    rw [← same,← twin,hx],Finset.sum_add_distrib] at t
  omega
abbrev AntipodalIndexLift := @p243_l15

end
end Kinsey.TopologyOfSurfaces.Chapter11
