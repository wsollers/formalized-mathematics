import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ChartChange

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter
open scoped Topology ContDiff Manifold

namespace AmbientExtension
variable {n k : ℕ} {M : Set (R n)} {f : R n → ℂ}

/-- Local extensions give a smooth function on the union of their
ambient windows. Form the partition on that open set, since the
embedded set need not be closed in the ambient space. -/
theorem glue (localData : ∀ p ∈ M, ∃ (W : Set (R n)) (g : R n → ℂ),
    IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ EqOn g f (M ∩ W)) :
    ∃ (U : Set (R n)) (G : R n → ℂ), IsOpen U ∧ M ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧ EqOn G f M := by
  classical
  choose W g opened inside regular agree using fun p : M => localData p p.property
  let Ω : TopologicalSpace.Opens (R n) := ⟨⋃ i, W i,isOpen_iUnion opened⟩
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have sub : M ⊆ (Ω : Set (R n)) := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,inside ⟨x,hx⟩⟩
  let V (i : M) : Set Ω := Subtype.val ⁻¹' W i
  have windows (i : M) : IsOpen (V i) := (opened i).preimage continuous_subtype_val
  have cover : (univ : Set Ω) ⊆ ⋃ i, V i := by
    intro q _
    obtain ⟨i,hi⟩ := mem_iUnion.mp q.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨ρ,subordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,R n) isClosed_univ V windows cover
  let extension (q : Ω) := ∑ᶠ i, ρ i q • g i q
  have smooth : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,ℂ) ∞ extension := by
    refine subordinate.contMDiff_finsum_smul (n := ⊤) (g := fun i (q : Ω) => g i q) windows ?_
    intro i q hq
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := Ω) (x := q) (f := g i)).mpr
    exact contMDiffAt_iff_contDiffAt.mpr ((regular i).contDiffAt ((opened i).mem_nhds hq))
  let G := Function.extend (Subtype.val : Ω → R n) extension 0
  have restrict (q : Ω) : G q = extension q := Subtype.val_injective.extend_apply _ _ _
  refine ⟨Ω,G,Ω.isOpen,sub,?_,?_⟩
  · intro p hp
    let q : Ω := ⟨p,hp⟩
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    apply (contMDiffAt_subtype_iff (U := Ω) (x := q) (f := G)).mp
    rw [show (fun y : Ω => G y) = extension from funext restrict]
    exact smooth q
  intro p hp
  let q : Ω := ⟨p,sub hp⟩
  have same (i : M) : ρ i q • g i q = ρ i q • f p := by
    by_cases zero : ρ i q = 0
    · rw [zero,zero_smul,zero_smul]
    have point : p ∈ W i := subordinate i (show q ∈ tsupport (ρ i) from subset_tsupport _ zero)
    rw [show g i q = f p from agree i ⟨hp,point⟩]
  change G q = _
  rw [restrict]
  unfold extension
  simp_rw [same]
  rw [← finsum_smul,ρ.sum_eq_one (mem_univ q),one_smul]

/-- One extension works on a common open neighborhood for every
order of differentiation. -/
def extendsNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set (R k)) (x : R k) (u : R k → E) : Prop :=
  ∃ v : R k → E, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) ∧ v =ᶠ[𝓝[s] x] u

/-- After a smooth extension of the parametrization in its own
variables, invert a projection to the tangent space. The derivative
stays invertible on one neighborhood for all smoothness orders. -/
lemma inverseNear (c : Patch M k) {x : R k} (hx : x ∈ source c)
    (ext : extendsNear (source c) x c.φ) :
    ∃ g : R n → R k, (∀ᶠ p in 𝓝 (c.φ x), ContDiffAt ℝ ∞ g p) ∧
      g =ᶠ[𝓝[M ∩ c.W] (c.φ x)] c.back := by
  obtain ⟨u,smooth,equal⟩ := ext
  have atPoint := smooth.self_of_nhds
  have point := equal.eq_of_nhdsWithin hx
  have unique : UniqueDiffWithinAt ℝ (source c) x := by
    rw [source,inter_comm]
    exact (AtlasChange.modelUnique _ x hx.2).inter (c.openV.mem_nhds hx.1)
  have same : fderiv ℝ c.φ x = fderiv ℝ u x := by
    apply unique.eq ((c.smooth _ hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    exact (atPoint.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      equal.symm point.symm
  obtain ⟨L,left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := fderiv ℝ c.φ x) (c.rank _ hx)
  have idDeriv : L.comp (fderiv ℝ u x) =
      (ContinuousLinearEquiv.refl ℝ (R k) : R k →L[ℝ] R k) := by
    rw [← same]
    exact ContinuousLinearMap.ext left
  have derivative := L.hasFDerivAt.comp x (atPoint.differentiableAt (by simp)).hasFDerivAt
  rw [idDeriv] at derivative
  have strict := (L.contDiff.contDiffAt.comp x atPoint).hasStrictFDerivAt' derivative (by simp)
  let T := strict.toOpenPartialHomeomorph (L ∘ u)
  have origin : x ∈ T.source := strict.mem_toOpenPartialHomeomorph_source
  have image : T x = L (c.φ x) := congrArg L point
  have regular : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T y :=
    smooth.mono fun y sy => L.contDiff.contDiffAt.comp y sy
  have invertible : ∀ᶠ y in 𝓝 x, fderiv ℝ T y ∈
      Set.range ((↑) : (R k ≃L[ℝ] R k) → R k →L[ℝ] R k) :=
    (regular.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearEquiv.isOpen.eventually_mem ⟨_,derivative.fderiv.symm⟩)
  have tends : Tendsto T.symm (𝓝 (T x)) (𝓝 x) := by
    simpa only [T.left_inv origin] using (T.symm.continuousAt (T.map_source origin)).tendsto
  have inverse : ∀ᶠ z in 𝓝 (T x), ContDiffAt ℝ ∞ T.symm z := by
    filter_upwards [T.open_target.mem_nhds (T.map_source origin),
      tends.eventually regular,tends.eventually invertible] with z hz sm ⟨D,hD⟩
    apply T.contDiffAt_symm hz (f₀' := D) _ sm
    rw [hD]
    exact (sm.differentiableAt (by simp)).hasFDerivAt
  rw [image] at inverse
  refine ⟨T.symm ∘ L,?_,?_⟩
  · filter_upwards [(L.continuous.tendsto (c.φ x)).eventually inverse] with p hp
    exact hp.comp p L.contDiff.contDiffAt
  have back : Tendsto c.back (𝓝[M ∩ c.W] (c.φ x)) (𝓝[source c] x) := by
    have cont : ContinuousWithinAt c.back (M ∩ c.W) (c.φ x) := c.backCont _ (c.into hx)
    simpa only [source,c.left hx] using cont.tendsto_nhdsWithin c.onto
  filter_upwards [back.eventually equal,back.eventually
    (mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds origin)),self_mem_nhdsWithin]
    with p eq hp member
  have projected : T (c.back p) = L p := congrArg L (eq.trans (c.right member))
  change T.symm (L p) = c.back p
  rw [← projected,T.left_inv hp]

lemma extendAlongPatch (c : Patch M k) {p : R n} (hp : p ∈ M ∩ c.W)
    (parametrization : extendsNear (source c) (c.back p) c.φ)
    (function : extendsNear (source c) (c.back p) (f ∘ c.φ)) :
    ∃ (W : Set (R n)) (g : R n → ℂ), IsOpen W ∧ p ∈ W ∧
      ContDiffOn ℝ ∞ g W ∧ EqOn g f (M ∩ W) := by
  obtain ⟨u,smooth,equal⟩ := function
  obtain ⟨g,regular,agrees⟩ := inverseNear c (c.onto hp) parametrization
  rw [c.right hp] at regular agrees
  have point : g p = c.back p := agrees.eq_of_nhdsWithin hp
  have cont : Tendsto g (𝓝 p) (𝓝 (c.back p)) := by
    rw [← point]
    exact regular.self_of_nhds.continuousAt.tendsto
  have pullback : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (u ∘ g) y := by
    filter_upwards [regular,cont.eventually smooth] with y hg hu using hu.comp y hg
  have back : Tendsto c.back (𝓝[M ∩ c.W] p) (𝓝[source c] (c.back p)) :=
    (c.backCont p hp).tendsto_nhdsWithin c.onto
  have agreesOnSet : ∀ᶠ y in 𝓝[M] p, (u ∘ g) y = f y := by
    have both : ∀ᶠ y in 𝓝[M ∩ c.W] p, (u ∘ g) y = f y := by
      filter_upwards [agrees,back.eventually equal,self_mem_nhdsWithin] with y e h m
      rw [comp_apply,e,h,comp_apply,c.right m]
    rwa [inter_comm,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (c.openW.mem_nhds hp.2))] at both
  obtain ⟨V,opened,inside,eq⟩ := mem_nhdsWithin.mp agreesOnSet
  obtain ⟨U,sub,openU,mem⟩ := mem_nhds_iff.mp pullback
  exact ⟨U ∩ V,u ∘ g,openU.inter opened,⟨mem,inside⟩,
    fun x h => (show ContDiffAt ℝ ∞ (u ∘ g) x from sub h.1).contDiffWithinAt,fun _ h => eq ⟨h.2.2,h.1⟩⟩

lemma interiorExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (R k)} {x : R k} {u : R k → E} (regular : ContDiffOn ℝ ∞ u s) (inside : s ∈ 𝓝 x) :
    extendsNear s x u := by
  refine ⟨u,?_,EventuallyEq.rfl⟩
  filter_upwards [eventually_eventually_nhds.mpr inside] with y hy
  exact regular.contDiffAt hy

end AmbientExtension

open AmbientExtension in
/-- Page 219. Ambient extension reduces to extension in the parameters
at the boundary. If the embedded submanifold has no
boundary, the last condition is vacuous. -/
theorem p219_l03_patches {n k : ℕ} {M : Set (R n)} {f : R n → ℂ}
    (embedded : EmbeddedWithBoundary M k) (smooth : SmoothFunction M k f)
    (faces : ∀ p ∈ Boundary M k, ∃ c : Patch M k, p ∈ c.W ∧
      extendsNear (source c) (c.back p) c.φ ∧
      extendsNear (source c) (c.back p) (f ∘ c.φ)) :
    ∃ (U : Set (R n)) (G : R n → ℂ), IsOpen U ∧ M ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧ EqOn G f M := by
  apply glue
  intro p hp
  by_cases boundary : p ∈ Boundary M k
  · obtain ⟨c,hw,first,second⟩ := faces p boundary
    exact extendAlongPatch c ⟨hp,hw⟩ first second
  obtain ⟨c,hw⟩ := embedded p hp
  have inside : source c ∈ 𝓝 (c.back p) := by
    by_contra h
    exact boundary ⟨hp,c,hw,h⟩
  have regular : ContDiffOn ℝ ∞ c.φ (source c) :=
    fun x hx => (c.smooth x hx).contDiffWithinAt
  exact extendAlongPatch c ⟨hp,hw⟩ (interiorExtension regular inside)
    (interiorExtension (smooth c) inside)

abbrev AmbientExtensionFromPatches := @p219_l03_patches

/-- On a manifold without boundary this gives the exact extension
statement, with no assumptions on the support or closedness of M. -/
theorem p219_l03_interior {n k : ℕ} {M : Set (R n)} {f : R n → ℂ}
    (embedded : Embedded M k) :
    SmoothFunction M k f ↔
      ∃ (U : Set (R n)) (G : R n → ℂ), IsOpen U ∧ M ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧ EqOn G f M := by
  constructor
  · intro smooth
    apply p219_l03_patches embedded.1 smooth
    rw [embedded.2]
    simp
  rintro ⟨U,G,opened,sub,regular,same⟩
  exact p219_l02 opened sub regular same.symm

abbrev SmoothExtensionWithoutBoundary := @p219_l03_interior

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
