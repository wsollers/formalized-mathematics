import Laures.ABasicCourseInTopology.Chapter04.OnePoint
import Laures.ABasicCourseInTopology.Chapter02.Pullback
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Topology Chapter02
variable {X Y Z B T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace T]

theorem definition_4_2_1 (f : X → Y) : IsProperMap f ↔
    Continuous f ∧ IsClosedMap f ∧ ∀ y, IsCompact (f ⁻¹' {y}) :=
  isProperMap_iff_isClosedMap_and_compact_fibers
abbrev ClosedWithCompactFibers := @definition_4_2_1

theorem p071_l35 (X : Type*) [TopologicalSpace X] :
    CompactSpace X ↔ IsProperMap (fun _ : X => ()) := (isProperMap_const_iff ()).symm
abbrev ProperOverAPoint := p071_l35

theorem examples_4_2_2_compact [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) : IsProperMap f := hf.isProperMap
abbrev ProperFromCompact := @examples_4_2_2_compact

theorem examples_4_2_2_homeomorph (e : X ≃ₜ Y) : IsProperMap e := e.isProperMap
abbrev ProperHomeomorphism := @examples_4_2_2_homeomorph

theorem examples_4_2_2_noncompact :
    IsProperMap (id : ℝ → ℝ) ∧ ¬ CompactSpace ℝ :=
  ⟨isProperMap_id, fun h => noncompact_univ ℝ h.isCompact_univ⟩
abbrev NoncompactProperSource := examples_4_2_2_noncompact

theorem theorem_4_2_3 {f : X → Y} (hf : IsProperMap f) {K : Set Y} (hk : IsCompact K) :
    IsCompact (f ⁻¹' K) := hf.isCompact_preimage hk
abbrev ProperCompactPreimages := @theorem_4_2_3

theorem p072_l30 {f : X → Y} (hf : IsClosedMap f) {V : Set X} (hv : IsOpen V)
    {y : Y} (hy : f ⁻¹' {y} ⊆ V) :
    IsOpen (f '' Vᶜ)ᶜ ∧ y ∈ (f '' Vᶜ)ᶜ ∧ f ⁻¹' (f '' Vᶜ)ᶜ ⊆ V := by
  refine ⟨(hf _ hv.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (hy he)
  · exact fun x hx => Classical.byContradiction fun h => hx ⟨x, h, rfl⟩
abbrev OpenTubeAtFiber := @p072_l30

def forgetDiscrete (A : Type*) (a : WithDiscreteTopology A) : WithTopology A ⊤ :=
  WithTopology.toTopology ⊤ a.ofTopology

theorem p073_l21 (A : Type*) [Finite A] :
    Continuous (forgetDiscrete A) ∧ (∀ s, IsCompact (forgetDiscrete A ⁻¹' s)) ∧
    (Nontrivial A → ¬ IsClosedMap (forgetDiscrete A)) := by
  refine ⟨continuous_of_discreteTopology, fun s => (Set.toFinite _).isCompact, ?_⟩
  intro ha hc
  obtain ⟨a, b, h⟩ := exists_pair_ne A
  let x : WithDiscreteTopology A := WithTopology.toTopology ⊥ a
  let y : WithTopology A ⊤ := WithTopology.toTopology ⊤ b
  have hs := hc {x} isClosed_singleton
  rw [image_singleton, IndiscreteTopology.isClosed_iff] at hs
  rcases hs with he | he
  · exact (singleton_nonempty _).ne_empty he
  · have hy : y = forgetDiscrete A x := show y ∈ {forgetDiscrete A x} by rw [he]; trivial
    exact h (congrArg WithTopology.ofTopology hy.symm)
abbrev FiniteCompactPreimageFailure := p073_l21

theorem corollary_4_2_4 {f : X → Y} {g : Y → Z} (hf : IsProperMap f)
    (hg : IsProperMap g) : IsProperMap (g ∘ f) := hg.comp hf
abbrev ProperComposite := @corollary_4_2_4

theorem p073_l30 (X : Type*) [TopologicalSpace X] :
    IsProperMap (id : X → X) ∧ ∀ f : X → Y, IsProperMap f → Continuous f :=
  ⟨isProperMap_id, fun _ h => h.continuous⟩
abbrev ProperSubcategoryIdentities := @p073_l30

def p073_l37 (p : C(X,B)) (f : C(T,B)) (t : T) :
    {z : FiberProduct f p // BaseChange p f z = t} ≃ₜ {x : X // p x = f t} where
  toFun z := ⟨z.val.val.2, z.val.property.symm.trans (congrArg f z.property)⟩
  invFun x := ⟨⟨(t, x.val), x.property.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_val.snd.subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
abbrev PullbackFiber := @p073_l37

theorem theorem_4_2_5 (p : C(X,B)) (f : C(T,B)) (hp : IsProperMap p) :
    IsProperMap (BaseChange p f) := by
  refine (definition_4_2_1 _).mpr ⟨(BaseChange p f).continuous, ?_, ?_⟩
  · intro A ha
    obtain ⟨D, hd, he⟩ := IsInducing.subtypeVal.isClosed_iff.mp ha
    have hclosed := (isProperMap_id (X := T)).prodMap hp
    have eq : BaseChange p f '' A =
        (fun t => (t, f t)) ⁻¹' (Prod.map id p '' D) := by
      rw [← he]
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.val, hz, Prod.ext rfl z.property.symm⟩
      · rintro ⟨⟨s, x⟩, h, e⟩
        have hst : s = t := congrArg Prod.fst e
        subst s
        exact ⟨⟨(t, x), (congrArg Prod.snd e).symm⟩, h, rfl⟩
    rw [eq]
    exact (hclosed.isClosedMap _ hd).preimage (continuous_id.prodMk f.continuous)
  · intro t
    haveI : CompactSpace {x : X // p x = f t} :=
      isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := f t)))
    exact isCompact_iff_compactSpace.mpr (p073_l37 p f t).symm.compactSpace
abbrev ProperBaseChange := @theorem_4_2_5

theorem figure_4_7 (p : C(X,B)) (f : C(T,B)) (hp : IsProperMap p)
    {A : Set (FiberProduct f p)} (ha : IsClosed A) {t : T} (ht : t ∉ BaseChange p f '' A) :
    ∃ U, IsOpen U ∧ t ∈ U ∧ ∀ z ∈ A, z.val.1 ∉ U :=
  ⟨(BaseChange p f '' A)ᶜ, ((theorem_4_2_5 p f hp).isClosedMap A ha).isOpen_compl,
    ht, fun z hz hn => hn ⟨z,hz,rfl⟩⟩
abbrev ExcludingPullbackNeighborhood := @figure_4_7

theorem corollary_4_2_6_maps {f : X → Y} {g : T → Z} (hf : IsProperMap f)
    (hg : IsProperMap g) : IsProperMap (Prod.map f g) := hf.prodMap hg
abbrev ProperProduct := @corollary_4_2_6_maps

theorem corollary_4_2_6_spaces [CompactSpace X] [CompactSpace Y] : CompactSpace (X × Y) :=
  inferInstance
abbrev CompactProduct := @corollary_4_2_6_spaces

def p075_l05 (f : C(X,Y)) (T : Type*) [TopologicalSpace T] :
    X × T ≃ₜ FiberProduct (⟨Prod.fst, continuous_fst⟩ : C(Y × T,Y)) f where
  toFun z := ⟨((f z.1, z.2), z.1), rfl⟩
  invFun w := (w.val.2, w.val.1.2)
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext (Prod.ext w.property.symm rfl) rfl)
  continuous_toFun := (((f.continuous.comp continuous_fst).prodMk continuous_snd).prodMk
    continuous_fst).subtype_mk _
  continuous_invFun := continuous_subtype_val.snd.prodMk continuous_subtype_val.fst.snd
abbrev ProductAsPullback := @p075_l05

def cube (n : ℕ) (r : ℝ) := {x : Rn n | ∀ i, x i ∈ Icc (-r) r}

theorem p075_l17 {n : ℕ} {K : Set (Rn n)} (h : Bornology.IsBounded K) :
    ∃ r > 0, K ⊆ cube n r := by
  obtain ⟨r,hr,hs⟩ := h.subset_ball_lt 0 0
  refine ⟨r,hr,fun x hx i => ?_⟩
  have ht : ‖x‖ < r := by simpa using Metric.mem_ball.mp (hs hx)
  have hi := (PiLp.norm_apply_le x i).trans ht.le
  rw [Real.norm_eq_abs, abs_le] at hi
  exact hi
abbrev BoundedInsideCube := @p075_l17

def p075_l18 (n : ℕ) (r : ℝ) : ↥(cube n r) ≃ₜ (Fin n → Icc (-r) r) :=
  let e : Rn n ≃L[ℝ] (Fin n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  { toFun := fun x i => ⟨x.val i,x.property i⟩
    invFun := fun f => ⟨e.symm (fun i => (f i).val),fun i => (f i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_pi fun i =>
      ((continuous_apply i).comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i))).subtype_mk _ }
abbrev CubeAsIntervals := p075_l18

theorem p075_l18_compact (n : ℕ) (r : ℝ) : IsCompact (cube n r) :=
  isCompact_iff_compactSpace.mpr (p075_l18 n r).symm.compactSpace
abbrev CompactCube := p075_l18_compact

theorem corollary_4_2_7 {n : ℕ} (K : Set (Rn n)) :
    CompactSpace K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  isCompact_iff_compactSpace.symm.trans Metric.isCompact_iff_isClosed_bounded
abbrev EuclideanHeineBorel := @corollary_4_2_7

theorem exercise_4_2_76 {f : X → Y} (hf : IsProperMap f) :
    Continuous (OnePoint.map f) ∧ (∀ x : X, OnePoint.map f x = f x) ∧
      OnePoint.map f OnePoint.infty = OnePoint.infty := by
  refine ⟨OnePoint.continuous_map hf.continuous ?_, fun _ => rfl, rfl⟩
  intro s hs
  obtain ⟨K, ⟨hc, hk⟩, h⟩ := Filter.hasBasis_coclosedCompact.mem_iff.mp hs
  exact Filter.hasBasis_coclosedCompact.mem_iff.mpr
    ⟨f ⁻¹' K, ⟨hc.preimage hf.continuous, hf.isCompact_preimage hk⟩, preimage_mono h⟩
abbrev ExtendProperMap := @exercise_4_2_76

end Laures.ABasicCourseInTopology.Chapter04
