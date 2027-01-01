import Laures.ABasicCourseInTopology.Chapter09.GaussMaps

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Module Submodule Set Topology InnerProductSpace
open scoped InnerProductSpace Classical

variable {B : Type*} [TopologicalSpace B] {l m n k : ℕ}

abbrev PulledPlanes (f : C(B,Planes ℝ n k)) : B → Type := Pulled PlaneFiber f

lemma pulledPlanes (f : C(B,Planes ℝ n k)) : FixedRankVectorBundle (PulledPlanes f) ℝ k :=
  pulledBundle PlaneFiber f planeBundle f.continuous

theorem p205_l26 [CompactSpace B] [T2Space B] {V : B → Type*} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℝ (V b)] [TopologicalSpace (Σ b, V b)] (bundle : FixedRankVectorBundle V ℝ k) :
    ∃ threshold, ∀ n ≥ threshold, ∃ f : C(B,Planes ℝ n k), BundlesIsomorphic V (PulledPlanes f) := by
  obtain ⟨threshold,⟨g⟩⟩ := GaussMap.exists_of_compact bundle
  exact ⟨threshold,fun n large =>
    ⟨_,(g.spreadOut (Fin.castLEEmb large)).isomorphic bundle⟩⟩
abbrev BundlesHaveClassifyingMaps := @p205_l26

lemma continuousProjection : Continuous fun pair : Planes ℝ n k × Coord ℝ n =>
    Chapter05.projection pair.1 pair.2 := by
  have formula (pair : Planes ℝ n k × Coord ℝ n) : Chapter05.projection pair.1 pair.2 =
      ∑ i, pair.2 i • Chapter05.projection pair.1 (axes ℝ n i) := by
    have expansion := congrArg pair.1.val.starProjection
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr pair.2)
    rw [map_sum] at expansion
    refine expansion.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    rfl
  simp only [formula]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).smul
    ((continuous_apply (axes ℝ n i)).comp ((continuous_induced_dom :
      Continuous (Chapter05.projection : Planes ℝ n k → _)).comp continuous_fst))

lemma notTransverseIff (first second : Planes ℝ n k) : ¬ Disjoint first.val second.valᗮ ↔
    ∃ x : ↥(Metric.sphere (0 : Coord ℝ n) 1),
      Chapter05.projection first x.val = x.val ∧ Chapter05.projection second x.val = 0 := by
  constructor
  · intro fails
    have fails : ¬ ∀ x ∈ first.val, x ∈ second.valᗮ → x = 0 := fun all =>
      fails (Submodule.disjoint_def.mpr all)
    push Not at fails
    obtain ⟨x,inFirst,normal,nonzero⟩ := fails
    have unit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Coord ℝ n) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)]
    refine ⟨⟨_,unit⟩,Submodule.starProjection_eq_self_iff.mpr (first.val.smul_mem _ inFirst),?_⟩
    have member := second.valᗮ.smul_mem ‖x‖⁻¹ normal
    rw [← Submodule.ker_starProjection second.val] at member
    exact member
  · rintro ⟨x,inside,killed⟩ transverse
    have normal : x.val ∈ second.valᗮ := by
      rw [← Submodule.ker_starProjection second.val]
      exact killed
    have zero := Submodule.disjoint_def.mp transverse x.val
      (Submodule.starProjection_eq_self_iff.mp inside) normal
    have unit := mem_sphere_zero_iff_norm.mp x.property
    rw [zero,norm_zero] at unit
    exact zero_ne_one unit

-- Failure of transversality is witnessed on the compact unit sphere.
lemma transverseOpen :
    IsOpen {pair : Planes ℝ n k × Planes ℝ n k | Disjoint pair.1.val pair.2.valᗮ} := by
  letI : CompactSpace ↥(Metric.sphere (0 : Coord ℝ n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Coord ℝ n) 1)
  have vector : Continuous fun point : (Planes ℝ n k × Planes ℝ n k) ×
      ↥(Metric.sphere (0 : Coord ℝ n) 1) => point.2.val := continuous_snd.subtype_val
  have first := continuousProjection.comp (continuous_fst.fst.prodMk vector)
  have second := continuousProjection.comp (continuous_fst.snd.prodMk vector)
  have closed := (isClosed_eq first vector).inter (isClosed_eq second (continuous_const (y := (0 : Coord ℝ n))))
  have image := isClosedMap_fst_of_compactSpace _ closed
  rw [← isClosed_compl_iff]
  refine (congrArg IsClosed (Set.ext fun pair => ?_)).mp image
  · symm
    refine (notTransverseIff pair.1 pair.2).trans ⟨?_,?_⟩
    · rintro ⟨x,inside,killed⟩
      exact ⟨(pair,x),⟨inside,killed⟩,rfl⟩
    · rintro ⟨⟨_,x⟩,⟨inside,killed⟩,rfl⟩
      exact ⟨x,inside,killed⟩

lemma transverseIsomorphic (f g : C(B,Planes ℝ n k))
    (transverse : ∀ b, Disjoint (f b).val (g b).valᗮ) :
    BundlesIsomorphic (PulledPlanes f) (PulledPlanes g) := by
  refine isomorphicOfMap (pulledPlanes f) (pulledPlanes g)
    (fun b => p198_l04 (g b) (f b) (transverse b)) ?_
  refine intoPulled _ _ (pulledPlanes f).1 (continuous_induced_rng.mpr ?_)
  have second := g.continuous.comp (pulledPlanes f).1
  exact (second.prodMk (continuousProjection.comp
    (second.prodMk (GaussMap.ofMap f).continuous))).subtype_mk _

theorem p205_l29 [CompactSpace B] (f g : C(B,Planes ℝ n k)) (homotopic : f.Homotopic g) :
    BundlesIsomorphic (PulledPlanes f) (PulledPlanes g) := by
  obtain ⟨F⟩ := homotopic
  have joined := PreconnectedSpace.induction₂'
    (fun s t : unitInterval => BundlesIsomorphic (PulledPlanes (F.curry s)) (PulledPlanes (F.curry t)))
    (fun s => ?_) ⟨fun _ _ _ => BundlesIsomorphic.trans⟩ 0 1
  · have start : F.curry 0 = f := by ext1 b; exact F.apply_zero b
    have finish : F.curry 1 = g := by ext1 b; exact F.apply_one b
    rwa [start,finish] at joined
  · let fails := {pair : unitInterval × B | ¬ Disjoint (F (s,pair.2)).val (F (pair.1,pair.2)).valᗮ}
    have closed : IsClosed fails := by
      have pair : Continuous fun pair : unitInterval × B => (F (s,pair.2),F (pair.1,pair.2)) :=
        (F.continuous.comp (continuous_const.prodMk continuous_snd)).prodMk F.continuous
      exact (transverseOpen.preimage pair).isClosed_compl
    have away : s ∉ Prod.fst '' fails := by
      rintro ⟨⟨t,b⟩,bad,same⟩
      change t = s at same
      subst same
      exact bad (Submodule.orthogonal_disjoint _)
    filter_upwards [(isClosedMap_fst_of_compactSpace _ closed).isOpen_compl.mem_nhds away] with t good
    have same := transverseIsomorphic (F.curry s) (F.curry t) fun b =>
      by_contra fun bad => good ⟨(t,b),bad,rfl⟩
    exact ⟨same,same.symm⟩
abbrev HomotopicMapsPullBackIsomorphicBundles := @p205_l29

-- Add zero coordinates at the end.
def stabilize (larger : n ≤ m) : C(Planes ℝ n k,Planes ℝ m k) :=
  ((GaussMap.ofMap (ContinuousMap.id _)).spreadOut (Fin.castLEEmb larger)).classify
    (pulledPlanes (ContinuousMap.id _))

lemma stabilizeValue (larger : n ≤ m) (plane : Planes ℝ n k) :
    (stabilize larger plane).val = plane.val.map (spread (Fin.castLEEmb larger)) := by
  change LinearMap.range (spread (Fin.castLEEmb larger) ∘ₗ plane.val.subtype) = _
  rw [LinearMap.range_comp,Submodule.range_subtype]

lemma stabilizeClassify {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [TopologicalSpace (Σ b, V b)] (bundle : FixedRankVectorBundle V ℝ k) (g : GaussMap V n)
    (larger : n ≤ m) : (stabilize larger).comp (g.classify bundle) =
      (g.spreadOut (Fin.castLEEmb larger)).classify bundle := by
  ext1 b
  apply Subtype.ext
  refine (stabilizeValue larger _).trans ?_
  exact (LinearMap.range_comp _ _).symm

lemma stabilizeIsomorphic (f : C(B,Planes ℝ n k)) (larger : n ≤ m) :
    BundlesIsomorphic (PulledPlanes f) (PulledPlanes ((stabilize larger).comp f)) := by
  have same := ((GaussMap.ofMap f).spreadOut (Fin.castLEEmb larger)).isomorphic (pulledPlanes f)
  rwa [← stabilizeClassify,GaussMap.classifyOfMap] at same

def lateSlots (gap : ℕ) (room : gap + m ≤ l) : Fin m ↪ Fin l where
  toFun i := ⟨gap+i,by omega⟩
  inj' i j same := Fin.ext (by have := congrArg Fin.val same; change gap+i.val = gap+j.val at this; omega)

lemma earlyLate (gap : ℕ) (room : gap + m ≤ l) (small : n ≤ gap) (larger : n ≤ l) :
    Disjoint (range (Fin.castLEEmb larger)) (range (lateSlots gap room)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,same⟩
  have values : gap + j.val = i.val := congrArg Fin.val same
  omega

-- Uniqueness holds after enlarging the ambient space; at one fixed stage it can fail.
theorem p205_l30 (f : C(B,Planes ℝ n k)) (g : C(B,Planes ℝ m k))
    (same : BundlesIsomorphic (PulledPlanes f) (PulledPlanes g)) :
    ∃ threshold, ∀ l ≥ threshold, ∀ (first : n ≤ l) (second : m ≤ l),
      ((stabilize first).comp f).Homotopic ((stabilize second).comp g) := by
  obtain ⟨e,forward,_⟩ := same
  refine ⟨max n m + m,fun l large first second => ?_⟩
  let source := GaussMap.ofMap f
  let target := (GaussMap.ofMap g).compose e forward
  have sourceMap : source.classify (pulledPlanes f) = f := GaussMap.classifyOfMap f _
  have targetMap : target.classify (pulledPlanes f) = g :=
    (GaussMap.classifyCompose _ (pulledPlanes g) e forward _).trans (GaussMap.classifyOfMap g _)
  have moved := GaussMap.segmentHomotopic (pulledPlanes f) source target (Fin.castLEEmb first)
    (lateSlots (max n m) large) (earlyLate _ _ (le_max_left _ _) _)
  have returned := GaussMap.segmentHomotopic (pulledPlanes f) target target (Fin.castLEEmb second)
    (lateSlots (max n m) large) (earlyLate _ _ (le_max_right _ _) _)
  have joined := moved.trans returned.symm
  rwa [← stabilizeClassify,← stabilizeClassify,sourceMap,targetMap] at joined
abbrev ClassifyingMapsUniqueUpToHomotopy := @p205_l30

def StableMaps (B : Type*) [TopologicalSpace B] (k : ℕ) := Σ n : ℕ, C(B,Planes ℝ n k)

def StablyHomotopic (f g : StableMaps B k) : Prop :=
  ∃ (l : ℕ) (first : f.1 ≤ l) (second : g.1 ≤ l),
    ((stabilize first).comp f.2).Homotopic ((stabilize second).comp g.2)

lemma stablyHomotopicIff [CompactSpace B] (f g : StableMaps B k) :
    StablyHomotopic f g ↔ BundlesIsomorphic (PulledPlanes f.2) (PulledPlanes g.2) := by
  constructor
  · rintro ⟨l,first,second,homotopic⟩
    exact ((stabilizeIsomorphic f.2 first).trans (p205_l29 _ _ homotopic)).trans
      (stabilizeIsomorphic g.2 second).symm
  · intro same
    obtain ⟨threshold,joined⟩ := p205_l30 f.2 g.2 same
    exact ⟨max threshold (max f.1 g.1),by omega,by omega,joined _ (le_max_left _ _) _ _⟩

instance stableSetoid (B : Type*) [TopologicalSpace B] [CompactSpace B] (k : ℕ) :
    Setoid (StableMaps B k) where
  r := StablyHomotopic
  iseqv := {
    refl f := (stablyHomotopicIff f f).mpr .refl
    symm same := (stablyHomotopicIff _ _).mpr ((stablyHomotopicIff _ _).mp same).symm
    trans first second := (stablyHomotopicIff _ _).mpr
      (((stablyHomotopicIff _ _).mp first).trans ((stablyHomotopicIff _ _).mp second)) }

structure RankBundle (B : Type*) [TopologicalSpace B] (k : ℕ) where
  fiber : B → Type
  [group : ∀ b, AddCommGroup (fiber b)]
  [module : ∀ b, Module ℝ (fiber b)]
  [topology : TopologicalSpace (Σ b, fiber b)]
  locallyLinear : FixedRankVectorBundle fiber ℝ k

attribute [instance] RankBundle.group RankBundle.module RankBundle.topology

instance bundleSetoid (B : Type*) [TopologicalSpace B] (k : ℕ) : Setoid (RankBundle B k) where
  r V W := BundlesIsomorphic V.fiber W.fiber
  iseqv := ⟨fun _ => .refl,.symm,.trans⟩

def pullbackClass [CompactSpace B] :
    Quotient (stableSetoid B k) → Quotient (bundleSetoid B k) :=
  Quotient.map (fun f => ⟨PulledPlanes f.2,pulledPlanes f.2⟩) fun f g same =>
    (stablyHomotopicIff f g).mp same

theorem p205_l31 [CompactSpace B] [T2Space B] :
    Function.Bijective (pullbackClass : Quotient (stableSetoid B k) → Quotient (bundleSetoid B k)) := by
  constructor
  · rintro ⟨f⟩ ⟨g⟩ same
    exact Quotient.sound ((stablyHomotopicIff f g).mpr (Quotient.exact same))
  · rintro ⟨V⟩
    obtain ⟨n,classifies⟩ := p205_l26 V.locallyLinear
    obtain ⟨f,same⟩ := classifies n le_rfl
    exact ⟨Quotient.mk _ ⟨n,f⟩,Quotient.sound same.symm⟩
abbrev StableClassesClassifyBundles := @p205_l31

end Laures.ABasicCourseInTopology.Chapter09
