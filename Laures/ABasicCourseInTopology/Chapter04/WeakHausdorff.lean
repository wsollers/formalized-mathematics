import Laures.ABasicCourseInTopology.Chapter04.GeneratedMaps

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def definition_4_5_10 (X : Type u) [TopologicalSpace X] : Prop :=
  LocalGeneration X ∧ IsClosed {p : KProd X X | firstK p = secondK p}
abbrev WeakDiagonal := definition_4_5_10

theorem p091_l06 [LocalGeneration X] [T2Space X] : WeakDiagonal X :=
  ⟨inferInstance, isClosed_eq firstContinuous secondContinuous⟩
abbrev HausdorffImpliesWeak := @p091_l06

theorem example_4_5_11 [LocallyCompactSpace X] : T2Space X ↔ WeakDiagonal X := by
  letI : LocalGeneration X := examples_4_5_2_local
  letI : LocalGeneration (X × X) := example_4_5_7
  refine ⟨fun _ => p091_l06 (X := X), fun h => (t2_iff_isClosed_diagonal (X := X)).mpr ?_⟩
  exact h.2.preimage (pairContinuous (X := X) (Y := X) (Z := X × X) continuous_fst continuous_snd)
abbrev LocalWeakSeparation := @example_4_5_11

theorem closedAgreement [LocalGeneration X] (hy : WeakDiagonal Y)
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g) : IsClosed {x | f x = g x} :=
  hy.2.preimage (pairContinuous hf hg)

theorem theorem_4_5_12_a (h : WeakDiagonal X) : T1Space X := by
  letI := h.1
  exact ⟨fun x => closedAgreement h continuous_id (continuous_const (y := x))⟩
abbrev WeakSingletons := @theorem_4_5_12_a

-- The hypothesis is failure of T1 because of Errata Laures-012.
theorem p091_l20_corrected (h : ¬ T1Space X) :
    ∃ a b : X, a ≠ b ∧ ¬ DiscreteTopology (↥({a,b} : Set X)) := by
  rw [t1Space_iff_exists_open, Pairwise] at h
  push Not at h
  obtain ⟨a,b,hab,h⟩ := h
  refine ⟨a,b,hab,fun hd => ?_⟩
  let x : ↥({a,b} : Set X) := ⟨a,Or.inl rfl⟩
  let y : ↥({a,b} : Set X) := ⟨b,Or.inr rfl⟩
  obtain ⟨U,ho,he⟩ := IsInducing.subtypeVal.isOpen_iff.mp (isOpen_discrete {x})
  have ha : x ∈ Subtype.val ⁻¹' U := by rw [he]; exact mem_singleton _
  have hb : y ∈ Subtype.val ⁻¹' U := h U ho ha
  rw [he] at hb
  exact hab (congrArg Subtype.val (mem_singleton_iff.mp hb).symm)
abbrev NonClosedPointPair := @p091_l20_corrected

theorem p091_l24 :
    {p : KProd (KHom X Y) (KHom X Y) | firstK p = secondK p} =
      ⋂ x : X, {p | runK (firstK p) x = runK (secondK p) x} := by
  ext p
  exact ⟨fun h => mem_iInter.mpr fun x => congrArg (fun f => runK f x) h,
    fun h => runInjective (ContinuousMap.ext (mem_iInter.mp h))⟩
abbrev MappingDiagonalByEvaluation := @p091_l24

private theorem weakByTests {J : Type u} {F : J → Type u} [∀ j, TopologicalSpace (F j)]
    [LocalGeneration X] (h : ∀ j, WeakDiagonal (F j)) (f : ∀ j, X → F j)
    (hc : ∀ j, Continuous (f j)) (he : ∀ x y, (∀ j, f j x = f j y) → x = y) :
    WeakDiagonal X := by
  refine ⟨inferInstance, ?_⟩
  have eq : {p : KProd X X | firstK p = secondK p} =
      ⋂ j, {p : KProd X X | f j (firstK p) = f j (secondK p)} := by
    ext p
    exact ⟨fun e => mem_iInter.mpr fun j => congrArg (f j) e,
      fun hp => he _ _ (mem_iInter.mp hp)⟩
  rw [eq]
  exact isClosed_iInter fun j => closedAgreement (h j) ((hc j).comp firstContinuous)
    ((hc j).comp secondContinuous)

theorem theorem_4_5_12_b (hy : WeakDiagonal Y) : WeakDiagonal (KHom X Y) :=
  weakByTests (F := fun _ : X => Y) (fun _ => hy) (fun x f => runK f x)
    (fun _ => applyK continuous_id continuous_const)
    (fun _ _ h => runInjective (ContinuousMap.ext h))
abbrev WeakMappingSpaces := @theorem_4_5_12_b

theorem theorem_4_5_12_c_subspace (hx : WeakDiagonal X) (M : Set X) :
    WeakDiagonal (KSpace M) := by
  refine ⟨inferInstance, ?_⟩
  let i := fun x : KSpace M => (forgetK x).val
  have hi : Continuous i := continuous_subtype_val.comp continuousForget
  have inj : Function.Injective i := Subtype.val_injective.comp forgetK.injective
  simpa only [Function.comp_apply, inj.eq_iff] using
    closedAgreement hx (hi.comp firstContinuous) (hi.comp secondContinuous)
abbrev WeakSubspaces := @theorem_4_5_12_c_subspace

variable {J : Type u} {F : J → Type u} [∀ j, TopologicalSpace (F j)]

theorem p091_l31 :
    {p : KProd (KSpace (∀ j, F j)) (KSpace (∀ j, F j)) | firstK p = secondK p} =
      ⋂ j, {p : KProd (KSpace (∀ j, F j)) (KSpace (∀ j, F j)) |
        forgetK (firstK p) j = forgetK (secondK p) j} := by
  ext p
  exact ⟨fun h => mem_iInter.mpr fun j => congrArg (fun x : KSpace (∀ j, F j) => forgetK x j) h,
    fun h => forgetK.injective (funext (mem_iInter.mp h))⟩
abbrev ProductDiagonalByProjection := @p091_l31

theorem theorem_4_5_12_c_product (h : ∀ j, WeakDiagonal (F j)) :
    WeakDiagonal (KSpace (∀ j, F j)) :=
  weakByTests h (fun j p => forgetK p j) (fun j => (continuous_apply j).comp continuousForget)
    (fun _ _ he => forgetK.injective (funext he))
abbrev WeakProducts := @theorem_4_5_12_c_product

private theorem weakPair (hx : WeakDiagonal X) (hy : WeakDiagonal Y) :
    WeakDiagonal (KProd X Y) := by
  refine ⟨inferInstance, ?_⟩
  have e : {p : KProd (KProd X Y) (KProd X Y) | firstK p = secondK p} =
      {p | firstK (firstK p) = firstK (secondK p)} ∩
      {p | secondK (firstK p) = secondK (secondK p)} := by
    ext p
    exact ⟨fun h => ⟨congrArg firstK h,congrArg secondK h⟩,
      fun h => forgetK.injective (Prod.ext h.1 h.2)⟩
  rw [e]
  exact (closedAgreement hx (firstContinuous.comp firstContinuous)
    (firstContinuous.comp secondContinuous)).inter
      (closedAgreement hy (secondContinuous.comp firstContinuous)
        (secondContinuous.comp secondContinuous))

theorem theorem_4_5_12_d (hx : WeakDiagonal X) (hy : WeakDiagonal Y) (hz : WeakDiagonal Z) :
    WeakDiagonal (KProd X Y) ∧ WeakDiagonal (KHom (KProd X Y) Z) ∧
    WeakDiagonal (KHom X (KHom Y Z)) ∧
    ∃ e : KHom (KProd X Y) Z ≃ₜ KHom X (KHom Y Z),
      ∀ f x y, runK (runK (e f) x) y = runK f (pairK x y) := by
  letI := hx.1
  letI := hy.1
  letI := hz.1
  exact ⟨weakPair hx hy, theorem_4_5_12_b hz, theorem_4_5_12_b (theorem_4_5_12_b hz),
    theorem_4_5_9 X Y Z, fun _ _ _ => rfl⟩
abbrev WeakExponentialLaw := @theorem_4_5_12_d

def swapK (p : KProd X Y) := pairK (secondK p) (firstK p)
theorem swapContinuous : Continuous (swapK (X := X) (Y := Y)) :=
  pairContinuous secondContinuous firstContinuous

theorem sumTest [∀ j, LocalGeneration (F j)] [LocalGeneration Y]
    (g : KProd (Σ j, F j) Y → Z)
    (hg : ∀ j, Continuous (fun p : KProd (F j) Y => g (pairK ⟨j,firstK p⟩ (secondK p)))) :
    Continuous g := by
  let a (j : J) := curryK (repack (⟨_,hg j⟩ : C(KProd (F j) Y,Z)))
  let b (s : Σ j, F j) := runK (a s.1) s.2
  have hb : Continuous b := continuous_sigma fun j => (runK (a j)).continuous
  exact (p090_l09 b).mp hb

def p091_l36 [∀ j, LocalGeneration (F j)] :
    KProd (Σ j, F j) (Σ j, F j) ≃ₜ (Σ i, Σ j, KProd (F i) (F j)) where
  toFun p := ⟨(firstK p).1, (secondK p).1, pairK (firstK p).2 (secondK p).2⟩
  invFun p := pairK ⟨p.1,firstK p.2.2⟩ ⟨p.2.1,secondK p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply sumTest
    intro i
    suffices h : Continuous (fun p : KProd (Σ j, F j) (F i) =>
        (⟨i,(firstK p).1,pairK (secondK p) (firstK p).2⟩ : Σ i, Σ j, KProd (F i) (F j))) from
      h.comp swapContinuous
    apply sumTest
    intro j
    exact continuous_sigmaMk.comp (continuous_sigmaMk.comp swapContinuous)
  continuous_invFun := continuous_sigma fun _ => continuous_sigma fun _ =>
    pairContinuous (continuous_sigmaMk.comp firstContinuous) (continuous_sigmaMk.comp secondContinuous)
abbrev ProductOfSums := @p091_l36

theorem theorem_4_5_12_e (h : ∀ j, WeakDiagonal (F j)) : WeakDiagonal (Σ j, F j) := by
  letI : ∀ j, LocalGeneration (F j) := fun j => (h j).1
  refine ⟨inferInstance, ?_⟩
  let e := p091_l36 (F := F)
  let D := {p : KProd (Σ j, F j) (Σ j, F j) | firstK p = secondK p}
  have hc : IsClosed (e.symm ⁻¹' D) := by
    apply isClosed_sigma_iff.mpr
    intro i
    apply isClosed_sigma_iff.mpr
    intro j
    change IsClosed {p : KProd (F i) (F j) |
      (⟨i, firstK p⟩ : Σ j, F j) = ⟨j, secondK p⟩}
    by_cases he : i = j
    · subst j
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using (h i).2
    · have hem : {p : KProd (F i) (F j) |
          (⟨i,firstK p⟩ : Σ j, F j) = ⟨j, secondK p⟩} = ∅ :=
        eq_empty_of_forall_notMem fun _ hp => he (congrArg Sigma.fst hp)
      rw [hem]
      exact isClosed_empty
  have preimage : e ⁻¹' (e.symm ⁻¹' D) = D := by
    ext p
    change e.symm (e p) ∈ D ↔ p ∈ D
    rw [e.symm_apply_apply]
  change IsClosed D
  rw [← preimage]
  exact hc.preimage e.continuous
abbrev WeakSums := @theorem_4_5_12_e

end Laures.ABasicCourseInTopology.Chapter04
