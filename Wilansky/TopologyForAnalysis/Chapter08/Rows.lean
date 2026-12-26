import Wilansky.TopologyForAnalysis.Chapter08.LineModels
import Wilansky.TopologyForAnalysis.Chapter06.BinaryCodes
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter05

abbrev Rows := ℕ × OnePoint ℕ

private theorem openRows (U : Set Rows) :
    IsOpen U ↔ ∀ i : ℕ, (i,∞) ∈ U → ∃ N : ℕ, ∀ n ≥ N, (i,↑n) ∈ U := by
  constructor
  · intro opened i hit
    have limit := (continuous_iff_from_nat (Prod.mk i : OnePoint ℕ → Rows)).mp
      (continuous_const.prodMk continuous_id)
    exact eventually_atTop.mp (limit.eventually (opened.mem_nhds hit))
  · intro tails
    apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨i,p⟩ hit
    let V := (Prod.mk i : OnePoint ℕ → Rows) ⁻¹' U
    have openV : IsOpen V := by
      refine (p158_l09 _).mpr ⟨isOpen_discrete _,fun member => ?_⟩
      obtain ⟨N,tail⟩ := tails i member
      apply Set.Finite.isCompact
      apply (finite_Iio N).subset
      intro n missing
      exact mem_Iio.mpr (lt_of_not_ge fun large => missing (tail n large))
    refine ⟨{i} ×ˢ V,?_,(isOpen_discrete _).prod openV,rfl,hit⟩
    rintro ⟨j,q⟩ ⟨equal,inside⟩
    change j = i at equal
    subst j
    exact inside

private def skipLimit (p : Rows) : Rows :=
  p.2.elim (p.1+1,∞) fun n => match n with
    | 0 => (0,↑p.1)
    | k+1 => (p.1+1,↑k)

private theorem skipLimitFacts : IsEmbedding skipLimit ∧
    range skipLimit = {(0,∞)}ᶜ := by
  let back (p : Rows) : Rows := match p.1 with
    | 0 => (p.2.elim 0 id,↑(0 : ℕ))
    | i+1 => (i,p.2.map Nat.succ)
  have inverse : Function.LeftInverse back skipLimit := by
    rintro ⟨i,p⟩
    induction p using OnePoint.rec with
    | infty => rfl
    | coe n => cases n <;> rfl
  have returns (p : Rows) (away : p ≠ (0,∞)) : skipLimit (back p) = p := by
    obtain ⟨i,q⟩ := p
    cases i <;> induction q using OnePoint.rec <;> first | rfl | exact (away rfl).elim
  have missing (p : Rows) : skipLimit p ≠ (0,∞) := by
    obtain ⟨i,q⟩ := p
    induction q using OnePoint.rec with
    | infty => simp [skipLimit]
    | coe n => cases n <;> simp [skipLimit]
  refine ⟨?_,Subset.antisymm (by rintro _ ⟨p,rfl⟩; exact missing p)
    (fun p away => ⟨back p,returns p away⟩)⟩
  apply IsOpenEmbedding.isEmbedding
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨continuous_def.mpr ?_,inverse.injective,?_⟩
  · intro U opened
    apply (openRows _).mpr
    intro i hit
    obtain ⟨N,tail⟩ := (openRows U).mp opened (i+1) hit
    refine ⟨N+1,?_⟩
    rintro (_|n) large
    · omega
    exact tail n (by omega)
  · intro U opened
    apply (openRows _).mpr
    rintro (_|i) ⟨p,inside,equal⟩
    · exact (missing p equal).elim
    have same : p = (i,∞) := (inverse p).symm.trans (congrArg back equal)
    obtain ⟨N,tail⟩ := (openRows U).mp opened i (same ▸ inside)
    exact ⟨N,fun n large => ⟨(i,↑(n+1)),tail _ (by omega),rfl⟩⟩

private def skipIsolated (p : Rows) : Rows :=
  if p.1 = 0 then (0,p.2.map Nat.succ) else p

private theorem skipIsolatedFacts : IsEmbedding skipIsolated ∧
    range skipIsolated = {(0,↑(0 : ℕ))}ᶜ := by
  let back (p : Rows) : Rows := if p.1 = 0 then (0,p.2.map Nat.pred) else p
  have inverse : Function.LeftInverse back skipIsolated := by
    rintro ⟨i,p⟩
    cases i <;> induction p using OnePoint.rec <;> rfl
  have missing (p : Rows) : skipIsolated p ≠ (0,↑(0 : ℕ)) := by
    obtain ⟨i,q⟩ := p
    cases i <;> induction q using OnePoint.rec <;> simp [skipIsolated]
  refine ⟨?_,Subset.antisymm (by rintro _ ⟨p,rfl⟩; exact missing p) ?_⟩
  · apply IsOpenEmbedding.isEmbedding
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨continuous_def.mpr ?_,inverse.injective,?_⟩
    · intro U opened
      apply (openRows _).mpr
      rintro (_|i) hit
      · obtain ⟨N,tail⟩ := (openRows U).mp opened 0 hit
        exact ⟨N,fun n large => tail (n+1) (by omega)⟩
      · exact (openRows U).mp opened (i+1) hit
    · intro U opened
      apply (openRows _).mpr
      rintro i ⟨p,inside,equal⟩
      have same : p = (i,∞) := inverse.injective (equal.trans
        (show (i,∞) = skipIsolated (i,∞) by cases i <;> rfl))
      obtain ⟨N,tail⟩ := (openRows U).mp opened i (same ▸ inside)
      cases i with
      | zero =>
        refine ⟨N+1,?_⟩
        rintro (_|n) large
        · omega
        exact ⟨_,tail n (by omega),rfl⟩
      | succ i => exact ⟨N,fun n large => ⟨_,tail n large,rfl⟩⟩
  · rintro ⟨i,p⟩ away
    refine ⟨back (i,p),?_⟩
    cases i with
    | succ i => rfl
    | zero =>
      induction p using OnePoint.rec with
      | infty => rfl
      | coe n => cases n <;> first | rfl | exact (away rfl).elim

private theorem puncturedRows (p : Rows) : Nonempty (Rows ≃ₜ ↥({p}ᶜ : Set Rows)) := by
  have move (q : Rows) (f : Rows → Rows) (facts : IsEmbedding f ∧ range f = {q}ᶜ)
      (h : Rows ≃ₜ Rows) (sends : h q = p) : Nonempty (Rows ≃ₜ ↥({p}ᶜ : Set Rows)) := by
    have equal : range (h ∘ f) = {p}ᶜ := by
      rw [range_comp,facts.2,← sends]
      ext y
      obtain ⟨x,rfl⟩ := h.surjective y
      rw [h.injective.mem_set_image]
      simp
    exact ⟨(h.isEmbedding.comp facts.1).toHomeomorph.trans (Homeomorph.setCongr equal)⟩
  obtain ⟨i,z⟩ := p
  let rows := (Equiv.swap 0 i).toHomeomorphOfDiscrete
  have row : rows 0 = i := Equiv.swap_apply_left _ _
  induction z using OnePoint.rec with
  | infty => exact move _ _ skipLimitFacts (rows.prodCongr (Homeomorph.refl _)) (Prod.ext row rfl)
  | coe n =>
    let cols := (Equiv.swap 0 n).toHomeomorphOfDiscrete
    exact move _ _ skipIsolatedFacts (rows.prodCongr cols.onePointCongr)
      (Prod.ext row (congrArg OnePoint.some (show cols 0 = n from Equiv.swap_apply_left _ _)))

private theorem rowsMetric : TopologicalSpace.MetrizableSpace Rows := by
  obtain ⟨_,embedding,_,_⟩ := example_8_1_3_discrete
  haveI := embedding.metrizableSpace
  infer_instance

theorem problem_8_1_208 :
    TopologicalSpace.MetrizableSpace Rows ∧ ¬ Homogeneous Rows ∧
      ∀ p q : Rows, Nonempty (NoPointExtension p ≃ₜ NoPointExtension q) := by
  refine ⟨rowsMetric,fun homogeneous => ?_,fun p q => ?_⟩
  · obtain ⟨h,equal⟩ := homogeneous (0,∞) (0,↑(0 : ℕ))
    have isolated : IsOpen ({(0,↑(0 : ℕ))} : Set Rows) :=
      (openRows _).mpr fun i hit => by simp at hit
    have preimage : h ⁻¹' {(0,↑(0 : ℕ))} = {(0,∞)} := by rw [← equal]; ext; simp
    have openLimit : IsOpen ({(0,∞)} : Set Rows) := by
      rw [← preimage]
      exact isolated.preimage h.continuous
    obtain ⟨N,tail⟩ := (openRows _).mp openLimit 0 rfl
    exact coe_ne_infty N (congrArg Prod.snd (mem_singleton_iff.mp (tail N le_rfl)))
  · obtain ⟨left⟩ := puncturedRows p
    obtain ⟨right⟩ := puncturedRows q
    exact ⟨(left.symm.trans right).onePointCongr⟩
abbrev NonhomogeneousMetricSpaceWithEquivalentPunctureExtensions := problem_8_1_208

theorem problem_8_4_104 :
    ∃ D : Set ℝ, ∃ e j : D → OnePoint Rows, HausdorffCompactification e ∧
      HausdorffCompactification j ∧ (range e)ᶜ = {∞} ∧ (range j)ᶜ = {∞,↑((0,∞) : Rows)} := by
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  haveI := rowsMetric
  letI := TopologicalSpace.metrizableSpaceMetric Rows
  obtain ⟨code,embedded⟩ := Chapter06.problem_6_6_205 Rows
  let h := (Rat.isEmbedding_coe_real.comp embedded).toHomeomorph.symm
  haveI : NoncompactSpace Rows := not_compactSpace_iff.mp fun compact =>
    not_compactSpace_iff.mpr (inferInstanceAs (NoncompactSpace ℕ))
      ((show Function.Surjective (Prod.fst : Rows → ℕ) from fun i => ⟨(i,∞),rfl⟩).compactSpace
        continuous_fst)
  let inc := ((↑) : Rows → OnePoint Rows)
  have dense : DenseRange skipLimit := by
    rw [DenseRange,skipLimitFacts.2]
    intro p
    by_cases same : p = (0,∞)
    · subst p
      apply mem_closure_iff.mpr
      intro U opened hit
      obtain ⟨N,tail⟩ := (openRows U).mp opened 0 hit
      exact ⟨(0,↑N),tail N le_rfl,fun equal => coe_ne_infty N (congrArg Prod.snd equal)⟩
    exact subset_closure same
  refine ⟨_,inc ∘ h,inc ∘ skipLimit ∘ h,
    ⟨⟨inferInstance,isOpenEmbedding_coe.isEmbedding.comp h.isEmbedding,
      denseRange_coe.comp h.surjective.denseRange continuous_coe⟩,inferInstance⟩,
    ⟨⟨inferInstance,isOpenEmbedding_coe.isEmbedding.comp (skipLimitFacts.1.comp h.isEmbedding),
      denseRange_coe.comp (dense.comp h.surjective.denseRange skipLimitFacts.1.continuous)
        continuous_coe⟩,inferInstance⟩,?_,?_⟩
  · rw [range_comp,h.surjective.range_eq,image_univ,← compl_infty,compl_compl]
  · rw [range_comp,range_comp,h.surjective.range_eq,image_univ,skipLimitFacts.2]
    ext z
    induction z using OnePoint.rec with
    | infty => simp [inc]
    | coe x => simp [inc,coe_injective.mem_set_image]
abbrev RealSubspaceWithSameAmbientOneAndTwoPointModels := problem_8_4_104

end Wilansky.TopologyForAnalysis.Chapter08
