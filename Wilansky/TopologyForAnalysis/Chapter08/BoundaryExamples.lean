import Wilansky.TopologyForAnalysis.Chapter08.Escaping
import Wilansky.TopologyForAnalysis.Chapter08.Adjunctions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter05
variable {X : Type*} [TopologicalSpace X]

open Classical in
def restore (x y : X) : NoPointExtension x :=
  if different : y ≠ x then ↑(⟨y,different⟩ : ↥({x}ᶜ : Set X)) else ∞

-- Only what holds for every space is claimed because of Errata Wilansky-038.
theorem problem_8_1_121_puncture (x : X) :
    IsEmbedding (fun y : ↥({x}ᶜ : Set X) => restore x y.val) ∧
      Function.Bijective (restore x) := by
  have trace (y : ↥({x}ᶜ : Set X)) : restore x y.val = ↑y :=
    dif_pos (show y.val ≠ x from y.property)
  have special : restore x x = ∞ := dif_neg (not_not.mpr rfl)
  refine ⟨by rw [funext trace]; exact isOpenEmbedding_coe.isEmbedding,?_,?_⟩
  · intro y z same
    by_cases first : y = x
    · subst y
      by_contra different
      exact coe_ne_infty _ ((trace ⟨z,Ne.symm different⟩).symm.trans (same.symm.trans special))
    by_cases second : z = x
    · subst z
      exact (coe_ne_infty _ ((trace ⟨y,first⟩).symm.trans (same.trans special))).elim
    exact congrArg Subtype.val (coe_injective
      ((trace ⟨y,first⟩).symm.trans (same.trans (trace ⟨z,second⟩))))
  · intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨x,special⟩
    | coe y => exact ⟨y.val,trace y⟩
abbrev NoPointExtensionPreservesPuncture := @problem_8_1_121_puncture

-- Compact subsets are closed, not only points because of Errata Wilansky-038.
theorem problem_8_1_121_corrected [T1Space X] (kc : CompactSetsClosed X) (x : X) :
    Continuous (restore x) := by
  let includeX := ((↑) : ↥({x}ᶜ : Set X) → NoPointExtension x)
  have regular : IsOpenEmbedding (Subtype.val : ↥({x}ᶜ : Set X) → X) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have trace (y : ↥({x}ᶜ : Set X)) : restore x y.val = includeX y :=
    dif_pos (show y.val ≠ x from y.property)
  have image (U : Set (NoPointExtension x)) (away : ∞ ∉ U) :
      restore x ⁻¹' U = Subtype.val '' (includeX ⁻¹' U) := by
    ext y
    constructor
    · intro member
      have different : y ≠ x := by
        rintro rfl
        exact away (by simpa [restore] using member)
      exact ⟨⟨y,different⟩,show includeX ⟨y,different⟩ ∈ U from
        (trace ⟨y,different⟩) ▸ (show restore x y ∈ U from member),rfl⟩
    · rintro ⟨y,hit,rfl⟩; rw [mem_preimage,trace]; exact hit
  apply continuous_def.mpr
  intro U opened
  by_cases infinity : ∞ ∈ U
  · apply isClosed_compl_iff.mp
    rw [← preimage_compl,image Uᶜ (not_not.mpr infinity)]
    exact kc _ ((((isOpen_iff_of_mem infinity).mp opened).2).image continuous_subtype_val)
  · rw [image U infinity]
    exact regular.isOpenMap _ (opened.preimage continuous_coe)
abbrev KCNoPointTopologyCoarser := @problem_8_1_121_corrected

theorem p172_l16_counterexample [CompactSpace X] [T2Space X] (x : X) :
    IsHomeomorph (restore x) := by
  let recover : NoPointExtension x ≃ₜ X :=
    equivOfIsEmbeddingOfRangeEq x Subtype.val IsEmbedding.subtypeVal Subtype.range_coe
  have same : restore x = recover.symm := by
    funext y
    apply recover.injective
    rw [recover.apply_symm_apply]
    by_cases different : y ≠ x
    · rw [restore,dif_pos different]; rfl
    · rw [restore,dif_neg different]; exact (not_not.mp different).symm
  rw [same]
  exact recover.symm.isHomeomorph
abbrev CompactHausdorffNoPointRestorationIsHomeomorphism := @p172_l16_counterexample

theorem problem_8_1_121_counterexample [T1Space X] [Infinite X] [CompactSpace X] :
    letI : TopologicalSpace (Option X) := cofiniteExtension X
    T1Space (Option X) ∧ ¬ Continuous (restore (none : Option X)) := by
  obtain ⟨one,_,embedding,dense⟩ := cofiniteExtensionFacts (X := X)
  letI : TopologicalSpace (Option X) := cofiniteExtension X
  let P := ({none}ᶜ : Set (Option X))
  have equality : range (Option.some : X → Option X) = P := by
    ext z; cases z <;> simp [P]
  haveI : CompactSpace P := isCompact_iff_compactSpace.mp
    (equality ▸ isCompact_range embedding.continuous)
  refine ⟨one,fun continuous => ?_⟩
  have openPoint := (theorem_8_1_1 (X := ↥P)).2.2.1 inferInstance
  obtain ⟨_,member,y,rfl⟩ := mem_closure_iff_nhds.mp (dense none) _
    ((openPoint.preimage continuous).mem_nhds (by simp [restore]))
  simpa [restore] using member
abbrev TOneAloneDoesNotEnsureCoarsening := @problem_8_1_121_counterexample

private def commonPoint : TopologicalSpace ℕ where
  IsOpen U := U.Nonempty → 0 ∈ U
  isOpen_univ _ := mem_univ _
  isOpen_inter _ _ left right := fun ⟨n,a,b⟩ => ⟨left ⟨n,a⟩,right ⟨n,b⟩⟩
  isOpen_sUnion family opened := by
    rintro ⟨n,member⟩
    obtain ⟨U,inFamily,hit⟩ := mem_sUnion.mp member
    exact mem_sUnion.mpr ⟨U,inFamily,opened U inFamily ⟨n,hit⟩⟩

private theorem commonPointFacts :
    letI : TopologicalSpace ℕ := commonPoint
    NoncompactSpace ℕ ∧ Hemicompact ℕ ∧ Dense ({0} : Set ℕ) := by
  letI : TopologicalSpace ℕ := commonPoint
  have finite (K : Set ℕ) (compact : IsCompact K) : K.Finite := by
    let U (n : ℕ) := ({0,n} : Set ℕ)
    obtain ⟨indices,covers⟩ := compact.elim_finite_subcover U
      (fun _ _ => Or.inl rfl) (fun x _ => mem_iUnion.mpr ⟨x,Or.inr rfl⟩)
    exact (indices.finite_toSet.insert 0).subset (by
      intro x member
      obtain ⟨n,hit,equal⟩ := mem_iUnion₂.mp (covers member)
      exact Or.imp id (fun same => (show x = n from same).symm ▸ hit) equal)
  refine ⟨not_compactSpace_iff.mp (fun compact => infinite_univ (finite _ isCompact_univ)),
    ⟨{K | IsClosed K ∧ IsCompact K},Countable.setOf_finite.mono
      (fun K member => finite K member.2),Subset.rfl,fun K member => ⟨K,member,Subset.rfl⟩⟩,?_⟩
  intro x
  exact mem_closure_iff.mpr fun U opened member => ⟨0,opened ⟨x,member⟩,rfl⟩

theorem problem_8_1_127_counterexample :
    letI : TopologicalSpace ℕ := commonPoint
    PreconnectedSpace (OnePoint ℕ) ∧ IsOpen ({0} : Set ℕ) ∧ IsCompact ({0} : Set ℕ) := by
  letI : TopologicalSpace ℕ := commonPoint
  obtain ⟨noncompact,_,dense⟩ := commonPointFacts
  refine ⟨problem_8_1_127_clopen.mpr ?_,fun _ => rfl,isCompact_singleton⟩
  intro S both compact
  by_contra nonempty
  have covers := closure_minimal (singleton_subset_iff.mpr
    (show (0 : ℕ) ∈ S from both.2 (nonempty_iff_ne_empty.mpr nonempty))) both.1
  exact (not_compactSpace_iff.mpr noncompact)
    (isCompact_univ_iff.mp ((eq_univ_of_forall fun x => covers (dense x)) ▸ compact))
abbrev CompactOpenSingletonInConnectedExtension := problem_8_1_127_counterexample

theorem problem_8_1_130_counterexample :
    letI : TopologicalSpace ℕ := commonPoint
    Hemicompact ℕ ∧ ¬ IsCompact (closure ({0} : Set ℕ)) ∧
      ¬ ∃ u : ℕ → ↥({0} : Set ℕ), Tendsto (fun n => OnePoint.some (u n)) atTop (𝓝 ∞) := by
  letI : TopologicalSpace ℕ := commonPoint
  obtain ⟨noncompact,hemi,dense⟩ := commonPointFacts
  refine ⟨hemi,by rw [dense.closure_eq,isCompact_univ_iff]; exact not_compactSpace_iff.mpr noncompact,?_⟩
  rintro ⟨u,limit⟩
  have opened := (theorem_8_1_1 (X := ↥({0} : Set ℕ))).2.2.1
    (isCompact_iff_compactSpace.mp isCompact_singleton)
  obtain ⟨n,equal⟩ := (limit.eventually (eventually_mem_set.2
    (opened.mem_nhds (x := ∞) rfl))).exists
  exact coe_ne_infty (u n) equal
abbrev AmbientEscapeCanFailInsideSubspace := problem_8_1_130_counterexample

end Wilansky.TopologyForAnalysis.Chapter08
