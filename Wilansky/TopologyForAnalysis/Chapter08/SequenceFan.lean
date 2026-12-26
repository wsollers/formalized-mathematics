import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Wilansky.TopologyForAnalysis.Chapter08.InfinityLimits

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Filter Topology Chapter04

private abbrev Ends := Option (ℕ × ↥((range (eta (X := ℕ)))ᶜ))
private def Fan := ℕ ⊕ Ends
private def leaf : ℕ → Fan := Sum.inl
private def endPoint : Ends → Fan := Sum.inr

private def endsFilter : Ends → Filter ℕ
  | none => atTop
  | some (_,z) => comap eta (𝓝 z.val)

private instance fanTopology : TopologicalSpace Fan where
  IsOpen U := ∀ e, endPoint e ∈ U → leaf ⁻¹' U ∈ endsFilter e
  isOpen_univ _ _ := univ_mem
  isOpen_inter _ _ left right e hit := inter_mem (left e hit.1) (right e hit.2)
  isOpen_sUnion family opened e hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact mem_of_superset (opened U member e inside)
      (preimage_mono (subset_sUnion_of_mem member))

private theorem leafInjective : Function.Injective leaf := fun _ _ same => Sum.inl.inj same

private theorem fanBasic (e : Ends) {A : Set ℕ} (near : A ∈ endsFilter e) :
    insert (endPoint e) (leaf '' A) ∈ 𝓝 (endPoint e) := by
  refine IsOpen.mem_nhds ?_ (mem_insert _ _)
  rintro d (equal | ⟨n,_,equal⟩)
  · have same : d = e := Sum.inr.inj equal
    subst d
    exact mem_of_superset near fun n hit => Or.inr (mem_image_of_mem _ hit)
  · cases equal

private theorem fanSeparated : T1Space Fan := by
  constructor
  intro p
  apply isOpen_compl_iff.mp
  intro e away
  change ℕ ⊕ Ends at p
  cases p with
  | inr d => exact mem_of_superset univ_mem fun n _ impossible => by cases impossible
  | inl m =>
    cases e with
    | none =>
      exact mem_of_superset (eventually_gt_atTop m) fun n later equal =>
        later.ne (leafInjective equal).symm
    | some pair =>
      have outside : pair.2.val ∉ ({eta m} : Set (Beta ℕ)) :=
        fun equal => pair.2.property ⟨m,Eq.symm equal⟩
      exact mem_comap.mpr ⟨_,isOpen_compl_singleton.mem_nhds outside,
        fun n avoids equal => avoids (congrArg eta (leafInjective equal))⟩

private theorem eventuallyFixed {u : ℕ → Fan} {x : Fan} (different : x ≠ endPoint none)
    (limit : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, u n = x := by
  change ℕ ⊕ Ends at x
  cases x with
  | inl m =>
    have opened : IsOpen ({leaf m} : Set Fan) := by intro _ impossible; cases impossible
    exact limit.eventually (opened.mem_nhds rfl)
  | inr e =>
    cases e with
    | none => exact (different rfl).elim
    | some pair =>
      let e := some pair
      by_contra missing
      have often : ∃ᶠ n in atTop, u n ≠ endPoint e := not_eventually.mp missing
      obtain ⟨indices,rises,values⟩ := extraction_of_frequently_atTop
        (often.and_eventually (limit.eventually (fanBasic e univ_mem)))
      choose sequence _ equal using fun n =>
        (mem_insert_iff.mp (values n).2).resolve_left (values n).1
      apply theorem_8_3_2_b pair.2.property sequence
      apply tendsto_def.mpr
      intro U near
      have tail := (limit.comp rises.tendsto_atTop).eventually
        (fanBasic e (show eta ⁻¹' U ∈ endsFilter e from preimage_mem_comap near))
      filter_upwards [tail] with n hit
      obtain ⟨m,member,same⟩ := (mem_insert_iff.mp hit).resolve_left (values n).1
      change sequence n ∈ eta ⁻¹' U
      rw [← leafInjective (same.trans (equal n).symm)]
      exact member

private theorem uniqueFan : UniqueSequences Fan := by
  haveI := fanSeparated
  have forced {u : ℕ → Fan} {x y : Fan} (first : Tendsto u atTop (𝓝 x))
      (second : Tendsto u atTop (𝓝 y)) (ordinary : x ≠ endPoint none) : x = y := by
    by_contra different
    obtain ⟨_,same,away⟩ := ((eventuallyFixed ordinary first).and
      (second.eventually (isOpen_compl_singleton.mem_nhds
        (show y ∉ ({x} : Set Fan) from Ne.symm different)))).exists
    exact away same
  intro u x y first second
  by_cases left : x = endPoint none
  · by_cases right : y = endPoint none
    · exact left.trans right.symm
    exact (forced second first right).symm
  exact forced first second left

-- A new copy of every free limit occurs on every level. Compactness
-- bounds the levels, while closedness would require all of them.
private theorem finiteTrace {K : Set Fan} (closed : IsClosed K) (compact : IsCompact K) :
    (leaf ⁻¹' K).Finite := by
  let A := leaf ⁻¹' K
  suffices closure (eta '' A) ⊆ range eta by
    have equality : closure (eta '' A) = eta '' A := by
      apply Subset.antisymm _ subset_closure
      intro z hit
      obtain ⟨n,rfl⟩ := this hit
      have member : n ∈ closure A := by
        rw [etaEmbedding.closure_eq_preimage_closure_image]; exact hit
      exact mem_image_of_mem _ ((isClosed_discrete A).closure_subset member)
    exact (etaEmbedding.isCompact_iff.mpr (equality ▸ isClosed_closure.isCompact)).finite_of_discrete
  intro z adherent
  by_contra outside
  let point (i : ℕ) := endPoint (some (i,⟨z,outside⟩))
  have required (i : ℕ) : point i ∈ K := by
    by_contra missing
    have near : leaf ⁻¹' Kᶜ ∈ comap eta (𝓝 z) :=
      closed.isOpen_compl (some (i,⟨z,outside⟩)) missing
    obtain ⟨U,around,inside⟩ := mem_comap.mp near
    obtain ⟨_,hit,n,member,rfl⟩ := mem_closure_iff_nhds.mp adherent U around
    exact inside hit member
  let level : Fan → ℕ := Sum.elim (fun _ => 0) (fun e => (e.map Prod.fst).getD 0)
  let cover (i : ℕ) := {x | level x = i ∨ x ∈ range leaf}
  have opened (i : ℕ) : IsOpen (cover i) :=
    fun _ _ => mem_of_superset univ_mem fun n _ => Or.inr (mem_range_self n)
  obtain ⟨indices,all⟩ := compact.elim_finite_subcover cover opened
    (fun x _ => mem_iUnion.mpr ⟨level x,Or.inl rfl⟩)
  apply infinite_univ (α := ℕ)
  apply indices.finite_toSet.subset
  intro i _
  obtain ⟨j,chosen,equal | ⟨n,impossible⟩⟩ := mem_iUnion₂.mp (all (required i))
  · exact (show i = j from equal).symm ▸ chosen
  · cases impossible

open OnePoint in
theorem problem_8_1_207 : UniqueSequences Fan ∧ ¬ UniqueSequences (OnePoint Fan) := by
    have ordinary : Tendsto leaf atTop (𝓝 (endPoint none)) := by
      apply tendsto_nhds.mpr
      exact fun U opened hit => opened none hit
    have escapes : Tendsto (fun n => (↑(leaf n) : OnePoint Fan)) atTop (𝓝 ∞) := by
      apply tendsto_def.mpr
      intro U near
      obtain ⟨K,⟨closed,compact⟩,inside⟩ := hasBasis_nhds_infty.mem_iff.mp near
      rw [← compl_image_coe] at inside
      have avoids : (leaf ⁻¹' K)ᶜ ∈ (atTop : Filter ℕ) := by
        rw [← Nat.cofinite_eq_atTop,mem_cofinite,compl_compl]; exact finiteTrace closed compact
      refine mem_of_superset avoids fun n outside => inside fun hit => outside ?_
      change leaf n ∈ K
      exact coe_injective.mem_set_image.mp hit
    exact ⟨uniqueFan,fun unique => coe_ne_infty _
      (unique _ _ _ (continuous_coe.continuousAt.tendsto.comp ordinary) escapes)⟩
abbrev UniqueSequentialLimitsCanFailAfterOnePointExtension := problem_8_1_207

end Wilansky.TopologyForAnalysis.Chapter08
