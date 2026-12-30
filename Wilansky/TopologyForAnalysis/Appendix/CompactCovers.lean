import Wilansky.TopologyForAnalysis.Chapter08.SeparationTests
import Wilansky.TopologyForAnalysis.Chapter10.Refinements

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter05 Chapter08 Chapter10
universe u
variable {X : Type u} [TopologicalSpace X]

-- Every neighborhood of the first right-hand point covers the entire stage.
-- The bonding map shifts the right-hand points out of the inverse limit.
private def stageTopology : TopologicalSpace (ℕ ⊕ ℕ) where
  IsOpen U := ∀ k, Sum.inr k ∈ U →
    (∀ j, Sum.inl j ∈ U) ∧ ∀ j ≥ k, Sum.inr j ∈ U
  isOpen_univ _ _ := ⟨fun _ => trivial,fun _ _ => trivial⟩
  isOpen_inter _ _ left right k hit :=
    ⟨fun j => ⟨(left k hit.1).1 j,(right k hit.2).1 j⟩,
      fun j le => ⟨(left k hit.1).2 j le,(right k hit.2).2 j le⟩⟩
  isOpen_sUnion _ opened k hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact ⟨fun j => subset_sUnion_of_mem member ((opened U member k inside).1 j),
      fun j le => subset_sUnion_of_mem member ((opened U member k inside).2 j le)⟩

theorem p354_l112 : ∃ (Y : Type) (_ : TopologicalSpace Y), CompactSpace Y ∧
    ∃ f : Y → Y, Continuous f ∧ ¬ IsCompact {s : ℕ → Y | ∀ n, f (s (n+1)) = s n} := by
  letI := stageTopology
  let f : ℕ ⊕ ℕ → ℕ ⊕ ℕ := Sum.map id Nat.succ
  refine ⟨ℕ ⊕ ℕ,stageTopology,p100_l50.mpr ?_,f,continuous_def.mpr ?_,?_⟩
  · intro ι U opened covers
    obtain ⟨i,hit⟩ := mem_iUnion.mp (covers (mem_univ (Sum.inr 0)))
    refine ⟨{i},fun y _ => mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,?_⟩⟩
    cases y with
    | inl j => exact (opened i 0 hit).1 j
    | inr j => exact (opened i 0 hit).2 j (Nat.zero_le j)
  · intro U opened k hit
    exact ⟨(opened (k+1) hit).1,fun j le => (opened (k+1) hit).2 (j+1) (Nat.succ_le_succ le)⟩
  · intro compact
    let V (k : ℕ) := {s : ℕ → ℕ ⊕ ℕ | s 0 = Sum.inl k}
    have opened (k) : IsOpen (V k) := by
      have single : IsOpen ({Sum.inl k} : Set (ℕ ⊕ ℕ)) := by
        intro j impossible
        cases (show (Sum.inr j : ℕ ⊕ ℕ) = Sum.inl k from impossible)
      have evaluation : Continuous (fun s : ℕ → ℕ ⊕ ℕ => s 0) := continuous_apply 0
      exact single.preimage evaluation
    have cover : {s : ℕ → ℕ ⊕ ℕ | ∀ n, f (s (n+1)) = s n} ⊆ ⋃ k, V k := by
      intro s coherent
      have impossible (k n : ℕ) : s n ≠ Sum.inr k := by
        induction k generalizing n with
        | zero =>
          rw [← coherent n]
          cases s (n+1) <;> simp [f]
        | succ k ih =>
          rw [← coherent n]
          cases h : s (n+1) with
          | inl j => simp [f]
          | inr j =>
            have ne : j ≠ k := fun same => ih (n+1) (same ▸ h)
            simp [f,ne]
      cases h : s 0 with
      | inl k => exact mem_iUnion.mpr ⟨k,h⟩
      | inr k => exact (impossible k 0 h).elim
    obtain ⟨indices,finiteCover⟩ := compact.elim_finite_subcover V opened cover
    obtain ⟨k,missing⟩ := indices.finite_toSet.exists_notMem
    obtain ⟨j,chosen,hit⟩ := mem_iUnion₂.mp (finiteCover
      (show (fun _ : ℕ => Sum.inl k) ∈ {s : ℕ → ℕ ⊕ ℕ | ∀ n, f (s (n+1)) = s n}
        from fun _ => rfl))
    change (Sum.inl k : ℕ ⊕ ℕ) = Sum.inl j at hit
    exact missing ((Sum.inl.inj hit).symm ▸ chosen)
abbrev CompactStagesWithNoncompactInverseLimit := p354_l112

theorem p354_l117 : @T0Space ℕ initialSegments ∧
    (∀ t : TopologicalSpace ℕ, initialSegments ≤ t → @T0Space ℕ t → t = initialSegments) ∧
    ¬ @CompactSpace ℕ initialSegments := by
  have basic (n : ℕ) : IsOpen[initialSegments] (Iic n) :=
    fun _ _ le member => le.trans member
  refine ⟨(@t0Space_iff_exists_isOpen_xor_mem ℕ initialSegments).mpr ?_,?_,?_⟩
  · intro m n different
    rcases lt_or_gt_of_ne different with less | more
    · exact ⟨Iic m,basic m,by simp [xor_iff_not_iff,less.not_ge]⟩
    · exact ⟨Iic n,basic n,by simp [xor_iff_not_iff,more.not_ge]⟩
  · intro t weaker separated
    have forced (n : ℕ) : IsOpen[t] (Iic n) := by
      obtain ⟨V,opened,distinguishes⟩ := (@t0Space_iff_exists_isOpen_xor_mem ℕ t).mp
        separated (Nat.ne_of_lt (Nat.lt_succ_self n))
      have down := weaker V opened
      have pair : n ∈ V ∧ n+1 ∉ V := by
        rw [xor_iff_not_iff] at distinguishes
        have h := down n (n+1) (Nat.le_succ n)
        tauto
      have same : V = Iic n := by
        ext m
        exact ⟨fun member => mem_Iic.mpr (le_of_not_gt fun later =>
          pair.2 (down (n+1) m (Nat.succ_le_of_lt later) member)),
          fun le => down m n (mem_Iic.mp le) pair.1⟩
      exact same ▸ opened
    apply le_antisymm _ weaker
    intro V opened
    apply (@isOpen_iff_forall_mem_open ℕ t V).mpr
    exact fun n hit => ⟨Iic n,fun m le => opened m n le hit,forced n,mem_Iic.mpr le_rfl⟩
  · intro compact
    exact problem_8_5_103_counterexample.2.2 (@p100_l53 ℕ initialSegments compact).1
abbrev MinimalKolmogorovNeedNotBeCompact := p354_l117

theorem p355_l35 [T2Space X] [CountablyCompactSpace X]
    (metacompact : ∀ U : Set (Set X), (∀ A ∈ U, IsOpen A) → ⋃₀ U = univ →
      ∃ V : Set (Set X), RefinesCover V U ∧ (∀ A ∈ V, IsOpen A) ∧
        ∀ x : X, {A : V | x ∈ A.val}.Finite) : CompactSpace X := by
  classical
  apply p100_l50.mpr
  intro ι U opened covers
  obtain ⟨V,refines,regular,few⟩ := metacompact (range U)
    (by rintro _ ⟨i,rfl⟩; exact opened i) (by rw [sUnion_range]; exact eq_univ_of_univ_subset covers)
  have parents (A : V) : ∃ i, A.val ⊆ U i := by
    obtain ⟨_,⟨i,rfl⟩,inside⟩ := refines.2.2 _ A.property
    exact ⟨i,inside⟩
  choose parent inside using parents
  by_contra failure
  -- Pick each new point outside every refinement member already visited.
  let avoid (x y : X) := ∀ A : V, x ∈ A.val → y ∉ A.val
  have step (s : Finset X) (_ : ∀ x ∈ s, True) : ∃ y, True ∧ ∀ x ∈ s, avoid x y := by
    have finite := s.finite_toSet.biUnion fun x _ => few x
    obtain ⟨y,_,outside⟩ := not_subset.mp (show ¬ univ ⊆ ⋃ i ∈ finite.toFinset.image parent, U i
      from fun cover => failure ⟨_,cover⟩)
    refine ⟨y,trivial,fun x member A hit next => outside (mem_iUnion₂.mpr
      ⟨parent A,Finset.mem_image_of_mem parent ?_,inside A next⟩)⟩
    exact finite.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨x,member,hit⟩)
  obtain ⟨points,_,avoids⟩ := exists_seq_of_forall_finset_exists (fun _ => True) avoid step
  obtain ⟨x,_,cluster⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt
    points (Eventually.of_forall fun _ => mem_univ _)
  obtain ⟨A,member,hit⟩ := mem_sUnion.mp (show x ∈ ⋃₀ V by rw [refines.1]; trivial)
  have often := mapClusterPt_iff_frequently.mp cluster A ((regular A member).mem_nhds hit)
  obtain ⟨m,first⟩ := often.exists
  obtain ⟨n,second,later⟩ := (often.and_eventually (eventually_gt_atTop m)).exists
  exact avoids m n later ⟨A,member⟩ first second
abbrev MetacompactCountablyCompactHausdorffCompact := @p355_l35

end Wilansky.TopologyForAnalysis.Appendix
