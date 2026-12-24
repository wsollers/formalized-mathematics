import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter01 Chapter02 Chapter03 Chapter04
variable {X : Type*} [TopologicalSpace X]

theorem problem_5_4_105_a [T2Space X] [CompactSpace X] [Infinite X] :
    @T1Space X .cofinite ∧ Continuous[inferInstance,.cofinite] (id : X → X) ∧
    Function.Injective (id : X → X) ∧ ¬ @IsEmbedding X X inferInstance .cofinite id := by
  refine ⟨p067_l08 _,continuous_id_of_le problem_4_1_5,Function.injective_id,?_⟩
  rintro ⟨⟨inducedEq⟩,_⟩
  have same := inducedEq.trans (@induced_id X .cofinite)
  apply p067_l26 X
  rw [← same]
  infer_instance
abbrev CompactInjectionIntoTOneNeedNotEmbed := @problem_5_4_105_a
theorem problem_5_4_105_b [T2Space X] [CompactSpace X] [Nontrivial X] :
    @RegularSpace X ⊤ ∧ Continuous[inferInstance,⊤] (id : X → X) ∧
    Function.Injective (id : X → X) ∧ ¬ @IsEmbedding X X inferInstance ⊤ id := by
  refine ⟨p068_l33 _,continuous_id_of_le le_top,Function.injective_id,?_⟩
  rintro ⟨⟨inducedEq⟩,_⟩
  have same := inducedEq.trans (@induced_id X ⊤)
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  have opened : IsOpen[⊤] ({x}ᶜ : Set X) := by
    rw [← same]; exact isOpen_compl_singleton
  rcases (isOpen_top_iff _).mp opened with empty | whole
  · exact eq_empty_iff_forall_notMem.mp empty y different.symm
  · exact (eq_univ_iff_forall.mp whole x) rfl
abbrev CompactInjectionIntoRegularNeedNotEmbed := @problem_5_4_105_b

def p106_l58 (X : Type*) [TopologicalSpace X] := ∀ S : Set X, IsCompact S → S.Finite
abbrev Pseudofinite := p106_l58

theorem problem_5_4_106_a (kc : CompactSetsClosed X) : UniqueSequences X := by
  haveI : T1Space X := ⟨fun _ => kc _ isCompact_singleton⟩
  intro u x y first second
  by_contra different
  obtain ⟨N,late⟩ := eventually_atTop.mp
    (first.eventually (eventually_mem_set.mpr (isOpen_compl_singleton.mem_nhds
      (show x ∈ ({y}ᶜ : Set X) from different))))
  let v := fun n => u (n + N)
  have closed := kc _ (problem_5_4_1 (first.comp (tendsto_add_atTop_nat N)))
  have hit : y ∈ insert x (range v) := closed.closure_subset
    (mem_closure_of_tendsto (second.comp (tendsto_add_atTop_nat N))
      (Eventually.of_forall fun n => .inr (mem_range_self n)))
  obtain ⟨n,equal⟩ := hit.resolve_left (Ne.symm different)
  exact late (n+N) (Nat.le_add_left _ _) equal
abbrev CompactClosedGivesUniqueSequenceLimits := @problem_5_4_106_a
theorem problem_5_4_106_b (kc : CompactSetsClosed X) : T1Space X :=
  problem_4_1_117_b (problem_5_4_106_a kc)
abbrev CompactClosedImpliesClosedPoints := @problem_5_4_106_b
theorem problem_5_4_106_c [T1Space X] (finite : Pseudofinite X) : CompactSetsClosed X :=
  fun S compact => (finite S compact).isClosed
abbrev ClosedPointsAndPseudofiniteGiveKC := @problem_5_4_106_c

private theorem infiniteCompactImage {f : ℚ → X} (regular : Continuous f)
    (injective : Function.Injective f) : ¬ Pseudofinite X := by
  obtain ⟨u,increasing,_,limit⟩ := exists_seq_strictMono_tendsto (0:ℚ)
  intro finite
  have compact := problem_5_4_1 (regular.continuousAt.tendsto.comp limit)
  exact (infinite_range_of_injective (injective.comp increasing.injective))
    ((finite _ compact).subset (subset_insert _ _))

theorem problem_5_4_106_d : ¬ Pseudofinite ℚ :=
  infiniteCompactImage continuous_id Function.injective_id
abbrev RationalsNotPseudofinite := problem_5_4_106_d
theorem problem_5_4_106_e : ¬ Pseudofinite ↥IrrationalNumbers := by
  obtain ⟨_,embedding⟩ := problem_5_1_105_a
  exact infiniteCompactImage embedding.continuous embedding.injective
abbrev IrrationalsNotPseudofinite := problem_5_4_106_e

private theorem compactAvoidsInfinite {K S : Set X} (compact : IsCompact K)
    (inside : S ⊆ K) (infinite : S.Infinite)
    (isolates : ∀ x : X, IsOpen (S \ {x})ᶜ) : False := by
  obtain ⟨x,_,cluster⟩ := compact.isCountablyCompact.exists_accPt_of_infinite inside infinite
  obtain ⟨y,⟨outside,member⟩,different⟩ := accPt_iff_nhds.mp cluster _
    ((isolates x).mem_nhds (by simp))
  exact outside ⟨member,different⟩

theorem problem_5_4_106_f (X : Type*) : @Pseudofinite X (CocountableTopology X) := by
  letI : TopologicalSpace X := CocountableTopology X
  intro K compact
  by_contra large
  obtain ⟨S,inside,small,infinite⟩ := Set.Infinite.exists_subset_countable_infinite large
  exact compactAvoidsInfinite compact inside infinite fun x _ => by
    rw [compl_compl]; exact small.mono sdiff_subset
abbrev CocountableSpacesPseudofinite := problem_5_4_106_f
theorem problem_5_4_106_g (X : Type*) : @CompactSetsClosed X (CocountableTopology X) := by
  letI : TopologicalSpace X := CocountableTopology X
  haveI : T1Space X := ⟨fun x => isOpen_compl_iff.mp (fun _ => by simp)⟩
  exact problem_5_4_106_c (problem_5_4_106_f X)
abbrev CocountableSpacesKC := problem_5_4_106_g
theorem problem_5_4_106_h : (@T1Space ℕ .cofinite ∧ ¬ @CompactSetsClosed ℕ .cofinite) ∧
    (@CompactSetsClosed ℝ (CocountableTopology ℝ) ∧ ¬ @T2Space ℝ (CocountableTopology ℝ)) :=
  ⟨⟨problem_4_1_117_c.1,fun kc => problem_4_1_117_c.2 (@problem_5_4_106_a ℕ .cofinite kc)⟩,
    problem_5_4_106_g ℝ,(problem_4_1_117_d ℝ).2⟩
abbrev StrictCompactClosedSeparationHierarchy := problem_5_4_106_h

def p107_l64 (S : Set X) := IsCompact (closure S)
abbrev RelativelyCompact := @p107_l64
theorem problem_5_4_117_a [NoncompactSpace X] :
    IsFilterBase {U : Set X | IsCompact Uᶜ} := by
  refine ⟨⟨univ,by simp⟩,fun U compact => ?_,fun U first V second =>
    ⟨U ∩ V,by rw [mem_setOf_eq,compl_inter]; exact IsCompact.union first second,Subset.rfl⟩⟩
  exact Filter.nonempty_of_mem (show U ∈ Filter.cocompact X by
    simpa using (show IsCompact Uᶜ from compact).compl_mem_cocompact)
abbrev CompactComplementsFilterBase := @problem_5_4_117_a
theorem problem_5_4_117_b [NoncompactSpace X] [T2Space X] (U : Set X) :
    U ∈ BaseFilter (problem_5_4_117_a (X := X)) ↔ RelativelyCompact Uᶜ := by
  constructor
  · rintro ⟨V,compact,inside⟩
    have bound : IsCompact Vᶜ := compact
    exact bound.of_isClosed_subset isClosed_closure (closure_minimal (compl_subset_compl.mpr inside)
      bound.isClosed)
  · intro compact
    exact ⟨(closure Uᶜ)ᶜ,by rw [mem_setOf_eq,compl_compl]; exact compact,
      fun _ outside => not_not.mp fun absent => outside (subset_closure absent)⟩
abbrev CompactComplementFilterByRelativeCompactness := @problem_5_4_117_b
theorem problem_5_4_117_c [NoncompactSpace X] (finite : Pseudofinite X) :
    {U : Set X | IsCompact Uᶜ} = (Filter.cofinite : Filter X).sets := by
  ext U
  exact ⟨finite _,fun small => (show Uᶜ.Finite from small).isCompact⟩
abbrev CompactComplementsAreCofiniteInPseudofinite := @problem_5_4_117_c

theorem problem_5_4_204 : @Pseudofinite ℕ DensityTopology := by
  classical
  letI : TopologicalSpace ℕ := DensityTopology
  intro K compact
  by_contra infinite
  have chooseLarge (n : ℕ) : ∃ k ∈ K, n*n < k := by
    by_contra! bounded
    exact infinite ((finite_Iic (n*n)).subset fun _ inside => bounded _ inside)
  choose v inside growth using chooseLarge
  have large : (range v).Infinite := by
    intro finite
    obtain ⟨n,bound⟩ := finite.bddAbove
    have impossible : v (n+1) ≤ n := bound (mem_range_self _)
    nlinarith [growth (n+1)]
  apply compactAvoidsInfinite compact (range_subset_iff.mpr inside) large
  intro x _
  apply (densityComplement _).mpr
  rw [compl_compl]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (sparseRatio growth) (proportionNonnegative _)
  intro n
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro k member
  obtain ⟨bounds,hit,_⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨bounds,hit⟩
abbrev DensityTopologyPseudofinite := problem_5_4_204

end Wilansky.TopologyForAnalysis.Chapter05
