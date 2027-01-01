import Wilansky.TopologyForAnalysis.Chapter04.Separation
import Wilansky.TopologyForAnalysis.Chapter03.Subspaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter02
universe u
variable {X : Type u} [TopologicalSpace X]

theorem specializationTest {x y : X} : x ⤳ y ↔ ({x}ᶜ : Set X) ∉ 𝓝 y := by
  rw [specializes_iff_pure]
  exact ⟨fun contains near => contains near rfl,fun missing _ near =>
    Classical.byContradiction fun absent => missing (mem_of_superset near fun _ member equal =>
      absent ((mem_singleton_iff.1 equal) ▸ member))⟩

-- Distinct points, and the last negation removed because of Errata Wilansky-014.
theorem problem_4_1_1_corrected : T0Space X ↔ ∀ x y : X, x ≠ y →
    ({x}ᶜ : Set X) ∉ 𝓝 y → ({y}ᶜ : Set X) ∈ 𝓝 x := by
  simp only [t0Space_iff_or_notMem_closure,Pairwise,← specializes_iff_mem_closure,
    specializationTest,not_not]
  grind
abbrev KolmogorovComplementTest := @problem_4_1_1_corrected

theorem problem_4_1_1_counterexample : ¬ @T0Space Bool ⊤ ∧
    ∀ x y : Bool, {x}ᶜ ∉ @nhds Bool ⊤ y → {y}ᶜ ∉ @nhds Bool ⊤ x := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨example_4_1_1 Bool,fun x y _ near => ?_⟩
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
  have full := ((TopologicalSpace.isOpen_top_iff U).1 opened).resolve_left
    (show U.Nonempty from ⟨x,member⟩).ne_empty
  exact inside (show y ∈ U by rw [full]; trivial) rfl
abbrev SymmetryDoesNotDistinguish := problem_4_1_1_counterexample

theorem problem_4_1_2 : (T4Space X → T3Space X) ∧ (T3Space X → T2Space X) ∧
    (T2Space X → T1Space X) ∧ (T1Space X → T0Space X) :=
  ⟨fun _ => inferInstance,p066_l07.2.2⟩
abbrev IntegerSeparationHierarchy := @problem_4_1_2

theorem problem_4_1_3 [Finite X] [T1Space X] : (inferInstance : TopologicalSpace X) = ⊥ :=
  DiscreteTopology.eq_bot
abbrev FiniteClosedPointsForceDiscrete := @problem_4_1_3

variable {finer coarser : TopologicalSpace X}
theorem problem_4_1_4_a (refines : finer ≤ coarser) (separates : @T0Space X coarser) :
    @T0Space X finer := by
  apply (@t0Space_iff_exists_isOpen_xor_mem X finer).2
  intro x y different
  obtain ⟨U,opened,distinguishes⟩ :=
    (@t0Space_iff_exists_isOpen_xor_mem X coarser).1 separates different
  exact ⟨U,refines _ opened,distinguishes⟩
abbrev RefinementPreservesTZero := @problem_4_1_4_a
theorem problem_4_1_4_b (refines : finer ≤ coarser) :
    @T1Space X coarser → @T1Space X finer := t1Space_antitone refines
abbrev RefinementPreservesTOne := @problem_4_1_4_b
theorem problem_4_1_4_c (refines : finer ≤ coarser) :
    @T2Space X coarser → @T2Space X finer := t2Space_antitone refines
abbrev RefinementPreservesTTwo := @problem_4_1_4_c

theorem problem_4_1_5 [T1Space X] : (inferInstance : TopologicalSpace X) ≤ .cofinite := by
  intro U opened
  rcases (example_2_1_3 U).1 opened with rfl | small
  · exact isOpen_empty
  · exact isClosed_compl_iff.mp small.isClosed
abbrev CofiniteIsCoarsestTOne := @problem_4_1_5

abbrev SpaceProperty := (X : Type u) → [TopologicalSpace X] → Prop
def p069_l28 (P : SpaceProperty.{u}) :=
  ∀ (X : Type u) [TopologicalSpace X], P X → ∀ S : Set X, P S
abbrev Hereditary := p069_l28
def p069_l29 (P : SpaceProperty.{u}) :=
  ∀ (X : Type u) [TopologicalSpace X], P X → ∀ S : Set X, IsClosed S → P S
abbrev ClosedHereditary := p069_l29
def p069_l30 (P : SpaceProperty.{u}) :=
  ∀ (X : Type u) [TopologicalSpace X], P X → ∀ S : Set X, IsOpen S → P S
abbrev OpenHereditary := p069_l30

theorem problem_4_1_6_a : Hereditary (@T0Space.{u}) := by
  intro X topology separated S; infer_instance
abbrev HereditaryKolmogorov := problem_4_1_6_a
theorem problem_4_1_6_b : Hereditary (@T1Space.{u}) := by
  intro X topology separated S; infer_instance
abbrev HereditaryClosedPoints := problem_4_1_6_b
theorem problem_4_1_6_c : Hereditary (@T2Space.{u}) := by
  intro X topology separated S; infer_instance
abbrev HereditaryHausdorff := problem_4_1_6_c
theorem problem_4_1_6_d : Hereditary (@T3Space.{u}) := by
  intro X topology separated S; infer_instance
abbrev HereditaryTThree := problem_4_1_6_d
theorem problem_4_1_6_e : Hereditary (@RegularSpace.{u}) := by
  intro X topology regular S; infer_instance
abbrev HereditaryRegularity := problem_4_1_6_e
theorem problem_4_1_6_f : ClosedHereditary (@NormalSpace.{u}) := by
  intro X topology normal S closed
  exact closed.isClosedEmbedding_subtypeVal.normalSpace
abbrev ClosedHereditaryNormality := problem_4_1_6_f

theorem problem_4_1_6_hint [NormalSpace X] (S : Set X)
    (remainApart : ∀ A B : Set S, IsClosed A → IsClosed B → Disjoint A B →
      Disjoint (closure (Subtype.val '' A)) (closure (Subtype.val '' B))) : NormalSpace S := by
  constructor
  intro A B left right apart
  obtain ⟨U,V,first,second,covers,includes,separated⟩ :=
    normal_separation isClosed_closure isClosed_closure (remainApart A B left right apart)
  exact ⟨Subtype.val ⁻¹' U,Subtype.val ⁻¹' V,first.preimage continuous_subtype_val,
    second.preimage continuous_subtype_val,fun _ member => covers (subset_closure (mem_image_of_mem _ member)),
    fun _ member => includes (subset_closure (mem_image_of_mem _ member)),
    disjoint_left.2 fun _ inside other => disjoint_left.1 separated inside other⟩
abbrev AmbientClosuresSuffice := @problem_4_1_6_hint

theorem problem_4_1_7 : NormalSpace X ↔ ∀ S : Set X, IsClosed S →
    ∀ U ∈ 𝓝ˢ S, ∃ V ∈ 𝓝ˢ S, IsClosed V ∧ V ⊆ U := by
  refine ⟨fun _ _ closed _ near => exists_mem_nhdsSet_isClosed_subset near closed,fun shrink => ?_⟩
  constructor
  intro A B left right apart
  obtain ⟨V,near,closed,inside⟩ := shrink A left Bᶜ
    (right.isOpen_compl.mem_nhdsSet.2 (fun _ member => disjoint_left.1 apart member))
  obtain ⟨U,opened,covers,smaller⟩ := mem_nhdsSet_iff_exists.1 near
  exact ⟨U,Vᶜ,opened,closed.isOpen_compl,covers,fun _ member belongs => inside belongs member,
    disjoint_left.2 fun _ member outside => outside (smaller member)⟩
abbrev NormalByClosedNeighborhoods := @problem_4_1_7

def problem_4_1_8_a (x : X) : TopologicalSpace X where
  IsOpen U := x ∈ U → U = univ
  isOpen_univ _ := rfl
  isOpen_inter U V left right member := by rw [left member.1,right member.2,inter_univ]
  isOpen_sUnion family opened member := by
    obtain ⟨U,belongs,inside⟩ := member
    exact univ_subset_iff.mp ((opened U belongs inside) ▸ subset_sUnion_of_mem belongs)
abbrev ExcludedPointTopology := @problem_4_1_8_a

theorem normalOfExcludedPoint {t : TopologicalSpace X} {x : X}
    (coarser : ExcludedPointTopology x ≤ t) : @NormalSpace X t := by
  letI := t
  have shrink (A : Set X) (closed : IsClosed A) (outside : x ∉ A) : A = ∅ := by
    have full : Aᶜ = univ := coarser _ closed.isOpen_compl outside
    rw [← compl_compl A, full, compl_univ]
  constructor
  intro A B left right apart
  by_cases inside : x ∈ A
  · rw [shrink B right (disjoint_left.1 apart inside)]
    exact ⟨univ,∅,isOpen_univ,isOpen_empty,subset_univ _,Subset.rfl,by simp⟩
  · rw [shrink A left inside]
    exact ⟨∅,univ,isOpen_empty,isOpen_univ,Subset.rfl,subset_univ _,by simp⟩

theorem problem_4_1_8_b (x : X) : @NormalSpace X (ExcludedPointTopology x) :=
  normalOfExcludedPoint (x := x) le_rfl
abbrev ExcludedPointNormal := @problem_4_1_8_b

abbrev p069_l43 (X : Type*) [TopologicalSpace X] := R0Space X
abbrev SymmetricSpace := @p069_l43
theorem problem_4_1_1_symmetric : R0Space X ↔ ∀ x y : X,
    ({x}ᶜ : Set X) ∉ 𝓝 y → ({y}ᶜ : Set X) ∉ 𝓝 x := by
  simp only [← specializationTest]
  exact ⟨fun _ x y follows => follows.symm,fun reverse => ⟨⟨reverse⟩⟩⟩
abbrev ComplementTestForSymmetry := @problem_4_1_1_symmetric
theorem problem_4_1_9 [RegularSpace X] : SymmetricSpace X := inferInstanceAs (R0Space X)
abbrev RegularImpliesSymmetric := @problem_4_1_9
theorem problem_4_1_10 [R0Space X] [T0Space X] : T1Space X := inferInstance
abbrev SymmetricKolmogorovClosedPoints := @problem_4_1_10

-- `[Nontrivial X]` added because of Errata Wilansky-015.
theorem problem_4_1_8_c_corrected [Nontrivial X] (x : X) :
    ¬ @RegularSpace X (ExcludedPointTopology x) := by
  letI := ExcludedPointTopology x
  intro regular
  obtain ⟨y,different⟩ := exists_ne x
  have follows : y ⤳ x := specializes_iff_forall_open.2 fun U opened inside =>
    by rw [opened inside]; trivial
  have opened : IsOpen ({y} : Set X) := fun inside => (different inside.symm).elim
  exact different (mem_singleton_iff.1 (follows.symm.mem_open opened rfl)).symm
abbrev NontrivialExcludedPointNotRegular := @problem_4_1_8_c_corrected
theorem problem_4_1_8_c_counterexample : @RegularSpace Unit (ExcludedPointTopology ()) := by
  letI := ExcludedPointTopology ()
  haveI : T1Space Unit := ⟨fun x => by
    rw [show ({x} : Set Unit) = univ by ext y; simp [Subsingleton.elim y x]]
    exact isClosed_univ⟩
  infer_instance
abbrev SingletonExcludedPointRegular := problem_4_1_8_c_counterexample

theorem problem_4_1_11_a [RegularSpace X] [T0Space X] : T3Space X := inferInstance
abbrev RegularKolmogorovTThree := @problem_4_1_11_a
theorem problem_4_1_11_b :
    @NormalSpace ℝ rayTopology ∧ @T0Space ℝ rayTopology ∧ ¬ @T4Space ℝ rayTopology := by
  letI := rayTopology
  refine ⟨?_,example_4_1_2,fun separated => p067_l07 separated.toT1Space⟩
  have downward {A : Set ℝ} (closed : IsClosed A) {x y : ℝ} (inside : x ∈ A) (le : y ≤ x) :
      y ∈ A := by
    by_contra absent
    have outside : y ∈ Aᶜ := absent
    apply show x ∉ Aᶜ from fun excluded => excluded inside
    rcases (rayOpen _).1 closed.isOpen_compl with empty | full | ⟨a,ray⟩
    · rw [empty] at outside; exact outside.elim
    · rw [full]; trivial
    · rw [ray] at outside ⊢; exact lt_of_lt_of_le outside le
  constructor
  intro A B left right apart
  rcases A.eq_empty_or_nonempty with rfl | ⟨x,first⟩
  · exact ⟨∅,univ,isOpen_empty,isOpen_univ,Subset.rfl,subset_univ _,by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨y,second⟩
  · exact ⟨univ,∅,isOpen_univ,isOpen_empty,subset_univ _,Subset.rfl,by simp⟩
  exact (disjoint_left.1 apart (downward left first (min_le_left x y))
    (downward right second (min_le_right x y))).elim
abbrev NormalKolmogorovWithoutTFour := problem_4_1_11_b

theorem problem_4_1_12 [NormalSpace X] [R0Space X] : RegularSpace X := inferInstance
abbrev SymmetricNormalRegular := @problem_4_1_12

theorem problem_4_1_13 : R0Space X ↔ ∀ U : Set X, IsOpen U → ∀ x ∈ U, closure {x} ⊆ U := by
  constructor
  · intro symmetric U opened x inside y adherent
    exact (specializes_iff_mem_closure.2 adherent).symm.mem_open opened inside
  · intro stable
    exact ⟨⟨fun x y follows => specializes_iff_forall_open.2 fun U opened inside =>
      stable U opened x inside (specializes_iff_mem_closure.1 follows)⟩⟩
abbrev OpenSaturationCharacterizesSymmetry := @problem_4_1_13

end Wilansky.TopologyForAnalysis.Chapter04
