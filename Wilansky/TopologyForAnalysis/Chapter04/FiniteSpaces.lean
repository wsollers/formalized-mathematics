import Wilansky.TopologyForAnalysis.Chapter04.Hereditary
import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Wilansky.TopologyForAnalysis.Chapter02.PointSplit
import Wilansky.TopologyForAnalysis.Chapter02.PreorderCounts

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter02
variable {X : Type*} [topology : TopologicalSpace X]

theorem problem_4_1_101 [T2Space X] (x y z : X) :
    ∃ U : X → Set X, (∀ p, p ∈ U p ∧ IsOpen (U p)) ∧ ({x,y,z} : Set X).PairwiseDisjoint U :=
  (show ({x,y,z} : Set X).Finite by simp).t2_separation
abbrev ThreeDisjointNeighborhoods := @problem_4_1_101

abbrev p070_l31 (x : X) := IsOpen ({x} : Set X)
abbrev IsolatedPoint := @p070_l31
theorem problem_4_1_102_corrected [Finite X] [Nonempty X] [T0Space X] :
    ∃ x : X, IsolatedPoint x := exists_open_singleton_of_finite
abbrev FiniteKolmogorovIsolatedPoint := @problem_4_1_102_corrected
theorem problem_4_1_102_counterexample : Finite Empty ∧ T0Space Empty ∧
    ¬ ∃ x : Empty, IsolatedPoint x := ⟨inferInstance,inferInstance,fun ⟨x,_⟩ => nomatch x⟩
abbrev EmptySpaceHasNoIsolatedPoint := problem_4_1_102_counterexample

theorem problem_4_1_103_a (clopens : ZeroDimensional X) : RegularSpace X := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x N near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
  obtain ⟨V,both,contains,smaller⟩ := clopenLocalTest.1 clopens x U member opened
  exact ⟨V,both.2.mem_nhds contains,both.1,smaller.trans inside⟩
abbrev ClopenBasisRegular := @problem_4_1_103_a
theorem problem_4_1_103_b : @ZeroDimensional Bool ⊤ ∧ ¬ @T3Space Bool ⊤ :=
  ⟨problem_2_6_104_b Bool,fun separated => example_4_1_1 Bool separated.toT0Space⟩
abbrev ClopenBasisWithoutTThree := problem_4_1_103_b

theorem problem_4_1_112 [R0Space X] (x : X) : closure {x} = (𝓝 x).ker :=
  R0Space.closure_singleton x
abbrev SymmetricSingletonKernel := @problem_4_1_112

abbrev p070_l40 (x : X) := nhdsKer ({x} : Set X)
abbrev PointKernel := @p070_l40
theorem problem_4_1_105_a [Finite X] (x : X) :
    IsLeast {U : Set X | IsOpen U ∧ x ∈ U} (PointKernel x) :=
  ⟨⟨isOpen_nhdsKer,subset_nhdsKer rfl⟩,fun _ member =>
    nhdsKer_minimal (singleton_subset_iff.2 member.2) member.1⟩
abbrev LeastOpenNeighborhood := @problem_4_1_105_a
theorem problem_4_1_105_b (x y : X) : y ∈ PointKernel x ↔ x ∈ closure {y} :=
  mem_nhdsKer_singleton.trans specializes_iff_mem_closure
abbrev KernelClosureDuality := @problem_4_1_105_b
def p070_l43 (x y : X) := x ∈ PointKernel y
abbrev KernelOrder := @p070_l43
theorem problem_4_1_105_c : T0Space X ↔ ∀ x y : X, KernelOrder x y → KernelOrder y x → x = y := by
  simp only [t0Space_iff_or_notMem_closure,Pairwise,KernelOrder,p070_l43,problem_4_1_105_b]
  grind
abbrev AntisymmetricKernelOrder := @problem_4_1_105_c

theorem problem_4_1_104 [Finite X] [RegularSpace X] : ZeroDimensional X := by
  apply clopenLocalTest.2
  intro x U inside opened
  have least := problem_4_1_105_a x
  refine ⟨_,⟨?_,least.1.1⟩,least.1.2,least.2 ⟨opened,inside⟩⟩
  rw [PointKernel,p070_l40,nhdsKer_singleton_eq_ker_nhds,← problem_4_1_112]
  exact isClosed_closure
abbrev FiniteRegularClopenBasis := @problem_4_1_104

theorem problem_4_1_104_hint [RegularSpace X] (x : X) :
    (∀ U ∈ 𝓝 x, ¬ IsClosed U → ∃ V ∈ 𝓝 x, IsClosed V ∧ V ⊂ U) ∧
    (∀ V ∈ 𝓝 x, ¬ IsOpen V → ∃ U ∈ 𝓝 x, IsOpen U ∧ U ⊂ V) := by
  constructor
  · intro U near notClosed
    obtain ⟨V,contains,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
    exact ⟨V,contains,closed,inside,fun reverse => notClosed (Subset.antisymm inside reverse ▸ closed)⟩
  · intro V near notOpen
    obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
    exact ⟨U,opened.mem_nhds member,opened,inside,
      fun reverse => notOpen (Subset.antisymm inside reverse ▸ opened)⟩
abbrev AlternatingStrictNeighborhoodShrinks := @problem_4_1_104_hint

def p070_l45 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun family : FamilyCode n => passesTopologyTest family ∧
    ∀ x y : Fin n, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U)).card
abbrev LabeledKolmogorovCount := p070_l45

theorem p070_l45_bridge {n : ℕ} (family : FamilyCode n) (t : TopologicalSpace (Fin n))
    (represents : ∀ S, S ∈ decodeFamily family ↔ IsOpen[t] S) :
    @T0Space (Fin n) t ↔ ∀ x y : Fin n, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U) := by
  rw [@t0Space_iff_exists_isOpen_xor_mem _ t]
  constructor
  · intro separates x y different
    obtain ⟨S,opened,split⟩ := separates different
    obtain ⟨U,member,rfl⟩ := (represents _).2 opened
    exact ⟨U, member, (xor_iff_not_iff (x ∈ U) (y ∈ U)).mp split⟩
  · intro separates x y different
    obtain ⟨U,member,split⟩ := separates x y different
    exact ⟨↑U, (represents _).1 ⟨U, member, rfl⟩,
      (xor_iff_not_iff (x ∈ U) (y ∈ U)).mpr split⟩
abbrev LabeledKolmogorovTest := @p070_l45_bridge

theorem problem_4_1_106_a : LabeledKolmogorovCount 1 = 1 := by decide
abbrev OnePointTZeroCount := problem_4_1_106_a
theorem problem_4_1_106_b : LabeledKolmogorovCount 2 = 3 := by decide
abbrev TwoPointTZeroCount := problem_4_1_106_b
theorem p070_l47 : LabeledKolmogorovCount 3 = 19 := by
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 2000000 in decide
abbrev ThreePointTZeroCount := p070_l47

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem p070_l48_four : LabeledKolmogorovCount 4 = 219 := by
  refine (countByPoint (0 : Fin 4) (fun family =>
    ∀ x y : Fin 4, x ≠ y → ∃ U ∈ family, ¬ (x ∈ U ↔ y ∈ U))).trans ?_
  decide +kernel
abbrev FourPointTZeroCount := p070_l48_four

theorem labeledKolmogorovCount_eq (n : ℕ) :
    LabeledKolmogorovCount n = FinitePreorders.preorderCount true (Fin n) := by
  rw [← count_eq_preorderCount]
  simp [LabeledKolmogorovCount, p070_l45, DistinguishesPoints]

theorem p070_l49_five : LabeledKolmogorovCount 5 = 4231 :=
  (labeledKolmogorovCount_eq 5).trans FinitePreorders.partialOrders_five

abbrev FivePointTZeroCount := p070_l49_five

theorem p070_l49_six : LabeledKolmogorovCount 6 = 130023 :=
  (labeledKolmogorovCount_eq 6).trans FinitePreorders.partialOrders_six

abbrev SixPointTZeroCount := p070_l49_six

open Classical in
def p070_l65 (x y : X) : ℝ := if 𝓝 x = 𝓝 y then 0 else 1
abbrev ClassDistance := @p070_l65
theorem problem_4_1_113_hint [R0Space X] (x y : X) :
    ClassDistance x y = 1 ↔ y ∉ closure {x} := by
  classical
  rw [← specializes_iff_mem_closure,specializes_iff_inseparable]
  change ClassDistance x y = 1 ↔ ¬ (𝓝 x = 𝓝 y)
  by_cases equal : 𝓝 x = 𝓝 y <;> simp [ClassDistance,p070_l65,equal]
abbrev UnitDistanceAcrossClasses := @problem_4_1_113_hint

theorem classDistanceValid : IsSemimetric (ClassDistance (X := X)) := by
  classical
  unfold ClassDistance p070_l65
  constructor
  · intro x y; split <;> norm_num
  · intro x y; simp [eq_comm]
  · intro x; simp
  · intro x y z
    split_ifs <;> first | (norm_num; done) | grind

theorem problem_4_1_113_a [Finite X] [R0Space X] : Semimetrizable topology := by
  have kernel (x y : X) : y ∈ PointKernel x ↔ ClassDistance y x < 1 := by
    rw [problem_4_1_105_b,← not_iff_not,← problem_4_1_113_hint]
    unfold ClassDistance p070_l65
    split <;> norm_num
  refine ⟨_,classDistanceValid,TopologicalSpace.ext_iff.2 fun U => ⟨?_,?_⟩⟩
  · intro metricOpen
    apply isOpen_iff_mem_nhds.2
    intro x member
    obtain ⟨r,positive,small⟩ := metricOpen x member
    apply nhdsKer_singleton_subset_iff_mem_nhds.1
    intro y inside
    apply small
    have close := (kernel x y).1 inside
    unfold ClassDistance p070_l65 at close ⊢
    split_ifs at close ⊢ <;> linarith
  · intro opened x member
    exact ⟨1,one_pos,fun y near => (problem_4_1_105_a x).2 ⟨opened,member⟩ ((kernel x y).2 near)⟩
abbrev FiniteSymmetricSemimetrizable := @problem_4_1_113_a

theorem problem_4_1_113_b (metrized : Semimetrizable topology) : RegularSpace X := by
  obtain ⟨d,valid,equal⟩ := metrized
  rw [← equal]
  letI := asSpace valid
  change @RegularSpace X (DistanceTopology (dist : X → X → ℝ))
  rw [p035_l32]
  infer_instance
abbrev SemimetrizableRegular := @problem_4_1_113_b

theorem problem_4_1_113_c [Finite X] :
    (R0Space X ↔ RegularSpace X) ∧ (RegularSpace X ↔ Semimetrizable topology) :=
  ⟨⟨fun _ => problem_4_1_113_b problem_4_1_113_a,fun _ => inferInstance⟩,
   ⟨fun _ => problem_4_1_113_a,problem_4_1_113_b⟩⟩
abbrev FiniteSeparationEquivalences := @problem_4_1_113_c

end Wilansky.TopologyForAnalysis.Chapter04
