import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Tactic.Abel

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
namespace PerfectQuotient
open Set Filter Topology Function
open scoped unitInterval Pointwise
variable {G : Type}
/-- An ordered configuration of distinct points in a countable product of lines. -/
abbrev Frames (G : Type) := {x : G → ℕ → ℝ // Injective x}

def shift (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x n

def slide (t : ℝ) (x : ℕ → ℝ) (n : ℕ) := (1-t) * x n + t * shift x n

lemma slide_injective (t : ℝ) : Injective (slide t) := by
  intro x y same
  funext n
  by_cases last : t = 1
  · simpa [slide, shift, last] using congrFun same (n+1)
  induction n with
  | zero =>
    have h := congrFun same 0
    simp only [slide, shift, mul_zero, add_zero] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm last)) h
  | succ n ih =>
    have h := congrFun same (n+1)
    simp only [slide, shift, ih, add_left_inj] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm last)) h

def target (label : G → ℝ) (g : G) : ℕ → ℝ
  | 0 => label g
  | _+1 => 0

def shrink (label : G → ℝ) (t : ℝ) (x : Frames G) (g : G) (n : ℕ) :=
  (1-t) * shift (x.val g) n + t * target label g n

lemma shrink_injective {label : G → ℝ} (distinct : Injective label)
    (t : ℝ) (x : Frames G) : Injective (shrink label t x) := by
  intro g h same
  by_cases start : t = 0
  · apply x.property
    funext n
    simpa [shrink, start, shift] using congrFun same (n+1)
  apply distinct
  exact mul_left_cancel₀ start (by simpa [shrink, shift, target] using congrFun same 0)

lemma coordinate (g : G) (n : ℕ) : Continuous (fun x : Frames G => x.val g n) :=
  (continuous_apply n).comp ((continuous_apply g).comp continuous_subtype_val)

lemma delayed (g : G) (n : ℕ) : Continuous (fun x : Frames G => shift (x.val g) n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact coordinate g n

/-- Slide all the coordinates one place to the right, keeping each frame
injective. Then use the vacant first coordinate to separate the labels
while shrinking the rest of the configuration to zero. -/
lemma contractible {label : G → ℝ} (distinct : Injective label) :
    ContractibleSpace (Frames G) := by
  let middle : C(Frames G, Frames G) :=
    ⟨fun x => ⟨fun g => shift (x.val g), by
      intro g h same
      apply x.property
      funext n
      exact congrFun same (n+1)⟩, by
        apply Continuous.subtype_mk
        refine continuous_pi fun g => continuous_pi fun n => ?_
        exact delayed g n⟩
  let finalFrame : Frames G := ⟨target label,
    fun _ _ h => distinct (congrFun h 0)⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨finalFrame, ContinuousMap.Homotopic.trans (g := middle) ?_ ?_⟩
  · refine ⟨⟨⟨fun q => ⟨fun g => slide q.1 (q.2.val g),
        (slide_injective _).comp q.2.property⟩, ?_⟩, ?_, ?_⟩⟩
    · apply Continuous.subtype_mk
      refine continuous_pi fun g => continuous_pi fun n => ?_
      have time : Continuous (fun q : I × Frames G => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub time).mul ((coordinate g n).comp continuous_snd)).add
        (time.mul ((delayed g n).comp continuous_snd))
    · intro x
      apply Subtype.ext
      funext g n
      simp [slide]
    · intro x
      apply Subtype.ext
      funext g n
      simp [slide, middle]
  · refine ⟨⟨⟨fun q => ⟨shrink label q.1 q.2, shrink_injective distinct _ _⟩, ?_⟩, ?_, ?_⟩⟩
    · apply Continuous.subtype_mk
      refine continuous_pi fun g => continuous_pi fun n => ?_
      have time : Continuous (fun q : I × Frames G => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub time).mul ((delayed g n).comp continuous_snd)).add
        (time.mul continuous_const)
    · intro x
      apply Subtype.ext
      funext g n
      simp [shrink, middle]
    · intro x
      apply Subtype.ext
      funext g n
      simp [shrink, finalFrame]

variable [Group G]

local instance action : MulAction G (Frames G) where
  smul g x := ⟨fun h => x.val (g⁻¹ * h),
    fun _ _ eq => mul_left_cancel (x.property eq)⟩
  one_smul x := by
    apply Subtype.ext
    funext h
    change x.val ((1 : G)⁻¹ * h) = x.val h
    simp
  mul_smul g h x := by
    apply Subtype.ext
    funext k
    change x.val ((g * h)⁻¹ * k) = x.val (h⁻¹ * (g⁻¹ * k))
    simp [mul_assoc]

local instance continuousAction : ContinuousConstSMul G (Frames G) where
  continuous_const_smul g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun h => (continuous_apply (g⁻¹ * h)).comp continuous_subtype_val

lemma free (x : Frames G) (g : G) (h : g • x = x) : g = 1 := by
  have fixed : x.val (g⁻¹ * 1) = x.val 1 := congrFun (congrArg Subtype.val h) 1
  simpa using x.property fixed

abbrev Base (G : Type) [Group G] := Quotient (MulAction.orbitRel G (Frames G))

def project (x : Frames G) : Base G := Quotient.mk _ x

lemma covering [Finite G] : IsQuotientCoveringMap (project (G := G)) G := by
  refine ⟨isQuotientMap_quotient_mk', continuousAction, Quotient.eq'', ?_⟩
  intro x
  have separated (g : G) : ∃ V ∈ 𝓝 x, ∀ y ∈ V, g • y ∈ V → g = 1 := by
    by_cases trivial : g = 1
    · exact ⟨univ, univ_mem, fun _ _ _ => trivial⟩
    obtain ⟨A, B, openA, openB, member, image, disjoint⟩ :=
      t2_separation (show x ≠ g • x from fun h => trivial (free x g h.symm))
    refine ⟨A ∩ (fun y => g • y) ⁻¹' B, inter_mem (openA.mem_nhds member)
      ((continuous_const_smul g).continuousAt (openB.mem_nhds image)), ?_⟩
    exact fun _ hy hy' => False.elim (Set.disjoint_left.mp disjoint hy'.1 hy.2)
  choose V neighborhood separate using separated
  refine ⟨{y | ∀ g, y ∈ V g}, eventually_all.mpr neighborhood, ?_⟩
  rintro g ⟨_, ⟨y, hy, rfl⟩, image⟩
  exact separate g y (hy g) (image g)

abbrev Five := ↥(alternatingGroup (Fin 5))

lemma perfect : Subsingleton (Abelianization Five) := by
  have all (x : Abelianization Five) : x = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := commutator Five) x
    change g ∈ (Abelianization.of (G := Five)).ker
    rw [Abelianization.ker_of, commutator_alternatingGroup_eq_top (by simp)]
    exact Subgroup.mem_top g
  exact ⟨fun a b => (all a).trans (all b).symm⟩

lemma witness : PathConnectedSpace (Base Five) ∧
    ∃ x : Base Five, Nontrivial (FundamentalGroup (Base Five) x) ∧
      Subsingleton (Abelianization (FundamentalGroup (Base Five) x)) := by
  obtain ⟨label, distinct⟩ := Countable.exists_injective_nat Five
  haveI : ContractibleSpace (Frames Five) :=
    contractible ((Nat.cast_injective (R := ℝ)).comp distinct)
  have cover := covering (G := Five)
  have onto := cover.toIsQuotientMap.surjective
  constructor
  · rw [pathConnectedSpace_iff_univ, ← onto.range_eq, ← image_univ]
    exact isPathConnected_univ.image cover.toIsQuotientMap.continuous
  obtain ⟨e⟩ := (inferInstance : Nonempty (Frames Five))
  let iso : FundamentalGroup (Base Five) (project e) ≃* Five :=
    (cover.fundamentalGroupEquiv (x := project e) ⟨e, rfl⟩).trans (MulEquiv.inv' Five).symm
  haveI := perfect
  exact ⟨project e, iso.toEquiv.nontrivial, iso.abelianizationCongr.toEquiv.subsingleton⟩

section Chains
variable {X : Type} [TopologicalSpace X] {a b c : X}

abbrev Edges (X : Type) [TopologicalSpace X] := Σ a b : X, Path a b
abbrev Chains (X : Type) [TopologicalSpace X] := FreeAbelianGroup (Edges X)

def edge (γ : Path a b) : Chains X := FreeAbelianGroup.of ⟨a,b,γ⟩

def boundary (X : Type) [TopologicalSpace X] : Chains X →+ FreeAbelianGroup X :=
  FreeAbelianGroup.lift fun e => FreeAbelianGroup.of e.2.1 - FreeAbelianGroup.of e.1

/-- A filled triangle is expressed as an endpoint-fixed deformation
from its two consecutive edges to the third. -/
def boundaries (X : Type) [TopologicalSpace X] : AddSubgroup (Chains X) :=
  AddSubgroup.closure {w | ∃ (a b c : X) (p : Path a b) (q : Path b c) (r : Path a c),
    (p.trans q).Homotopic r ∧ w = edge p + edge q - edge r}

abbrev Classes (X : Type) [TopologicalSpace X] := Chains X ⧸ boundaries X

def weight (p : Path a b) : Classes X := QuotientAddGroup.mk' (boundaries X) (edge p)

lemma triangle (p : Path a b) (q : Path b c) (r : Path a c)
    (filled : (p.trans q).Homotopic r) : weight p + weight q = weight r := by
  apply sub_eq_zero.mp
  unfold weight
  rw [← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨a,b,c,p,q,r,filled,rfl⟩)

lemma constant (x : X) : weight (Path.refl x) = 0 := by
  have h := triangle _ _ _ (Path.Homotopic.refl_trans (Path.refl x))
  exact add_right_cancel (h.trans (zero_add _).symm)

lemma compatible {p q : Path a b} (h : p.Homotopic q) : weight p = weight q := by
  simpa only [constant, zero_add] using
    triangle _ _ _ ((Path.Homotopic.refl_trans p).trans h)

def pathWeight (p : Path.Homotopic.Quotient a b) : Classes X :=
  Quotient.lift weight (fun _ _ h => compatible h) p

def loopWeight (a : X) : FundamentalGroup X a →* Multiplicative (Classes X) where
  toFun p := Multiplicative.ofAdd (pathWeight p)
  map_one' := congrArg Multiplicative.ofAdd (constant a)
  map_mul' p q := by
    change Multiplicative.ofAdd (pathWeight (q.trans p)) =
      Multiplicative.ofAdd (pathWeight p + pathWeight q)
    congr 1
    obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rw [← Path.Homotopic.Quotient.mk_trans, add_comm]
    exact (triangle β α _ (Path.Homotopic.refl _)).symm

lemma closedWeight (trivial : Subsingleton (Abelianization (FundamentalGroup X a)))
    (p : Path a a) : weight p = 0 := by
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have killed : loopWeight a g = 1 := by
    rw [← Abelianization.lift_apply_of, trivial.elim (Abelianization.of g) 1, map_one]
  exact congrArg Multiplicative.toAdd killed

/-- Closing an edge with two chosen routes from the base point identifies
its class with the difference of the endpoint classes. These differences
cancel in every integral cycle, including cycles with many components. -/
theorem fill [PathConnectedSpace X]
    (trivial : Subsingleton (Abelianization (FundamentalGroup X a))) :
    ∀ w : Chains X, boundary X w = 0 → w ∈ boundaries X := by
  let route (b : X) := PathConnectedSpace.somePath a b
  let potential := FreeAbelianGroup.lift fun b => weight (route b)
  have factor (w : Chains X) : QuotientAddGroup.mk' (boundaries X) w =
      potential (boundary X w) := by
    induction w using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => rw [map_neg, map_neg, map_neg, ih]
    | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
    | of e =>
      obtain ⟨b,c,p⟩ := e
      rw [boundary, FreeAbelianGroup.lift_apply_of, map_sub]
      change weight p = weight (route c) - weight (route b)
      have loop := triangle ((route b).trans p) (route c).symm _ (Path.Homotopic.refl _)
      rw [closedWeight trivial, ← triangle (route b) p _ (Path.Homotopic.refl _)] at loop
      have inverse := triangle _ _ _ (Path.Homotopic.trans_symm (route c))
      rw [constant] at inverse
      apply eq_sub_iff_add_eq.mpr
      apply add_right_cancel (b := weight (route c).symm)
      rw [add_comm (weight p), loop, inverse]
  intro w cycle
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact (factor w).trans (by rw [cycle, map_zero])

end Chains
end PerfectQuotient

open PerfectQuotient

theorem remark_6_3_6 : ∃ (X : Type) (_ : TopologicalSpace X),
    PathConnectedSpace X ∧ ¬ SimplyConnectedSpace X ∧
    (∃ x : X, Subsingleton (Abelianization (FundamentalGroup X x))) ∧
    ∀ w : Chains X, boundary X w = 0 → w ∈ boundaries X := by
  obtain ⟨connected, x, nontrivial, perfectGroup⟩ := witness
  haveI := connected
  refine ⟨Base Five, inferInstance, connected, ?_, ⟨x, perfectGroup⟩, fill perfectGroup⟩
  intro simple
  haveI : Subsingleton (FundamentalGroup (Base Five) x) :=
    (simply_connected_iff_paths_homotopic.mp simple).2 x x
  exact not_nontrivial_iff_subsingleton.mpr inferInstance nontrivial

abbrev HomologyDoesNotImplySimpleConnectivity := remark_6_3_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
