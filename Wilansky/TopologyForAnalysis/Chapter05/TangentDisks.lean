import Wilansky.TopologyForAnalysis.Chapter05.CountableCovers
import Mathlib.Topology.DiscreteSubset
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology TopologicalSpace Cardinal Chapter04
open scoped Cardinal
universe u

theorem p098_l49 {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {F : Set X} (closed : IsClosed F) (discrete : IsDiscrete F) :
    ∃ encode : Set F → C(X,ℝ), Function.Injective encode := by
  have select (S : Set F) : ∃ f : C(X,ℝ), ∀ x : F, f x = 0 ↔ x ∈ S := by
    have closedImage (A : Set F) : IsClosed (Subtype.val '' A : Set X) :=
      isClosed_of_subset_discrete_closed (by rintro _ ⟨x,_,rfl⟩; exact x.property) discrete closed
    obtain ⟨f,zero,one,_⟩ := p081_l08 (closedImage S) (closedImage Sᶜ)
      (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
    refine ⟨f,fun x => ⟨fun equal => ?_,fun member => zero (mem_image_of_mem _ member)⟩⟩
    by_contra absent
    have value : f x = 1 := one (mem_image_of_mem _ (show x ∈ Sᶜ from absent))
    exact zero_ne_one (equal.symm.trans value)
  choose encode detects using select
  refine ⟨encode,fun A B same => Set.ext fun x => ?_⟩
  rw [← detects A,← detects B,same]
abbrev ClosedDiscretePowerSetEncodesInContinuousFunctions := @p098_l49

theorem p098_l52 {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {D F : Set X} (dense : Dense D) (closed : IsClosed F) (discrete : IsDiscrete F) :
    ∃ encode : Set F → Set D, Function.Injective encode := by
  have select (S : Set F) : ∃ U : Set X, IsOpen U ∧ ∀ x : F, (x.val ∈ closure U ↔ x ∈ S) := by
    have closedImage (A : Set F) : IsClosed (Subtype.val '' A : Set X) :=
      isClosed_of_subset_discrete_closed (by rintro _ ⟨x,_,rfl⟩; exact x.property) discrete closed
    obtain ⟨g,zero,one,_⟩ := p081_l08 (closedImage S) (closedImage Sᶜ)
      (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
    refine ⟨{x | g x < 1/2},isOpen_lt g.continuous continuous_const,fun x => ⟨?_,?_⟩⟩
    · intro adherent
      by_contra absent
      have value : g x = 1 := one (mem_image_of_mem _ (show x ∈ Sᶜ from absent))
      have bound : g x ≤ 1/2 := closure_minimal (fun _ h => le_of_lt h)
        (isClosed_le g.continuous continuous_const) adherent
      linarith
    · intro member
      have value : g x = 0 := zero (mem_image_of_mem _ member)
      exact subset_closure (show g x < 1/2 by linarith)
  choose U opened detects using select
  let trace (A : Set F) := (Subtype.val : D → X) ⁻¹' U A
  have recover (A : Set F) : closure (Subtype.val '' trace A : Set X) = closure (U A) := by
    refine Subset.antisymm (closure_mono (image_preimage_subset _ _)) ?_
    apply closure_minimal _ isClosed_closure
    intro x member
    apply mem_closure_iff.mpr
    intro V openV hit
    obtain ⟨y,⟨inV,inU⟩,inD⟩ := mem_closure_iff.mp (dense x) _ (openV.inter (opened A)) ⟨hit,member⟩
    exact ⟨_,inV,⟨⟨y,inD⟩,inU,rfl⟩⟩
  refine ⟨trace,fun A B same => Set.ext fun x => ?_⟩
  rw [← detects A,← detects B,← recover A,← recover B,same]
abbrev ClosedDiscretePowerSetInjectsIntoDensePowerSet := @p098_l52

theorem example_5_3_3_bound {X : Type u} [TopologicalSpace X] [NormalSpace X] [SeparableSpace X]
    {F : Set X} (closed : IsClosed F) (discrete : IsDiscrete F) : #F < 𝔠 := by
  obtain ⟨encode,injective⟩ := p098_l49 closed discrete
  exact (Cardinal.cantor #F).trans_le (by
    rw [← mk_set]
    exact (mk_le_of_injective injective).trans problem_5_3_203)
abbrev ClosedDiscreteSetsSmallerThanContinuum := @example_5_3_3_bound

-- The continuum hypothesis added because of Errata Wilansky-024.
theorem example_5_3_3_corrected {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [SeparableSpace X] (ch : (𝔠 : Cardinal.{u}) = ℵ₁) :
    DiscreteSeparable X := by
  intro F closed discrete
  rw [countable_iff_lt_aleph_one,← ch]
  exact example_5_3_3_bound closed discrete
abbrev NormalSeparableImpliesDiscreteSeparableUnderCH := @example_5_3_3_corrected

namespace Tangent
abbrev Half := {p : ℝ × ℝ // 0 ≤ p.2}
def edge : Set Half := {p | p.val.2 = 0}
def liftPoint (a : ℝ) : Half := ⟨(a,0),le_rfl⟩
def curve (a r : ℝ) (p : Half) := (p.val.1 - a)^2 + p.val.2^2 - 2*r*p.val.2
def disk (a r : ℝ) := {p : Half | curve a r p < 0}
def cap (a r : ℝ) := insert (liftPoint a) (disk a r)
theorem curveContinuous (a r : ℝ) : Continuous (curve a r) := by unfold curve; fun_prop
theorem diskOpen (a r : ℝ) : IsOpen (disk a r) := isOpen_lt (curveContinuous a r) continuous_const
theorem positiveHeight {a r : ℝ} {p : Half} (member : p ∈ disk a r) : 0 < p.val.2 := by
  change (p.val.1-a)^2 + p.val.2^2 - 2*r*p.val.2 < 0 at member
  refine lt_of_le_of_ne p.property ?_
  intro zero
  rw [← zero] at member
  nlinarith [sq_nonneg (p.val.1-a)]
theorem nested {a r s : ℝ} (order : r ≤ s) : cap a r ⊆ cap a s := by
  rintro p (rfl | inside)
  · exact .inl rfl
  right
  change curve a r p < 0 at inside
  change curve a s p < 0
  unfold curve at *
  nlinarith [p.property]

theorem fit {a : ℝ} {U : Set Half} (near : U ∈ 𝓝 (liftPoint a)) :
    ∃ r > 0, cap a r ⊆ U := by
  obtain ⟨ε,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ε/2,by positivity,?_⟩
  rintro p (rfl | member)
  · exact mem_of_mem_nhds near
  apply inside
  change (p.val.1-a)^2 + p.val.2^2 - 2*(ε/2)*p.val.2 < 0 at member
  rw [Metric.mem_ball,Subtype.dist_eq,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  change |p.val.1 - a| < ε ∧ |p.val.2 - 0| < ε
  have smaller : p.val.2 < ε := by nlinarith [sq_nonneg (p.val.1-a),p.property]
  constructor
  · rw [abs_lt]; constructor <;> nlinarith [mul_lt_mul_of_pos_left smaller positive]
  · rw [sub_zero,abs_of_nonneg p.property]; exact smaller

def boundaryTopology : TopologicalSpace Half where
  IsOpen U := (∀ p ∈ U, 0 < p.val.2 → U ∈ 𝓝 p) ∧
    ∀ a, liftPoint a ∈ U → ∃ r > 0, cap a r ⊆ U
  isOpen_univ := ⟨fun _ _ _ => Filter.univ_mem,fun _ _ => ⟨1,zero_lt_one,subset_univ _⟩⟩
  isOpen_inter U V first second := by
    refine ⟨fun p member above => Filter.inter_mem (first.1 p member.1 above)
      (second.1 p member.2 above),fun a member => ?_⟩
    obtain ⟨r,pos,left⟩ := first.2 a member.1
    obtain ⟨s,other,right⟩ := second.2 a member.2
    exact ⟨min r s,lt_min pos other,subset_inter ((nested (min_le_left _ _)).trans left)
      ((nested (min_le_right _ _)).trans right)⟩
  isOpen_sUnion family opened := by
    constructor
    · rintro p ⟨U,member,inside⟩ above
      exact Filter.mem_of_superset ((opened U member).1 p inside above) (subset_sUnion_of_mem member)
    · rintro a ⟨U,member,inside⟩
      obtain ⟨r,pos,small⟩ := (opened U member).2 a inside
      exact ⟨r,pos,small.trans (subset_sUnion_of_mem member)⟩

theorem finer : boundaryTopology ≤ (inferInstance : TopologicalSpace Half) :=
  fun _ opened => ⟨fun _ inside _ => opened.mem_nhds inside,fun _ hit => fit (opened.mem_nhds hit)⟩
theorem capOpen (a r : ℝ) (positive : 0 < r) : IsOpen[boundaryTopology] (cap a r) := by
  constructor
  · rintro p (rfl | member) above
    · exact (lt_irrefl _ above).elim
    exact Filter.mem_of_superset ((diskOpen a r).mem_nhds member) (subset_insert _ _)
  · rintro b (equal | member)
    · have same : b = a := congrArg (fun p : Half => p.val.1) equal
      subst b; exact ⟨r,positive,Subset.rfl⟩
    · exact (lt_irrefl _ (positiveHeight member)).elim

theorem ordinaryClosed {F : Set Half} (closed : IsClosed F) : IsClosed[boundaryTopology] F :=
  closed.mono finer

theorem regular : @RegularSpace Half boundaryTopology := by
  apply @RegularSpace.of_exists_mem_nhds_isClosed_subset Half boundaryTopology
  intro p N near
  obtain ⟨U,small,opened,member⟩ := (@mem_nhds_iff Half boundaryTopology _ _).mp near
  rcases p.property.eq_or_lt with zero | positive
  · let a := p.val.1
    have same : p = liftPoint a := Subtype.ext (Prod.ext rfl zero.symm)
    obtain ⟨r,pos,inside⟩ := opened.2 a (same ▸ member)
    let F := {q : Half | curve a (r/2) q ≤ 0}
    have capNear : cap a (r/2) ∈ @nhds Half boundaryTopology p := by
      letI : TopologicalSpace Half := boundaryTopology
      exact (capOpen a (r/2) (by positivity)).mem_nhds (.inl same)
    refine ⟨F,Filter.mem_of_superset capNear ?_,
      ordinaryClosed (isClosed_le (curveContinuous _ _) continuous_const),?_⟩
    · rintro q (rfl | hit)
      · simp [F,curve,liftPoint]
      · exact (show curve a (r/2) q < 0 from hit).le
    · intro q hit
      apply small
      apply inside
      change (q.val.1-a)^2 + q.val.2^2 - 2*(r/2)*q.val.2 ≤ 0 at hit
      rcases q.property.eq_or_lt with bottom | above
      · rw [← bottom] at hit
        have horizontal : q.val.1 = a := by
          by_contra different
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr different)]
        exact .inl (Subtype.ext (Prod.ext horizontal bottom.symm))
      · right; change curve a r q < 0; unfold curve; nlinarith [mul_pos pos above]
  · obtain ⟨F,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset (opened.1 p member positive)
    exact ⟨F,nhds_mono finer around,ordinaryClosed closed,inside.trans small⟩
end Tangent

open Tangent
abbrev problem_5_3_201_def := boundaryTopology
abbrev TangentDiskTopology := problem_5_3_201_def

theorem problem_5_3_201_a : @T3Space Half boundaryTopology := by
  have separated := problem_4_1_4_c finer (inferInstance : T2Space Half)
  letI : TopologicalSpace Half := boundaryTopology
  letI := regular
  constructor <;> infer_instance
abbrev TangentDiskRegularHausdorff := problem_5_3_201_a

theorem problem_5_3_201_b : @SeparableSpace Half boundaryTopology := by
  obtain ⟨D,small,dense⟩ := exists_countable_dense Half
  refine @SeparableSpace.mk Half boundaryTopology ⟨D,small,?_⟩
  intro p
  apply (@mem_closure_iff Half boundaryTopology _ _).mpr
  intro U opened member
  rcases p.property.eq_or_lt with zero | positive
  · have same : p = liftPoint p.val.1 := Subtype.ext (Prod.ext rfl zero.symm)
    obtain ⟨r,pos,inside⟩ := opened.2 p.val.1 (same ▸ member)
    let center : Half := ⟨(p.val.1,r),pos.le⟩
    have hit : center ∈ disk p.val.1 r := by
      change curve _ _ center < 0
      simp [curve,center]; nlinarith [sq_pos_of_pos pos]
    obtain ⟨q,inDisk,inD⟩ := mem_closure_iff.mp (dense center) _ (diskOpen _ _) hit
    exact ⟨q,inside (.inr inDisk),inD⟩
  · exact mem_closure_iff_nhds.mp (dense p) U (opened.1 p member positive)
abbrev TangentDiskSeparable := problem_5_3_201_b
theorem problem_5_3_201_c : IsClosed[boundaryTopology] edge ∧
    @IsDiscrete Half boundaryTopology edge := by
  refine ⟨ordinaryClosed (isClosed_eq (by fun_prop) continuous_const),?_⟩
  letI : TopologicalSpace Half := boundaryTopology
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p bottom
  have same : p = liftPoint p.val.1 := Subtype.ext (Prod.ext rfl bottom)
  refine ⟨_,capOpen p.val.1 1 zero_lt_one,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨.inl same,bottom⟩)⟩
  rintro q ⟨equal | member,onEdge⟩
  · exact equal.trans same.symm
  · exact ((positiveHeight member).ne' onEdge).elim
abbrev TangentDiskClosedDiscreteBoundary := problem_5_3_201_c
theorem problem_5_3_201_d : ¬ @NormalSpace Half boundaryTopology := by
  letI : TopologicalSpace Half := boundaryTopology
  letI := problem_5_3_201_b
  intro normal
  have bound := example_5_3_3_bound problem_5_3_201_c.1 problem_5_3_201_c.2
  let embed (a : ℝ) : edge := ⟨liftPoint a,rfl⟩
  have injective : Function.Injective embed := fun _ _ equal =>
    congrArg (fun p : edge => p.val.val.1) equal
  exact bound.not_ge (mk_real ▸ mk_le_of_injective injective)
abbrev TangentDiskNotNormal := problem_5_3_201_d
theorem problem_5_3_201_e : ¬ @LindelofSpace Half boundaryTopology := by
  letI : TopologicalSpace Half := boundaryTopology
  letI := problem_5_3_201_a
  intro small
  exact problem_5_3_201_d theorem_5_3_5.1
abbrev TangentDiskNotLindelof := problem_5_3_201_e

end Wilansky.TopologyForAnalysis.Chapter05
