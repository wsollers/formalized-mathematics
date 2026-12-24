import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter03.Filters
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Tactic.Group

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology Chapter03
open scoped Pointwise
variable {G H : Type*} [Group G] [Group H]

abbrev p257_l07 (X : Type*) [TopologicalSpace X] : AddCommGroup C(X,ℝ) :=
  inferInstance
abbrev ContinuousRealFunctionAddition := @p257_l07 -- 257:4-7 =AddCommGroup

theorem p257_l13 {sequence : ℕ → ℝ} (limit : Tendsto sequence atTop (𝓝 0)) :
    Tendsto (fun n => sequence n + 2) atTop (𝓝 2) := by
  simpa using limit.add_const (2 : ℝ)
abbrev TranslationOfRealNullSequence := @p257_l13 -- 257:12-13

theorem p257_l14 :
    let extended := Chapter06.SimpleExtension (inferInstance : TopologicalSpace ℝ) {2}
    ∃ sequence : ℕ → ℝ, Tendsto sequence atTop (@nhds ℝ extended 0) ∧
      ¬ Tendsto (fun n => sequence n + 2) atTop (@nhds ℝ extended 2) := by
  let usual := (inferInstance : TopologicalSpace ℝ)
  have usualLimit : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (@nhds ℝ usual 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro extended
  refine ⟨fun n => 1 / ((n : ℝ) + 1), ?_, ?_⟩
  · rw [@Chapter06.p111_l37 ℝ usual {2} 0 (by norm_num)]
    exact usualLimit
  · intro translated
    have isolated := @IsOpen.mem_nhds ℝ extended _ _ (Chapter06.extraOpen usual {2})
      (mem_singleton 2)
    obtain ⟨n,hit⟩ := (translated.eventually (eventually_mem_set.mpr isolated)).exists
    have equal : 1 / ((n : ℝ) + 1) + 2 = 2 := hit
    exact (ne_of_gt (by positivity : 0 < 1 / ((n : ℝ) + 1))) (by linarith)
abbrev IsolatingTwoBreaksTranslation := p257_l14 -- 257:13-14

abbrev p257_l20 := Group
abbrev GroupStructure := p257_l20 -- 257:20-28 =Group

theorem p257_l24 (G : Type*) [Group G] : Nonempty G := ⟨1⟩
abbrev GroupIsInhabited := p257_l24 -- 257:23-24

theorem p257_l29 {unit : G} (identity : ∀ x, unit * x = x) : unit = 1 := by
  simpa using identity 1
abbrev UniqueGroupIdentity := @p257_l29 -- 257:28-29

theorem p257_l30 {x y : G} (inverse : x * y = 1) : y = x⁻¹ := by
  rw [← one_mul y, ← inv_mul_cancel x, mul_assoc, inverse, mul_one]
abbrev UniqueGroupInverse := @p257_l30 -- 257:29-30

def p257_l34 (carrier : Set G) (unit : 1 ∈ carrier)
    (difference : ∀ x ∈ carrier, ∀ y ∈ carrier, x * y⁻¹ ∈ carrier) : Subgroup G where
  carrier := carrier
  one_mem' := unit
  inv_mem' := fun {x} member => by simpa using difference 1 unit x member
  mul_mem' := fun {x y} first second => by
    have inverse : y⁻¹ ∈ carrier := by simpa using difference 1 unit y second
    simpa using difference x first _ inverse
abbrev SubgroupFromDifferences := @p257_l34 -- 257:30-258:3

abbrev p258_l03 (S : Subgroup G) := S.Normal
abbrev InvariantSubgroup := @p258_l03 -- 258:3-5 =Subgroup.Normal
abbrev p258_l06 := CommGroup
abbrev CommutativeGroup := p258_l06 -- 258:5-6 =CommGroup

theorem p258_l08 (x : G) (n : ℕ) :
    x ^ 2 = x*x ∧ x ^ 3 = x*x*x ∧ x ^ 0 = 1 ∧ x ^ (-(n : ℤ)) = (x⁻¹)^n :=
  ⟨pow_two _,by rw [pow_three, mul_assoc],pow_zero _,by simp⟩
abbrev GroupPowerConventions := @p258_l08 -- 258:7-8

abbrev p258_l10 (A B : Set G) := A * B
abbrev SetProduct := @p258_l10 -- 258:9-10 =Set.image2
abbrev p258_l11 (x : G) (B : Set G) := (x * ·) '' B
abbrev LeftTranslate := @p258_l11 -- 258:11-12 =Set.image
abbrev p258_l13 (A : Set G) := A⁻¹
abbrev InvertedSet := @p258_l13 -- 258:13-14 =Set.inv
abbrev p258_l15 (A : Set G) (n : ℕ) := A ^ n
abbrev SetPower := @p258_l15 -- 258:15 =Set.NPow
def p258_l17 (B C : Set (Set G)) := image2 (· * ·) B C
abbrev BaseProduct := @p258_l17 -- 258:15-17
def p258_l18 (B : Set (Set G)) := (fun A => A⁻¹) '' B
abbrev InverseBase := @p258_l18 -- 258:18
def p258_l19 (B : Set (Set G)) (n : ℕ) := (fun A => A^n) '' B
abbrev PowerBase := @p258_l19 -- 258:19-21

theorem p258_l17_base {B C : Set (Set G)} (first : IsFilterBase B) (second : IsFilterBase C) :
    IsFilterBase (BaseProduct B C) := by
  obtain ⟨U,left⟩ := first.inhabited
  obtain ⟨V,right⟩ := second.inhabited
  refine ⟨⟨_,U,left,V,right,rfl⟩,?_,?_⟩
  · rintro _ ⟨A,a,D,d,rfl⟩
    obtain ⟨x,hx⟩ := first.nonempty A a
    obtain ⟨y,hy⟩ := second.nonempty D d
    exact ⟨_,mul_mem_mul hx hy⟩
  rintro _ ⟨A,a,D,d,rfl⟩ _ ⟨E,e,F,f,rfl⟩
  obtain ⟨L,l,subL⟩ := first.refines A a E e
  obtain ⟨R,r,subR⟩ := second.refines D d F f
  refine ⟨_,⟨L,l,R,r,rfl⟩,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨mul_mem_mul (subL hx).1 (subR hy).1, mul_mem_mul (subL hx).2 (subR hy).2⟩
abbrev ProductsPreserveFilterBases := @p258_l17_base -- 258:15-17

theorem p258_l18_base {B : Set (Set G)} (base : IsFilterBase B) :
    IsFilterBase (InverseBase B) := by
  refine ⟨base.inhabited.image _,?_,?_⟩
  · rintro _ ⟨A,member,rfl⟩
    obtain ⟨x,inside⟩ := base.nonempty A member
    exact ⟨x⁻¹,by simpa using inside⟩
  rintro _ ⟨A,a,rfl⟩ _ ⟨D,d,rfl⟩
  obtain ⟨E,e,sub⟩ := base.refines A a D d
  exact ⟨_,⟨E,e,rfl⟩,fun _ inside => sub inside⟩
abbrev InversionPreservesFilterBases := @p258_l18_base -- 258:15-18

theorem p258_l19_base {B : Set (Set G)} (base : IsFilterBase B) (n : ℕ) :
    IsFilterBase (PowerBase B n) := by
  have monotonePower : ∀ {A D : Set G}, A ⊆ D → A^n ⊆ D^n := by
    intro A D subset
    induction n with
    | zero => simp
    | succ n previous =>
      rw [pow_succ,pow_succ]
      exact mul_subset_mul previous subset
  refine ⟨base.inhabited.image _,?_,?_⟩
  · rintro _ ⟨A,member,rfl⟩
    obtain ⟨x,inside⟩ := base.nonempty A member
    exact ⟨x^n,pow_mem_pow inside⟩
  rintro _ ⟨A,a,rfl⟩ _ ⟨D,d,rfl⟩
  obtain ⟨E,e,sub⟩ := base.refines A a D d
  exact ⟨_,⟨E,e,rfl⟩,subset_inter (monotonePower (sub.trans inter_subset_left))
    (monotonePower (sub.trans inter_subset_right))⟩
abbrev PowersPreserveFilterBases := @p258_l19_base -- 258:15-21

theorem p258_l25 {A : Type*} [AddCommGroup A] (x : A) : (2 : ℕ) • x = x + x := two_nsmul x
abbrev AdditiveDoubling := @p258_l25 -- 258:22-26
abbrev p258_l27 (S : Subgroup G) (x : G) := LeftTranslate x (S : Set G)
abbrev LeftCoset := @p258_l27 -- 258:27-28
theorem p258_l29 (S : Subgroup G) [S.Normal] (x y : G) :
    (QuotientGroup.mk x : G ⧸ S) * QuotientGroup.mk y = QuotientGroup.mk (x*y) := rfl
abbrev NormalCosetProduct := @p258_l29 -- 258:28-30
abbrev p258_l31 (G : Type*) [TopologicalSpace G] [Group G] := IsTopologicalGroup G
abbrev GroupTopologyLaw := p258_l31 -- 258:31-36 =IsTopologicalGroup
abbrev p258_l37 (G : Type*) [PseudoMetricSpace G] [Group G] := IsTopologicalGroup G
abbrev SemimetricGroup := p258_l37 -- 258:36-37 =IsTopologicalGroup

theorem example_12_1_4 {family : Set (TopologicalSpace G)}
    (valid : ∀ t ∈ family, @IsTopologicalGroup G t _) :
    @IsTopologicalGroup G (sInf family) _ := topologicalGroup_sInf valid
abbrev JoinOfGroupTopologies := @example_12_1_4 -- 260:18-25 topologicalGroup_sInf

abbrev p260_l30 (f : G → H) (multiplicative : ∀ x y, f (x*y) = f x * f y) :=
  MonoidHom.mk' f multiplicative
abbrev HomomorphismFromProducts := @p260_l30 -- 260:27-31 =MonoidHom.mk'
theorem p260_l31 (f : G →* H) : f 1 = 1 := map_one f
abbrev HomomorphismPreservesUnit := @p260_l31 -- 260:31-32 map_one
theorem p260_l32 (f : G →* H) (x : G) : f x⁻¹ = (f x)⁻¹ := map_inv f x
abbrev HomomorphismPreservesInverse := @p260_l32 -- 260:32-33 map_inv
theorem p260_l35 (f : G →* H) (x : G) (n : ℤ) : f (x^n) = (f x)^n := map_zpow f x n
abbrev HomomorphismPreservesIntegerPowers := @p260_l35 -- 260:34-40 map_zpow
def p260_l41 (f : G →* H) := Function.Injective f
abbrev GroupIsomorphismInto := @p260_l41 -- 260:40-41
def p260_l42 [TopologicalSpace G] [TopologicalSpace H] (f : G →* H) :=
  IsHomeomorph f
abbrev TopologicalGroupIsomorphism := @p260_l42 -- 260:41-42
abbrev p260_l43 (G : Type*) [Group G] := G →* G
abbrev Endomorphisms := p260_l43 -- 260:42-43 =MonoidHom
def p260_l44 (f : G →* G) := GroupIsomorphismInto f
abbrev InjectiveEndomorphism := @p260_l44 -- 260:43-44
def p260_l45 [TopologicalSpace G] (f : G →* G) := TopologicalGroupIsomorphism f
abbrev TopologicalAutomorphism := @p260_l45 -- 260:44-45

theorem example_12_1_5 [t : TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H) :
    @IsTopologicalGroup G (TopologicalSpace.induced f t) _ := topologicalGroup_induced f
abbrev WeakGroupTopology := @example_12_1_5 -- 260:46-55 topologicalGroup_induced

variable {ι : Type*} {groups : ι → Type*} [∀ i, Group (groups i)]
  [spaces : ∀ i, TopologicalSpace (groups i)] [∀ i, IsTopologicalGroup (groups i)]
theorem p260_l56 (tests : ∀ i, G →* groups i) :
    @IsTopologicalGroup G (⨅ i, TopologicalSpace.induced (tests i) (spaces i)) _ :=
  topologicalGroup_iInf fun i => example_12_1_5 (tests i)
abbrev InitialGroupTopology := @p260_l56 -- 260:56-58 topologicalGroup_iInf
theorem example_12_1_6 : IsTopologicalGroup (∀ i, groups i) := inferInstance
abbrev ProductsOfTopologicalGroups := @example_12_1_6 -- 260:59-62 Pi.topologicalGroup

end Wilansky.TopologyForAnalysis.Chapter12
