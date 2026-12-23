import Wilansky.TopologyForAnalysis.Chapter04.RealFunctions
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev p076_l31 (f : X → Y) := IsEmbedding f
abbrev HomeomorphismInto := @p076_l31
abbrev p076_l33 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] := X ≃ₜ Y
abbrev HomeomorphismOnto := @p076_l33
theorem example_4_2_3 (S : Set X) : HomeomorphismInto ((↑) : S → X) :=
  IsEmbedding.subtypeVal
abbrev InclusionEmbedding := @example_4_2_3
theorem example_4_2_4 : Continuous[⊥,inferInstance] (@id ℝ) ∧ Function.Bijective (@id ℝ) ∧
    ¬ Continuous[inferInstance,⊥] (@id ℝ) := by
  refine ⟨problem_4_2_2_a _,Function.bijective_id,fun continuous => ?_⟩
  have opened : IsOpen ({0} : Set ℝ) := continuous_def.1 continuous {0} trivial
  obtain ⟨radius,positive,inside⟩ := Metric.isOpen_iff.1 opened 0 rfl
  have member : radius / 2 ∈ Metric.ball (0 : ℝ) radius := by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith
  have zero := mem_singleton_iff.1 (inside member)
  linarith
abbrev DiscreteLineContinuousBijection := example_4_2_4
def example_4_2_5 : ℝ ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun x := ⟨x / (1 + |x|),by
    apply abs_lt.1
    rw [abs_div,abs_of_pos (by positivity : 0 < 1 + |x|),div_lt_one (by positivity)]
    linarith⟩
  invFun y := y.val / (1 - |y.val|)
  left_inv x := by
    have positive : 0 < 1 + |x| := by positivity
    change x / (1 + |x|) / (1 - |x / (1 + |x|)|) = x
    rw [abs_div,abs_of_pos positive,show 1 - |x| / (1 + |x|) = 1 / (1 + |x|) by
      field_simp; ring]
    field_simp
  right_inv y := by
    have positive : 0 < 1 - |y.val| := sub_pos.2 (abs_lt.2 y.property)
    apply Subtype.ext
    change y.val / (1 - |y.val|) / (1 + |y.val / (1 - |y.val|)|) = y.val
    rw [abs_div,abs_of_pos positive,show 1 + |y.val| / (1 - |y.val|) = 1 / (1 - |y.val|) by
      field_simp; ring]
    field_simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    have denominator : Continuous (fun x : ℝ => 1 + |x|) :=
      continuous_const.add continuous_id.abs
    exact continuous_id.div denominator (fun x => ne_of_gt (by positivity : 0 < 1 + |x|))
  continuous_invFun := continuous_subtype_val.div (continuous_const.sub continuous_subtype_val.abs)
    (fun x => ne_of_gt (sub_pos.2 (abs_lt.2 x.property)))
abbrev LineToOpenInterval := example_4_2_5
theorem p076_l52 (x : ℝ) : (example_4_2_5 x : ℝ) = x / (1 + |x|) := rfl
abbrev IntervalCompressionFormula := p076_l52
theorem p076_l54 (x : Ioo (-1 : ℝ) 1) : example_4_2_5.symm x = x.val / (1 - |x.val|) := rfl
abbrev IntervalExpansionFormula := p076_l54

abbrev p078_l31 (f : X → Y) := IsOpenMap f
abbrev OpenMap := @p078_l31
theorem problem_4_2_21 (f : X ≃ Y) : IsOpenMap f ↔ Continuous f.symm := by
  rw [continuous_def]
  have inverse (U : Set X) : f.symm ⁻¹' U = f '' U := by
    ext y; simp [Equiv.eq_symm_apply]
  simp only [inverse,IsOpenMap]
abbrev OpenBijectionContinuousInverse := @problem_4_2_21
theorem problem_4_2_22 {f : X → Y} (continuous : Continuous f) (opened : IsOpenMap f)
    (onto : Function.Surjective f) {B : Set (Set X)} (basis : IsTopologicalBasis B) :
    IsTopologicalBasis ((fun U => f '' U) '' B) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨U,belongs,rfl⟩; exact opened _ (basis.isOpen belongs)
  · intro y V member openV
    obtain ⟨x,rfl⟩ := onto y
    obtain ⟨U,belongs,inside,smaller⟩ := basis.exists_subset_of_mem_open
      (show x ∈ f ⁻¹' V from member) (openV.preimage continuous)
    exact ⟨f '' U,mem_image_of_mem _ belongs,mem_image_of_mem _ inside,image_subset_iff.2 smaller⟩
abbrev OpenSurjectionCarriesBasis := @problem_4_2_22

theorem problem_4_2_23 : ∃ f : ℝ → Bool, Continuous[inferInstance,⊤] f ∧
    Function.Surjective f ∧ @IsOpenMap ℝ Bool inferInstance ⊤ f := by
  classical
  let f := fun x : ℝ => if x ∈ rationals then true else false
  have full (U : Set ℝ) (opened : IsOpen U) (inhabited : U.Nonempty) : f '' U = univ := by
    obtain ⟨a,inside,rat⟩ := (show Dense rationals from Rat.denseRange_cast).inter_open_nonempty
      U opened inhabited
    obtain ⟨b,other,irr⟩ := dense_irrational.inter_open_nonempty U opened inhabited
    apply eq_univ_of_forall
    intro bit
    cases bit
    · exact ⟨b,other,by simp [f,show b ∉ rationals from irr]⟩
    · exact ⟨a,inside,by simp [f,rat]⟩
  refine ⟨f,problem_4_2_2_b _,fun b => ?_,fun U opened => ?_⟩
  · obtain ⟨x,_,equal⟩ := show b ∈ f '' univ by rw [full _ isOpen_univ univ_nonempty]; trivial
    exact ⟨x,equal⟩
  · apply (TopologicalSpace.isOpen_top_iff _).2
    rcases U.eq_empty_or_nonempty with rfl | inhabited
    · exact .inl (image_empty _)
    · exact .inr (full U opened inhabited)
abbrev IndiscreteOpenQuotient := problem_4_2_23

theorem problem_4_2_102 : ∃ S : Set Bool, ∃ f : Bool → Unit, Continuous f ∧
    Function.Surjective f ∧ Dense (f '' S) ∧ ¬ Dense S := by
  refine ⟨{true},fun _ => (),continuous_const,fun _ => ⟨true,rfl⟩,
    fun y => subset_closure ⟨true,rfl,Subsingleton.elim _ _⟩,fun dense => ?_⟩
  have impossible := dense false
  rw [isClosed_singleton.closure_eq] at impossible
  simp at impossible
abbrev DenseImageDoesNotReflectDensity := problem_4_2_102

theorem problem_4_2_106 (f : X → X) (injective : Function.Injective f) :
    @IsEmbedding X X .cofinite .cofinite f := by
  letI : TopologicalSpace X := .cofinite
  refine ⟨⟨?_⟩,injective⟩
  apply TopologicalSpace.ext_iff.2
  intro U
  change IsOpen U ↔ ∃ V, IsOpen V ∧ f ⁻¹' V = U
  constructor
  · intro opened
    rcases U.eq_empty_or_nonempty with rfl | inhabited
    · exact ⟨∅,isOpen_empty,preimage_empty⟩
    refine ⟨(f '' Uᶜ)ᶜ,fun _ => ?_,by rw [preimage_compl,injective.preimage_image,compl_compl]⟩
    rw [compl_compl]
    exact (opened inhabited).image f
  · rintro ⟨V,opened,rfl⟩ ⟨x,inside⟩
    rw [← preimage_compl]
    exact (opened ⟨f x,inside⟩).preimage injective.injOn
abbrev CofiniteInjectionEmbedding := @problem_4_2_106

def p080_l20 (f : X → Y) := ∀ x, ∀ U ∈ 𝓝 x, closure (f '' U) ∈ 𝓝 (f x)
abbrev AlmostOpen := @p080_l20
theorem problem_4_2_116_a {S : Set X} (dense : Dense S) :
    AlmostOpen ((↑) : S → X) := by
  exact fun _ _ near => dense.isDenseInducing_val.closure_image_mem_nhds near
abbrev DenseInclusionAlmostOpen := @problem_4_2_116_a
theorem problem_4_2_116_b : ∃ S : Set ℝ, S ≠ univ ∧ Dense S ∧ IsOpenMap ((↑) : S → ℝ) := by
  refine ⟨{0}ᶜ,by simp,?_,isClosed_singleton.isOpen_compl.isOpenMap_subtype_val⟩
  intro x
  by_cases zero : x = 0
  · subst x
    exact mem_closure_iff_nhdsWithin_neBot.2 inferInstance
  · exact subset_closure zero
abbrev OpenDenseProperInclusion := problem_4_2_116_b
theorem problem_4_2_116_c : rationals ≠ univ ∧ Dense rationals ∧
    ¬ IsOpenMap ((↑) : rationals → ℝ) := by
  have notOpen : ¬ IsOpen rationals := by
    intro opened
    obtain ⟨x,rational,irrational⟩ := dense_irrational.inter_open_nonempty rationals opened ⟨0,zeroRational⟩
    exact irrational rational
  exact ⟨fun full => notOpen (by rw [full]; exact isOpen_univ),Rat.denseRange_cast,
    fun opened => notOpen (by simpa using opened _ isOpen_univ)⟩
abbrev NonopenDenseProperInclusion := problem_4_2_116_c

theorem problem_4_2_204 [Finite X] [Finite Y] (f : X → Y) :
    Continuous f ↔ ∀ x y, KernelOrder x y → KernelOrder (f x) (f y) := by
  constructor
  · intro continuous x y below
    exact (problem_4_1_105_a y).2
      ⟨(problem_4_1_105_a (f y)).1.1.preimage continuous,(problem_4_1_105_a (f y)).1.2⟩ below
  · intro monotone
    refine ⟨fun U opened => isOpen_iff_mem_nhds.2 fun x member => ?_⟩
    exact mem_of_superset ((problem_4_1_105_a x).1.1.mem_nhds (problem_4_1_105_a x).1.2)
      fun y below => (problem_4_1_105_a (f x)).2 ⟨opened,member⟩ (monotone y x below)
abbrev FiniteContinuityByKernelOrder := @problem_4_2_204

end Wilansky.TopologyForAnalysis.Chapter04
