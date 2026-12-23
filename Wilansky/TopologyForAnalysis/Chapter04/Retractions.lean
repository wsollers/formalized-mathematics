import Wilansky.TopologyForAnalysis.Chapter04.Maps

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology
universe u
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}

def p077_l05 (r : X → S) := Continuous r ∧ ∀ x : S, r x = x
abbrev Retraction := @p077_l05
def p076_l61 (S : Set X) := ∃ r : X → S, Retraction r
abbrev Retract := @p076_l61
theorem example_4_2_6 {r : X → S} (retracts : Retraction r) : Function.Surjective r :=
  fun x => ⟨x,retracts.2 x⟩
abbrev RetractionSurjective := @example_4_2_6
theorem problem_4_2_24_a (x : X) : Retract ({x} : Set X) :=
  ⟨fun _ => ⟨x,rfl⟩,continuous_const,fun y => Subtype.ext y.property.symm⟩
abbrev SingletonRetract := @problem_4_2_24_a
theorem problem_4_2_24_b (X : Type*) [TopologicalSpace X] : Retract (univ : Set X) :=
  ⟨fun x => ⟨x,trivial⟩,continuous_id.subtype_mk _,fun _ => rfl⟩
abbrev WholeSpaceRetract := problem_4_2_24_b
theorem problem_4_2_25 (outer : Retract S) {T : Set S} (inner : Retract T) :
    Retract (Subtype.val '' T : Set X) := by
  obtain ⟨r,continuous,fixes⟩ := outer
  obtain ⟨s,continuousS,fixesS⟩ := inner
  refine ⟨fun x => ⟨(s (r x)).val.val,mem_image_of_mem _ (s (r x)).property⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp (continuousS.comp continuous))).subtype_mk _,?_⟩
  rintro ⟨_,y,inside,rfl⟩
  apply Subtype.ext
  change (s (r y.val)).val.val = y.val
  rw [fixes y,fixesS ⟨y,inside⟩]
abbrev RetractsCompose := @problem_4_2_25

def positivePart (x : ℝ) : Ici (0 : ℝ) := ⟨max x 0,mem_Ici.mpr (le_max_right x 0)⟩

private theorem positivePartRetraction : Retraction positivePart := by
  constructor
  · unfold positivePart
    apply Continuous.subtype_mk
    exact continuous_id.max continuous_const
  · intro x
    apply Subtype.ext
    change max x.val 0 = x.val
    exact max_eq_left (mem_Ici.mp x.property)

theorem problem_4_2_26 : Retract (Ici (0 : ℝ)) :=
  ⟨positivePart,positivePartRetraction⟩
abbrev ClosedHalfLineRetract := problem_4_2_26
theorem problem_4_2_27_hint {r : X → S} (retracts : Retraction r) :
    S = {x : X | (r x : X) = x} := by
  ext x
  exact ⟨fun inside => congrArg Subtype.val (retracts.2 ⟨x,inside⟩),
    fun equal => (show (r x : X) = x from equal) ▸ (r x).property⟩
abbrev RetractFixedPoints := @problem_4_2_27_hint
theorem problem_4_2_27 [T2Space X] (retracts : Retract S) : IsClosed S := by
  obtain ⟨r,properties⟩ := retracts
  rw [problem_4_2_27_hint properties]
  exact isClosed_eq (continuous_subtype_val.comp properties.1) continuous_id
abbrev HausdorffRetractClosed := @problem_4_2_27

theorem problem_4_2_28_a [Infinite X] (opened : IsOpen[.cofinite] S) (inhabited : S.Nonempty) :
    @Retract X .cofinite S := by
  classical
  letI : TopologicalSpace X := .cofinite
  obtain ⟨a,inside⟩ := inhabited
  let r := fun x : X => if member : x ∈ S then (⟨x,member⟩ : S) else ⟨a,inside⟩
  have fixes : ∀ s : S, r s = s := fun s => by simp [r,s.property]
  refine ⟨r,continuous_iff_isClosed.2 ?_,fixes⟩
  intro A closed
  obtain ⟨B,closedB,rfl⟩ := isClosed_induced_iff.1 closed
  rcases (Chapter02.example_2_1_9 _).1 closedB with rfl | finite
  · simp
  · apply (Chapter02.example_2_1_9 _).2
    right
    refine (finite.union (opened ⟨a,inside⟩)).subset fun x member => ?_
    by_cases inS : x ∈ S
    · left
      change (r x).val ∈ B at member
      rw [fixes ⟨x,inS⟩] at member
      exact member
    · exact .inr inS
abbrev CofiniteOpenRetract := @problem_4_2_28_a
theorem problem_4_2_28_b : @T1Space ℕ .cofinite ∧ @Retract ℕ .cofinite {0}ᶜ ∧
    ¬ IsClosed[.cofinite] ({0}ᶜ : Set ℕ) := by
  letI : TopologicalSpace ℕ := .cofinite
  haveI : T1Space ℕ := p067_l08 ℕ
  refine ⟨inferInstance,problem_4_2_28_a isClosed_singleton.isOpen_compl ⟨1,by simp⟩,?_⟩
  intro closed
  rcases (Chapter02.example_2_1_9 _).1 closed with full | finite
  · simp at full
  · exact (finite_singleton (0 : ℕ)).infinite_compl finite
abbrev NonclosedTOneRetract := problem_4_2_28_b

theorem problem_4_2_29 : ∃ S : Set ℝ, ∃ r : ℝ → S, Retraction r ∧ ¬ IsOpenMap r := by
  refine ⟨Ici 0,positivePart,positivePartRetraction,fun opened => ?_⟩
  let zero : Ici (0 : ℝ) := ⟨0,mem_Ici.mpr le_rfl⟩
  have near := opened (Iio 0) isOpen_Iio
  have member : zero ∈ positivePart '' Iio 0 := ⟨-1,by norm_num,Subtype.ext (by norm_num [positivePart,zero])⟩
  obtain ⟨radius,positive,inside⟩ := Metric.isOpen_iff.1 near zero member
  let y : Ici (0 : ℝ) := ⟨radius / 2,mem_Ici.mpr (half_pos positive).le⟩
  obtain ⟨x,negative,equal⟩ := inside (show y ∈ Metric.ball zero radius by
    change dist (radius / 2) (0 : ℝ) < radius
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  have impossible : max x 0 = radius / 2 := congrArg Subtype.val equal
  rw [max_eq_right (mem_Iio.mp negative).le] at impossible
  linarith
abbrev RetractionNotOpen := problem_4_2_29

theorem problem_4_2_30 (retracts : Retract S) (f : S → Y) (continuous : Continuous f) :
    ∃ extension : X → Y, Continuous extension ∧ ∀ x : S, extension x = f x := by
  obtain ⟨r,continuousR,fixes⟩ := retracts
  exact ⟨f ∘ r,continuous.comp continuousR,fun x => congrArg f (fixes x)⟩
abbrev ExtendFromRetract := @problem_4_2_30
theorem problem_4_2_31 {X : Type u} [TopologicalSpace X] {S : Set X}
    (extend : ∀ (Y : Type u) [TopologicalSpace Y] (f : S → Y), Continuous f →
      ∃ extension : X → Y, Continuous extension ∧ ∀ x : S, extension x = f x) : Retract S :=
  extend S id continuous_id
abbrev ExtensionPropertyForcesRetract := @problem_4_2_31

theorem problem_4_2_32 : (∃ S : Set X, Retract S ∧ Nonempty (S ≃ₜ Y)) ↔
    ∃ (f : X → Y) (g : Y → X), Continuous f ∧ Continuous g ∧ Function.RightInverse g f := by
  constructor
  · rintro ⟨S,⟨r,continuous,fixes⟩,⟨e⟩⟩
    exact ⟨e ∘ r,Subtype.val ∘ e.symm,e.continuous.comp continuous,
      continuous_subtype_val.comp e.symm.continuous,fun y => by simp [fixes]⟩
  · rintro ⟨f,g,first,second,sectionLaw⟩
    let r : X → range g := fun x => ⟨g (f x),mem_range_self _⟩
    have fixes : ∀ x : range g, g (f x) = x.val := by
      rintro ⟨_,y,rfl⟩; exact congrArg g (sectionLaw y)
    refine ⟨range g,⟨r,(second.comp first).subtype_mk _,fun x => Subtype.ext (fixes x)⟩,⟨?_⟩⟩
    exact { toFun := fun x => f x
            invFun := fun y => ⟨g y,mem_range_self _⟩
            left_inv := fun x => Subtype.ext (fixes x)
            right_inv := sectionLaw
            continuous_toFun := first.comp continuous_subtype_val
            continuous_invFun := second.subtype_mk _ }
abbrev SplitMapRetractCharacterization := @problem_4_2_32

theorem problem_4_3_7 [NormalSpace X] (retracts : Retract S) : NormalSpace S := by
  obtain ⟨r,continuous,fixes⟩ := retracts
  constructor
  intro A B closedA closedB apart
  obtain ⟨U,V,openU,openV,containsA,containsB,separated⟩ :=
    normal_separation (closedA.preimage continuous) (closedB.preimage continuous)
      (Disjoint.preimage r apart)
  refine ⟨Subtype.val ⁻¹' U,Subtype.val ⁻¹' V,openU.preimage continuous_subtype_val,
    openV.preimage continuous_subtype_val,?_,?_,Disjoint.preimage _ separated⟩
  · intro x inside; exact containsA (show r x ∈ A by rwa [fixes])
  · intro x inside; exact containsB (show r x ∈ B by rwa [fixes])
abbrev RetractPreservesNormality := @problem_4_3_7

end Wilansky.TopologyForAnalysis.Chapter04
