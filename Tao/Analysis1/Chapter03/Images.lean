import Tao.Analysis1.Chapter03.Composition
import Tao.Analysis1.Chapter03.Replacement

/-! §3.4. Direct and inverse images need no inverse map. -/

namespace Tao.Analysis1.Chapter03

open Function
variable {X Y : Type*} (f : X → Y) (A B : Set X) (U V : Set Y)

abbrev definition_3_4_1 := f '' A

abbrev ForwardImage := @definition_3_4_1

theorem p073_l36 : ∃ T : Set Y, T ⊆ Set.univ ∧ T = f '' A := by
  obtain ⟨T, h⟩ := axiom_3_6 A (fun x y => f x = y)
    (fun _ _ _ _ a b => a.symm.trans b)
  exact ⟨T, Set.subset_univ _, Set.ext h⟩

abbrev ImageFromReplacement := @p073_l36

theorem p073_l37 : f '' A = {y ∈ Set.univ | ∃ x ∈ A, f x = y} := by
  ext; simp [Set.mem_image]

abbrev ImageBySpecification := @p073_l37

theorem example_3_4_2 : (fun n : ℕ => 2*n) '' {1,2,3} = {2,4,6} ∧
    ({1,2,3} : Set ℕ).ncard = ({2,4,6} : Set ℕ).ncard := by
  constructor
  · rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    <;> rfl
  · simp [Set.ncard_insert_of_notMem]

abbrev DoubleATriple := example_3_4_2

theorem example_3_4_3 : (fun n : ℤ => n^2) '' {-1,0,1,2} = {0,1,4} ∧
    ({0,1,4} : Set ℤ).ncard < ({-1,0,1,2} : Set ℤ).ncard ∧
    ¬Injective (fun n : ℤ => n^2) := by
  refine ⟨?_, by norm_num [Set.ncard_insert_of_notMem], example_3_3_15.2.2.1⟩
  simp only [Set.image_insert_eq, Set.image_singleton]
  ext x; norm_num <;> omega

abbrev SquareFourInputs := example_3_4_3

theorem p074_l18 (x : X) (y : Y) :
    (x ∈ A → f x ∈ f '' A) ∧ (y ∈ f '' A ↔ ∃ z ∈ A, y = f z) :=
  ⟨fun h => ⟨_, h, rfl⟩, by rw [← p061_l15] <;> rfl⟩

abbrev MembershipInImage := @p074_l18

theorem p074_l22 : (-2 : ℤ)^2 ∈ (fun x : ℤ => x^2) '' {-1,0,1,2} ∧
    (-2 : ℤ) ∉ ({-1,0,1,2} : Set ℤ) :=
  ⟨⟨2, by simp, by norm_num⟩, by norm_num⟩

abbrev WitnessNeedNotBeGivenInput := p074_l22

abbrev definition_3_4_4 := f ⁻¹' U

abbrev BackwardImage := @definition_3_4_4

theorem p074_l30 (x : X) : f x ∈ U ↔ x ∈ f ⁻¹' U := Iff.rfl

abbrev MembershipInPreimage := @p074_l30

theorem example_3_4_5 :
    let d := fun n : ℕ => 2*n
    let S : Set ℕ := {1,2,3}
    d '' S = {2,4,6} ∧ d ⁻¹' S = {1} ∧ d '' S ≠ d ⁻¹' S ∧ d '' (d ⁻¹' S) ≠ S := by
  intro d S
  have k : d ⁻¹' S = {1} := by ext; simp [d, S] <;> omega
  refine ⟨example_3_4_2.1, k, ?_, ?_⟩
  · rw [k]; intro e
    have : 2 ∈ ({1} : Set ℕ) := by rw [← e]; exact ⟨1, by simp [S], rfl⟩
    simp at this
  · rw [k, Set.image_singleton]; intro e
    have : 1 ∈ ({d 1} : Set ℕ) := by rw [e]; simp [S]
    simp [d] at this

abbrev DoublingPullback := example_3_4_5

theorem example_3_4_6 :
    (fun n : ℤ => n^2) ⁻¹' {0,1,4} = {-2,-1,0,1,2} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have k : x^2 ≤ 4 := by omega
    have : -2 ≤ x ∧ x ≤ 2 := by
      constructor
      · by_contra! h; nlinarith [sq_nonneg (x+2)]
      · by_contra! h; nlinarith [sq_nonneg (x-2)]
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num

abbrev FiveSquarePreimages := example_3_4_6

theorem p075_l12 :
    let q := fun x : ℤ => x^2
    let S : Set ℤ := {-1,0,1,2}
    ¬Bijective q ∧ q ⁻¹' (q '' S) ≠ S := by
  intro q S
  refine ⟨fun k => example_3_4_3.2.2 k.1, fun e => p074_l22.2 ?_⟩
  exact (congrArg ((-2 : ℤ) ∈ ·) e).mp p074_l22.1

abbrev PullbackCanEnlarge := p075_l12

theorem exercise_3_4_1 (h : Bijective f) : p072_l25 h '' V = f ⁻¹' V := by
  obtain ⟨l, r⟩ := exercise_3_3_6 h
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact show f (p072_l25 h y) ∈ V by rw [r y]; exact hy
  · exact fun hx => ⟨f x, hx, l x⟩

abbrev ImageUnderInverse := @exercise_3_4_1

theorem remark_3_4_7 (h : Bijective f) :
    Set.image (p072_l25 h) = Set.preimage f := funext fun V => exercise_3_4_1 f V h

abbrev CompatibleInverseNotations := @remark_3_4_7

theorem exercise_3_4_2 : A ⊆ f ⁻¹' (f '' A) ∧ f '' (f ⁻¹' U) ⊆ U :=
  ⟨Set.subset_preimage_image f A, Set.image_preimage_subset f U⟩

abbrev ImagePreimageBounds := @exercise_3_4_2

theorem exercise_3_4_3 : f '' (A ∩ B) ⊆ f '' A ∩ f '' B ∧
    f '' A \ f '' B ⊆ f '' (A \ B) ∧ f '' (A ∪ B) = f '' A ∪ f '' B := by
  refine ⟨Set.image_inter_subset _ _ _, ?_, Set.image_union _ _ _⟩
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  exact ⟨x, ⟨hx, fun hb => hn ⟨x, hb, rfl⟩⟩, rfl⟩

abbrev DirectImageLaws := @exercise_3_4_3

theorem exercise_3_4_3_counterexample :
    let c := fun _ : ℕ => (0 : ℕ)
    let S : Set ℕ := {1}
    let T : Set ℕ := {2}
    c '' (S ∩ T) ≠ c '' S ∩ c '' T ∧ c '' S \ c '' T ≠ c '' (S \ T) := by
  intro c S T
  have h : 0 ∈ c '' T := ⟨2, by simp [T], rfl⟩
  constructor
  · intro e
    have k : 0 ∈ c '' (S ∩ T) := by rw [e]; exact ⟨⟨1, by simp [S], rfl⟩, h⟩
    obtain ⟨x, hx, _⟩ := k
    simp [S,T] at hx
  · intro e
    have k : 0 ∈ c '' S \ c '' T := by rw [e]; exact ⟨1, by simp [S,T], rfl⟩
    exact k.2 h

abbrev BothBoundsCanBeStrict := exercise_3_4_3_counterexample

theorem exercise_3_4_4 : f ⁻¹' (U ∪ V) = f ⁻¹' U ∪ f ⁻¹' V ∧
    f ⁻¹' (U ∩ V) = f ⁻¹' U ∩ f ⁻¹' V ∧ f ⁻¹' (U \ V) = f ⁻¹' U \ f ⁻¹' V :=
  ⟨rfl, rfl, rfl⟩

abbrev PreimageLaws := @exercise_3_4_4

theorem exercise_3_4_5_onto : (∀ S, f '' (f ⁻¹' S) = S) ↔ Surjective f := by
  refine ⟨fun h y => ?_, fun k S => Set.image_preimage_eq _ k⟩
  have hy : y ∈ f '' (f ⁻¹' {y}) := by rw [h] <;> simp
  obtain ⟨x, _, e⟩ := hy
  exact ⟨x, e⟩

abbrev RecoverTargetsIffOnto := @exercise_3_4_5_onto

theorem exercise_3_4_5_injective : (∀ S, f ⁻¹' (f '' S) = S) ↔ Injective f := by
  refine ⟨fun h a b e => ?_, fun k S => Set.preimage_image_eq _ k⟩
  have ha : a ∈ f ⁻¹' (f '' {b}) := ⟨b, rfl, e.symm⟩
  rw [h] at ha
  exact ha

abbrev RecoverSourcesIffInjective := @exercise_3_4_5_injective

end Tao.Analysis1.Chapter03
