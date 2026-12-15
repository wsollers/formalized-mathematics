import Bartle.RealAnalysis.Chapter01.Sets
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Function

/-! §1.1. Graphs of total maps and the two set-valued operations. -/

namespace Bartle.RealAnalysis.Chapter01

open Set Function
variable {A B : Type*}

abbrev p017_l07 (A B : Type*) := A → B

def definition_1_1_6 (G : Set (A × B)) := ∀ x : A, ∃! y, (x,y) ∈ G

theorem p017_l10 (G : Set (A × B)) :
    definition_1_1_6 G ↔ ∃! f : A → B, G = graphOn f univ := by
  constructor
  · intro h
    let f := fun x => Classical.choose (h x)
    have hf (x) : (x,f x) ∈ G := (Classical.choose_spec (h x)).1
    refine ⟨f, ?_, ?_⟩
    · ext ⟨x,y⟩
      simp only [mem_graphOn, mem_univ, true_and]
      exact ⟨fun hy => (h x).unique (hf x) hy, by rintro rfl; exact hf x⟩
    · intro g hg
      funext x
      refine (h x).unique ?_ (hf x)
      rw [hg]
      simp
  · rintro ⟨f,rfl,_⟩ x
    exact ⟨f x, by simp, fun y hy => (mem_graphOn.mp hy).2.symm⟩

abbrev p017_l20 (G : Set (A × B)) := (Prod.fst '' G, Prod.snd '' G)

theorem p017_l18_counterexample :
    let G : Set (Unit × Unit) := ∅
    (∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z) ∧ ¬definition_1_1_6 G := by
  intro G
  refine ⟨fun _ _ _ h => (notMem_empty _ h).elim, fun h => ?_⟩
  obtain ⟨y,hy⟩ := (h ()).exists
  exact notMem_empty _ hy

theorem p017_l18_corrected (G : Set (A × B)) :
    definition_1_1_6 G ↔ (p017_l20 G).1 = univ ∧
      ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z := by
  constructor
  · intro h
    refine ⟨eq_univ_of_forall fun x => ?_, fun x _ _ => (h x).unique⟩
    obtain ⟨y,hy⟩ := (h x).exists
    exact ⟨(x,y),hy,rfl⟩
  · rintro ⟨hd,hu⟩ x
    have hx : x ∈ (p017_l20 G).1 := by rw [hd]; exact mem_univ _
    change x ∈ Prod.fst '' G at hx
    obtain ⟨⟨a,b⟩,hab,ha⟩ := hx
    change a = x at ha
    subst a
    exact existsUnique_of_exists_of_unique ⟨b,hab⟩ (hu x)

theorem p017_l25 (f : A → B) (a : A) :
    ∃! p ∈ graphOn f univ, p.1 = a := by
  refine ⟨(a,f a), ⟨by simp, rfl⟩, ?_⟩
  rintro ⟨x,y⟩ ⟨hp,hx⟩
  change x = a at hx
  subst x
  exact Prod.ext rfl (mem_graphOn.mp hp).2.symm

theorem p017_l31 (f : A → B) (a : A) (b : B) :
    (a,b) ∈ graphOn f univ ↔ b = f a := by simp [eq_comm]

theorem figure_1_1_4 (f : A → B) :
    p017_l20 (graphOn f univ) = (univ, range f) ∧ range f ⊆ univ ∧
    range (fun _ : Bool => false) ⊂ univ := by
  refine ⟨Prod.ext ?_ ?_, subset_univ _, ssubset_iff_exists.mpr
    ⟨subset_univ _, true, mem_univ _, by simp⟩⟩
  · change Prod.fst '' graphOn f univ = univ
    exact eq_univ_of_forall fun x => ⟨(x,f x), by simp, rfl⟩
  · change Prod.snd '' graphOn f univ = range f
    ext y
    constructor
    · rintro ⟨⟨x,b⟩,h,rfl⟩
      exact ⟨x,(mem_graphOn.mp h).2⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,f x),by simp,rfl⟩

theorem figure_1_1_5 (f : A → B) :
    (∀ x, (rangeFactorization f x).val = f x) ∧ Surjective (rangeFactorization f) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

theorem figure_1_1_6 (f : A → B) (D : Set A) (x : A) :
    ((∃ y, (x,y) ∈ graphOn f D) ↔ x ∈ D) ∧
    (∃ g : Bool → Bool, g false = g true) ∧ (∃ g : Bool → Bool, g false ≠ g true) :=
  ⟨⟨fun ⟨_,h⟩ => (mem_graphOn.mp h).1, fun h => ⟨f x,mem_graphOn.mpr ⟨h,rfl⟩⟩⟩,
    ⟨fun _ => true,rfl⟩, ⟨id,by decide⟩⟩

abbrev definition_1_1_7_direct (f : A → B) (E : Set A) := f '' E

abbrev definition_1_1_7_inverse (f : A → B) (H : Set B) := f ⁻¹' H

theorem figure_1_1_7 (f : A → B) (E : Set A) (H : Set B) (x : A) (y : B) :
    (y ∈ definition_1_1_7_direct f E ↔ ∃ a ∈ E, y = f a) ∧
    (x ∈ definition_1_1_7_inverse f H ↔ f x ∈ H) := by
  refine ⟨?_, Iff.rfl⟩
  simp [Set.mem_image,eq_comm]

noncomputable abbrev square (x : ℝ) := x^2

theorem square_bounds {x r : ℝ} (hr : 0 ≤ r) :
    x^2 ≤ r^2 ↔ -r ≤ x ∧ x ≤ r := by
  constructor
  · intro h
    constructor
    · by_contra! h'
      nlinarith [mul_pos (show 0 < -x-r by linarith) (show 0 < -x+r by linarith)]
    · by_contra! h'
      nlinarith [mul_pos (show 0 < x-r by linarith) (show 0 < x+r by linarith)]
  · rintro ⟨h,k⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ r+x by linarith)]

theorem square_segment (r : ℝ) (hr : 0 ≤ r) :
    square '' Icc 0 r = Icc 0 (r^2) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨sq_nonneg _, (square_bounds hr).mpr ⟨by linarith,h⟩⟩
  · rintro ⟨hy,h⟩
    have e := Real.sq_sqrt hy
    exact ⟨√y, ⟨Real.sqrt_nonneg _, ((square_bounds hr).mp (e.le.trans h)).2⟩, e⟩

theorem example_1_1_8_a_image : square '' Icc 0 2 = Icc 0 4 := by
  norm_num [square_segment 2 (by norm_num)]

theorem example_1_1_8_a_preimage :
    square ⁻¹' Icc 0 4 = Icc (-2) 2 ∧ square ⁻¹' (square '' Icc 0 2) ≠ Icc 0 2 := by
  have e : square ⁻¹' Icc 0 4 = Icc (-2) 2 := by
    ext x
    change (0 ≤ x^2 ∧ x^2 ≤ 4) ↔ _
    rw [and_iff_right (sq_nonneg x), show (4 : ℝ) = 2^2 by norm_num]
    exact square_bounds (by norm_num)
  refine ⟨e, ?_⟩
  rw [example_1_1_8_a_image, e]
  intro he
  have h : (-2 : ℝ) ∈ Icc 0 2 := he ▸ (show (-2 : ℝ) ∈ Icc (-2) 2 by norm_num)
  norm_num at h

theorem example_1_1_8_a_targets :
    square '' (square ⁻¹' Icc 0 4) = Icc 0 4 ∧
    square '' (square ⁻¹' Icc (-1) 1) = Icc 0 1 ∧
    square '' (square ⁻¹' Icc (-1) 1) ≠ Icc (-1) 1 := by
  have hr (y : ℝ) : y ∈ range square ↔ 0 ≤ y := by
    constructor
    · rintro ⟨x,rfl⟩; exact sq_nonneg _
    · exact fun h => ⟨√y,Real.sq_sqrt h⟩
  simp only [image_preimage_eq_range_inter]
  refine ⟨?_, ?_, ?_⟩
  · ext y; simp only [mem_inter_iff, hr, mem_Icc]; tauto
  · ext y
    simp only [mem_inter_iff, hr, mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith [h.1],h.2⟩⟩
  · intro e
    have h := (Set.ext_iff.mp e (-1)).mpr (by norm_num)
    norm_num [hr] at h

theorem example_1_1_8_b (f : A → B) (G H : Set B) :
    f ⁻¹' (G ∩ H) = (f ⁻¹' G) ∩ (f ⁻¹' H) := rfl

abbrev MappingType := @p017_l07
abbrev FunctionalGraph := @definition_1_1_6
abbrev GraphCorrespondence := @p017_l10
abbrev DomainAndRange := @p017_l20
abbrev MissingVerticalFiber := @p017_l18_counterexample
abbrev VerticalFiberCriterion := @p017_l18_corrected
abbrev VerticalLines := @p017_l25
abbrev Evaluation := @p017_l31
abbrev GraphProjections := @figure_1_1_4
abbrev Transformation := @figure_1_1_5
abbrev MachineInputs := @figure_1_1_6
abbrev DirectImage := @definition_1_1_7_direct
abbrev InverseImage := @definition_1_1_7_inverse
abbrev ImageTests := @figure_1_1_7
abbrev SquareImage := @example_1_1_8_a_image
abbrev SquarePreimage := @example_1_1_8_a_preimage
abbrev SquareRoundTrips := @example_1_1_8_a_targets
abbrev PreimageIntersection := @example_1_1_8_b

end Bartle.RealAnalysis.Chapter01
