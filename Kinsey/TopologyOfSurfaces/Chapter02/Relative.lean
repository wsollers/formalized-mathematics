import Kinsey.TopologyOfSurfaces.Chapter02.PlaneSets
import Kinsey.TopologyOfSurfaces.Chapter02.SetOperations

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric
noncomputable section

theorem figure_2_7 : IsOpen (Ioo (-1 : ℝ) 1) ∧
    ¬ IsOpen (Complex.ofReal '' Ioo (-1 : ℝ) 1) ∧
    ∀ x ∈ axis, ∀ r > 0, (∃ z ∈ ball x r, 0 < z.im) ∧ (∃ z ∈ ball x r, z.im < 0) := by
  refine ⟨isOpen_Ioo, fun h => ?_, fun _ hx _ hr => axisSides hx hr⟩
  have hm : (0 : ℂ) ∈ Complex.ofReal '' Ioo (-1 : ℝ) 1 :=
    ⟨0, by constructor <;> norm_num, by simp⟩
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp h 0 hm
  obtain ⟨z, hz, hp⟩ := (axisSides (x := 0) rfl hr).1
  obtain ⟨a, _, rfl⟩ := hs hz
  simp at hp
abbrev EmbeddedInterval := figure_2_7

theorem p022_l08 : IsOpen (univ : Set ℝ) ∧ IsClosed (univ : Set ℝ) ∧ ¬ IsOpen axis :=
  ⟨isOpen_univ, isClosed_univ, exercise_2_1_4.1⟩
abbrev DifferentAmbientSpaces := p022_l08

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def definition_2_13 (A : Set X) (x : A) (r : ℝ) := ball (x : X) r ∩ A
abbrev RelativeDisc := @definition_2_13

theorem p022_l15 {f : X → Y} (h : Isometry f) (x : X) (r : ℝ) :
    ball (f x) r ∩ range f = f '' ball x r := by
  ext y
  constructor
  · rintro ⟨hy, z, rfl⟩
    exact ⟨z, mem_ball.mpr (by rw [← h.dist_eq z x]; exact hy), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_ball.mpr (by rw [h.dist_eq]; exact hz), mem_range_self _⟩
abbrev IsometricSection := @p022_l15

theorem p022_l20 (k m : ℕ) (x : Point k) (r : ℝ) :
    let f : Point k → EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
      fun z => WithLp.toLp 2 (Sum.elim (fun i => z i) (fun _ => 0))
    ball (f x) r ∩ range f = f '' ball x r := by
  intro f
  apply p022_l15
  apply Isometry.of_dist_eq
  intro a b
  simp [f, EuclideanSpace.dist_eq, Fintype.sum_sum_type]
abbrev PaddingWithZeros := p022_l20

abbrev traceSet (A B : Set X) := (Subtype.val : A → X) ⁻¹' B
abbrev relOpen (A B : Set X) := IsOpen (traceSet A B)
abbrev relClosed (A B : Set X) := IsClosed (traceSet A B)

theorem definition_2_2_prime_1 {A B : Set X} (_ : B ⊆ A) (x : A) :
    x ∈ interior (traceSet A B) ↔ ∃ r > 0, definition_2_13 A x r ⊆ B := by
  rw [definition_2_2_1]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, fun y hy => h (show (⟨y,hy.2⟩ : A) ∈ ball x r from hy.1)⟩,
    fun ⟨r, hr, h⟩ => ⟨r, hr, fun y hy => h ⟨hy,y.property⟩⟩⟩
abbrev RelativeInteriorPoint := @definition_2_2_prime_1

theorem definition_2_2_prime_2 {A B : Set X} (_ : B ⊆ A) (x : A) :
    x ∈ interior (traceSet A B)ᶜ ↔ ∃ r > 0, definition_2_13 A x r ⊆ A \ B := by
  have he : (traceSet A B)ᶜ = traceSet A (A \ B) := by
    ext y
    simp [traceSet, y.property]
  rw [he]
  exact definition_2_2_prime_1 sdiff_subset x
abbrev RelativeExteriorPoint := @definition_2_2_prime_2

theorem definition_2_2_prime_3 {A B : Set X} (_ : B ⊆ A) (x : A) :
    x ∈ closure (traceSet A B) ↔ ∀ r > 0, (definition_2_13 A x r ∩ B).Nonempty := by
  rw [exercise_2_2]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hb⟩ := h r hr
    exact ⟨y, ⟨hy,y.property⟩, hb⟩
  · intro h r hr
    obtain ⟨y, ⟨hy, ha⟩, hb⟩ := h r hr
    exact ⟨⟨y,ha⟩, hy, hb⟩
abbrev RelativeAdherence := @definition_2_2_prime_3

theorem definition_2_3_prime {A B : Set X} (h : B ⊆ A) :
    relOpen A B ↔ ∀ x ∈ B, ∃ r > 0, ball x r ∩ A ⊆ B := by
  rw [relOpen, definition_2_3]
  exact ⟨fun k x hx => (definition_2_2_prime_1 h ⟨x,h hx⟩).mp (k _ hx),
    fun k x hx => (definition_2_2_prime_1 h x).mpr (k x hx)⟩
abbrev OpenInSubspace := @definition_2_3_prime

theorem p024_l13 {A B C : Set X} (h : relOpen A B) (k : relOpen A C) :
    relOpen A (B ∪ C) ∧ relOpen A (B ∩ C) := exercise_2_13 h k
abbrev RelativeBinaryOperations := @p024_l13

private theorem traces {A B C : Set X} (h : B ⊆ A) :
    traceSet A C = traceSet A B ↔ B = A ∩ C := by
  constructor
  · intro he
    ext x
    by_cases ha : x ∈ A
    · have he' : x ∈ C ↔ x ∈ B := Set.ext_iff.mp he ⟨x,ha⟩
      exact ⟨fun hx => ⟨ha, he'.mpr hx⟩, fun hx => he'.mp hx.2⟩
    · exact iff_of_false (fun hb => ha (h hb)) (fun hx => ha hx.1)
  · rintro rfl
    ext x
    simp [traceSet, x.property]

theorem theorem_2_14_1 {A B : Set X} (h : B ⊆ A) :
    relOpen A B ↔ ∃ O, IsOpen O ∧ B = A ∩ O := by
  rw [relOpen, isOpen_induced_iff (f := (Subtype.val : A → X))]
  exact exists_congr fun _ => and_congr_right' (traces h)
abbrev AmbientOpenTrace := @theorem_2_14_1

theorem theorem_2_14_2 {A B : Set X} (h : B ⊆ A) :
    relClosed A B ↔ ∃ C, IsClosed C ∧ B = A ∩ C := by
  rw [relClosed, isClosed_induced_iff (f := (Subtype.val : A → X))]
  exact exists_congr fun _ => and_congr_right' (traces h)
abbrev AmbientClosedTrace := @theorem_2_14_2

theorem figure_2_8 : ball (1 : ℝ) (1/2) ∩ Icc (-1) 1 = Ioc (1/2) 1 ∧
    relOpen (Icc (-1 : ℝ) 1) (Ioc (1/2) 1) ∧ ¬ IsOpen (Ioc (1/2 : ℝ) 1) := by
  have e : ball (1 : ℝ) (1/2) ∩ Icc (-1) 1 = Ioc (1/2) 1 := by
    ext x
    rw [Real.ball_eq_Ioo, mem_inter_iff, mem_Ioo, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h,_⟩,_,k⟩; exact ⟨by linarith,k⟩
    · rintro ⟨h,k⟩; exact ⟨⟨by linarith, by linarith⟩,by linarith,k⟩
  refine ⟨e,(theorem_2_14_1 (by rw [← e]; exact inter_subset_right)).mpr
    ⟨_, isOpen_ball, e.symm.trans (inter_comm _ _)⟩,fun h => ?_⟩
  have hm : (1 : ℝ) ∈ interior (Ioc (1/2) 1) := by rw [h.interior_eq]; norm_num
  simp [interior_Ioc] at hm
abbrev OneSidedDisc := figure_2_8

theorem exercise_2_19 (A : Set X) : relOpen A A ∧ relClosed A A :=
  ⟨(theorem_2_14_1 Subset.rfl).mpr ⟨univ, isOpen_univ, (inter_univ _).symm⟩,
    (theorem_2_14_2 Subset.rfl).mpr ⟨univ, isClosed_univ, (inter_univ _).symm⟩⟩
abbrev RelativeWhole := @exercise_2_19

theorem exercise_2_20 (A : Set X) : relOpen A ∅ ∧ relClosed A ∅ :=
  ⟨isOpen_empty, isClosed_empty⟩
abbrev RelativeEmpty := @exercise_2_20

theorem exercise_2_21 : ∃ A B : Set (Point 3), B ⊆ A ∧ relOpen A B ∧ ¬ IsOpen B :=
  ⟨{0}, {0}, Subset.rfl, (exercise_2_19 _).1, not_isOpen_singleton _⟩
abbrev SpatialSingleton := exercise_2_21

private theorem traceDiff (A B : Set X) : traceSet A (A \ B) = (traceSet A B)ᶜ := by
  ext x
  simp [traceSet, x.property]

theorem exercise_2_22 {A B : Set X} (_ : B ⊆ A) : relOpen A B ↔ relClosed A (A \ B) := by
  simp only [relOpen,relClosed,traceDiff,isClosed_compl_iff]
abbrev RelativeOpenComplement := @exercise_2_22

theorem exercise_2_23 {A B : Set X} (_ : B ⊆ A) : relClosed A B ↔ relOpen A (A \ B) := by
  simp only [relOpen,relClosed,traceDiff,isOpen_compl_iff]
abbrev RelativeClosedComplement := @exercise_2_23

theorem p025_l09 {A B : Set X} (h : B ⊆ A) :
    relClosed A B ↔ ∀ x ∈ A \ B, ∃ r > 0, ball x r ∩ A ⊆ A \ B := by
  rw [exercise_2_23 h,definition_2_3_prime sdiff_subset]
abbrev RelativeClosedByDiscs := @p025_l09

end
end Kinsey.TopologyOfSurfaces.Chapter02
