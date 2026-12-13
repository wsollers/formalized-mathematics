import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §13.6.3. The book requires an isometry to be onto. An unbundled
`Isometry` is what the book calls an embedding. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace
universe u

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem p864_l23 (h : X ≃ₜ Y) (S : Set X) :
    (IsCompact (h '' S) ↔ IsCompact S) ∧ (IsSeparable (h '' S) ↔ IsSeparable S) := by
  refine ⟨h.isCompact_image, ?_, fun hs => hs.image h.continuous⟩
  intro hs
  have he : h.symm '' (h '' S) = S := h.toEquiv.symm_image_image S
  rw [← he]
  exact hs.image h.symm.continuous

abbrev HomeomorphismsPreserveCompactnessAndSeparability := @p864_l23

def p864_l24 (h : X ≃ₜ Y) (S : Set X) : S ≃ₜ (h '' S) :=
  h.isEmbedding.homeomorphImage S

abbrev HomeomorphicSubspacesUnderRestriction := @p864_l24

private def intervalFromLine {a b : ℝ} (hab : a < b) : ℝ ≃ₜ Ioo a b := by
  have hp := sub_pos.mpr hab
  let f : Ioo (-1 : ℝ) 1 → Ioo a b := fun x =>
    ⟨((b - a) * x.val + a + b) / 2, by
      constructor
      · nlinarith [mul_lt_mul_of_pos_left x.property.1 hp]
      · nlinarith [mul_lt_mul_of_pos_left x.property.2 hp]⟩
  have hm : StrictMono f := by
    intro x y h
    change ((b - a) * x.val + a + b) / 2 < ((b - a) * y.val + a + b) / 2
    linarith [mul_lt_mul_of_pos_left (show x.val < y.val from h) hp]
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨(2 * y.val - a - b) / (b - a), ?_⟩, Subtype.ext ?_⟩
    · exact ⟨(lt_div_iff₀ hp).mpr (by linarith [y.property.1]),
        (div_lt_iff₀ hp).mpr (by linarith [y.property.2])⟩
    · change ((b - a) * ((2 * y.val - a - b) / (b - a)) + a + b) / 2 = y.val
      rw [mul_div_cancel₀ _ hp.ne']
      ring
  exact ((orderIsoIooNegOneOne ℝ).trans (hm.orderIsoOfSurjective f hs)).toHomeomorph

theorem p865_l04 :
    Nonempty (Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ)) ∧
    Bornology.IsBounded (Ioo (0 : ℝ) 1) ∧ ¬ Bornology.IsBounded (Ioi (0 : ℝ)) :=
  ⟨⟨(intervalFromLine zero_lt_one).symm.trans Real.expOrderIso.toHomeomorph⟩,
    Metric.isBounded_Ioo _ _, fun h => not_bddAbove_Ioi _ h.bddAbove⟩

abbrev HomeomorphicBoundedIntervalAndUnboundedRay := p865_l04

abbrev definition_13_40 (X Y : Type*) [MetricSpace X] [MetricSpace Y] := X ≃ᵢ Y

abbrev OntoIsometry := definition_13_40

abbrev definition_13_40_spaces (X Y : Type*) [MetricSpace X] [MetricSpace Y] :=
  Nonempty (X ≃ᵢ Y)

abbrev IsometricSpaces := definition_13_40_spaces

def definition_13_40_property (P : (A : Type u) → [MetricSpace A] → Prop) : Prop :=
  ∀ (A B : Type u) [MetricSpace A] [MetricSpace B], (A ≃ᵢ B) → P A → P B

abbrev MetricInvariant := definition_13_40_property

theorem p865_l16 {P : (A : Type u) → [MetricSpace A] → Prop} (hP : MetricInvariant P)
    {A B : Type u} [MetricSpace A] [MetricSpace B] (e : A ≃ᵢ B) : P A ↔ P B :=
  ⟨hP A B e, hP B A e.symm⟩

abbrev IsometricSpacesShareEveryMetricProperty := @p865_l16

theorem definition_13_40_iff (f : X → Y) :
    (∃ e : X ≃ᵢ Y, ⇑e = f) ↔
      Function.Surjective f ∧ ∀ x y, dist (f x) (f y) = dist x y := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.surjective, e.dist_eq⟩
  · rintro ⟨hs, hd⟩
    have hi : Isometry f := isometry_iff_dist_eq.mpr hd
    exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hi.injective, hs⟩, isometry_toFun := hi }, rfl⟩

abbrev OntoIsometryExactlySurjectiveDistancePreserver := @definition_13_40_iff

theorem p865_l17 (f : X → Y) :
    (∃ e : X ≃ᵢ Y, ⇑e = f) ↔
      ∃ h : X ≃ₜ Y, ⇑h = f ∧ ∀ x y, dist (h x) (h y) = dist x y := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toHomeomorph, rfl, e.dist_eq⟩
  · rintro ⟨h, rfl, hd⟩
    exact (definition_13_40_iff _).mpr ⟨h.surjective, hd⟩

abbrev OntoIsometriesAreExactlyDistancePreservingHomeomorphisms := @p865_l17

private theorem subtypeDiam13 (S : Set X) : Metric.diam S = Metric.diam (Set.univ : Set S) := by
  simpa only [Subtype.range_coe] using (isometry_subtype_coe (s := S)).diam_range

theorem isometricSubspacesDiam {S : Set X} {T : Set Y} (e : S ≃ᵢ T) :
    Metric.diam S = Metric.diam T :=
  (subtypeDiam13 S).trans (e.diam_univ.trans (subtypeDiam13 T).symm)

def translateInterval {a b c d : ℝ} (h : b - a = d - c) : Ioo a b ≃ᵢ Ioo c d :=
  IsometryEquiv.mk'
    (fun x => ⟨x.val + (c - a), by constructor <;> linarith [x.property.1, x.property.2]⟩)
    (fun y => ⟨y.val - (c - a), by constructor <;> linarith [y.property.1, y.property.2]⟩)
    (fun y => Subtype.ext (sub_add_cancel _ _))
    (isometry_iff_dist_eq.mpr fun x y => dist_add_right x.val y.val (c - a))

theorem example_13_41 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Nonempty (Ioo a b ≃ₜ Ioo c d) ∧
    (Nonempty (Ioo a b ≃ᵢ Ioo c d) ↔ b - a = d - c) := by
  refine ⟨⟨(intervalFromLine hab).symm.trans (intervalFromLine hcd)⟩, ?_,
    fun h => ⟨translateInterval h⟩⟩
  rintro ⟨e⟩
  simpa only [Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le] using isometricSubspacesDiam e

abbrev OpenIntervalsAreIsometricExactlyForEqualLengths := @example_13_41

theorem example_13_42 :
    ∃ e : range (fun n : ℕ => (n : ℝ) + 1) ≃ᵢ range (fun n : ℕ => (n : ℝ)),
      ∀ x, (e x).val = x.val - 1 := by
  let f : range (fun n : ℕ => (n : ℝ) + 1) → range (fun n : ℕ => (n : ℝ)) :=
    fun x => ⟨x.val - 1, by
      obtain ⟨n, hn⟩ := x.property
      exact ⟨n, by rw [← hn]; simp⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨_, n, rfl⟩
    exact ⟨⟨(n : ℝ) + 1, n, rfl⟩, Subtype.ext (add_sub_cancel_right _ _)⟩
  obtain ⟨e, he⟩ := (definition_13_40_iff f).mpr
    ⟨hs, fun x y => dist_sub_right x.val y.val 1⟩
  exact ⟨e, fun x => congrArg Subtype.val (congrFun he x)⟩

abbrev SubtractOneFromPositiveIntegers := example_13_42

abbrev p867_l04 (f : X → Y) := Isometry f

abbrev MetricEmbedding := @p867_l04

theorem p867_l05 (f : X → Y) (hf : Isometry f) :
    ∃ e : X ≃ᵢ range f, ∀ x, (e x).val = f x :=
  ⟨hf.isometryEquivOnRange, fun _ => rfl⟩

abbrev EmbeddingsIdentifyTheirSourceWithTheRange := @p867_l05

theorem exercise_13_6_46_a (A : Type*) [MetricSpace A] : Nonempty (A ≃ᵢ A) :=
  ⟨IsometryEquiv.refl A⟩

abbrev IsometricSpacesReflexive := exercise_13_6_46_a

theorem exercise_13_6_46_b (h : Nonempty (X ≃ᵢ Y)) : Nonempty (Y ≃ᵢ X) :=
  h.map IsometryEquiv.symm

abbrev IsometricSpacesSymmetric := @exercise_13_6_46_b

theorem exercise_13_6_46_c (h : Nonempty (X ≃ᵢ Y)) (k : Nonempty (Y ≃ᵢ Z)) :
    Nonempty (X ≃ᵢ Z) := by
  obtain ⟨e⟩ := h
  obtain ⟨g⟩ := k
  exact ⟨e.trans g⟩

abbrev IsometricSpacesTransitive := @exercise_13_6_46_c

abbrev tailFromTwo : Set ℝ := range fun n : ℕ => (n : ℝ) + 2

theorem note_330 :
    (∃ f : tailFromTwo → (insert (0 : ℝ) tailFromTwo : Set ℝ), Isometry f) ∧
    (∃ g : (insert (0 : ℝ) tailFromTwo : Set ℝ) → tailFromTwo, Isometry g) ∧
    ¬ Nonempty (tailFromTwo ≃ᵢ (insert (0 : ℝ) tailFromTwo : Set ℝ)) := by
  refine ⟨⟨fun x => ⟨x.val, Or.inr x.property⟩, fun _ _ => rfl⟩, ?_, ?_⟩
  · have shift (x : (insert (0 : ℝ) tailFromTwo : Set ℝ)) : x.val + 2 ∈ tailFromTwo := by
      rcases x.property with hx | ⟨n, hn⟩
      · exact ⟨0, by rw [hx] <;> simp⟩
      · exact ⟨n + 2, by rw [← hn]; push_cast <;> ring⟩
    exact ⟨fun x => ⟨x.val + 2, shift x⟩,
      isometry_iff_dist_eq.mpr fun x y => dist_add_right x.val y.val 2⟩
  · rintro ⟨e⟩
    let z : (insert (0 : ℝ) tailFromTwo : Set ℝ) := ⟨0, Or.inl rfl⟩
    obtain ⟨x, hx⟩ := e.surjective z
    obtain ⟨n, hn⟩ := x.property
    let y : tailFromTwo := ⟨((n + 1 : ℕ) : ℝ) + 2, n + 1, rfl⟩
    have hxy : dist y x = 1 := by
      change dist (((n + 1 : ℕ) : ℝ) + 2) x.val = 1
      rw [Real.dist_eq, ← hn]
      push_cast
      rw [show (n : ℝ) + 1 + 2 - (n + 2) = 1 by ring, abs_one]
    have hd := (e.dist_eq y x).trans hxy
    rw [hx] at hd
    change dist (e y).val (0 : ℝ) = 1 at hd
    rw [Real.dist_eq, sub_zero] at hd
    rcases (e y).property with h | ⟨m, hm⟩
    · rw [h, abs_zero] at hd
      exact zero_ne_one hd
    · rw [← hm, abs_of_nonneg (by positivity)] at hd
      linarith [Nat.cast_nonneg (α := ℝ) m]

abbrev MutualTranslationsFailToPreserveTheIsolatedZeroGap := note_330

theorem exercise_13_6_47 :
    ∃ A B : Set ℝ, (∃ S : Set B, Nonempty (A ≃ᵢ S)) ∧
      (∃ T : Set A, Nonempty (B ≃ᵢ T)) ∧ ¬ Nonempty (A ≃ᵢ B) := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩, hn⟩ := note_330
  exact ⟨tailFromTwo, (insert (0 : ℝ) tailFromTwo : Set ℝ), ⟨range f, ⟨hf.isometryEquivOnRange⟩⟩,
    ⟨range g, ⟨hg.isometryEquivOnRange⟩⟩, hn⟩

abbrev MutualMetricEmbeddingsDoNotGiveAnIsometry := exercise_13_6_47

theorem exercise_13_6_48 (e : X ≃ᵢ Y) :
    (∃ h : X ≃ₜ Y, ⇑h = ⇑e) ∧
    ∃ g : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 2, ¬ Isometry g := by
  obtain ⟨⟨g⟩, hg⟩ := example_13_41 (a := 0) (b := 1) (c := 0) (d := 2)
    zero_lt_one (by norm_num)
  refine ⟨⟨e.toHomeomorph, rfl⟩, g, fun hi => ?_⟩
  have := hg.mp ⟨{ toEquiv := g.toEquiv, isometry_toFun := hi }⟩
  norm_num at this

abbrev IsometryImpliesHomeomorphismButNotConversely := @exercise_13_6_48

end Bruckner.ElementaryRealAnalysis.Chapter13
