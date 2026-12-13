import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! §13.6.2. Homeomorphisms, invariants, intervals and continuous graphs.
All intervals and graphs carry the subspace topology. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set
open scoped Topology Real

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

abbrev p856_l16 (X Y : Type*) [MetricSpace X] [MetricSpace Y] := X ≃ₜ Y

abbrev MetricHomeomorphism := p856_l16

abbrev p858_l05 (X : Type*) [MetricSpace X] : Set (Set X) := {G | IsOpen G}

abbrev FamilyOfOpenSets := p858_l05

theorem p858_l08 (e : X ≃ Y) :
    IsHomeomorph e ↔ ∀ G : Set X, IsOpen G ↔ IsOpen (e '' G) := by
  constructor
  · intro h G
    exact (h.homeomorph e).isOpen_image.symm
  · intro h
    refine ⟨continuous_def.mpr fun G hG => (h _).mpr ?_, fun G hG => (h G).mp hG, e.bijective⟩
    rwa [image_preimage_eq _ e.surjective]

abbrev BijectionCorrespondsExactlyOnOpenSets := @p858_l08

theorem p858_l09 (h : X → Y) (hh : Function.Bijective h) :
    h '' univ = univ ∧ ∀ y, ∃! x, h x = y := by
  refine ⟨by rw [image_univ, hh.2.range_eq], fun y => ?_⟩
  obtain ⟨x, hx⟩ := hh.2 y
  exact ⟨x, hx, fun z hz => hh.1 (hz.trans hx.symm)⟩

abbrev BijectionCoversTargetWithUniqueRepresentatives := @p858_l09

abbrev definition_13_34 (h : X → Y) := IsHomeomorph h

abbrev IsMetricHomeomorphism := @definition_13_34

theorem definition_13_34_iff (h : X → Y) :
    IsMetricHomeomorphism h ↔ Function.Injective h ∧ Function.Surjective h ∧
      Continuous h ∧ ∃ g : Y → X, Function.LeftInverse g h ∧
        Function.RightInverse g h ∧ Continuous g := by
  constructor
  · intro hh
    let e := hh.homeomorph h
    exact ⟨hh.injective, hh.surjective, hh.continuous, e.symm, e.symm_apply_apply,
      e.apply_symm_apply, e.continuous_symm⟩
  · rintro ⟨_, _, hc, g, hl, hr, hg⟩
    exact (show X ≃ₜ Y from ⟨⟨h, g, hl, hr⟩, hc, hg⟩).isHomeomorph

abbrev FourHomeomorphismConditions := @definition_13_34_iff

theorem p858_l21 (e : X ≃ Y) : Continuous e.symm ↔ IsOpenMap e :=
  e.continuous_symm_iff

abbrev ContinuousInverseIffOpenBijection := @p858_l21

abbrev p858_l22 (X Y : Type*) [MetricSpace X] [MetricSpace Y] := Nonempty (X ≃ₜ Y)

abbrev TopologicallyEquivalent := p858_l22

universe u

def p858_l23 (P : (T : Type u) → [MetricSpace T] → Prop) : Prop :=
  ∀ (S T : Type u) [MetricSpace S] [MetricSpace T], (S ≃ₜ T) → (P S ↔ P T)

abbrev TopologicalProperty := p858_l23

theorem p859_l19 (h : X ≃ₜ Y) (A : Set X) : IsOpen A ↔ IsOpen (h '' A) :=
  h.isOpen_image.symm

abbrev OpenSetsCorrespondUnderHomeomorphisms := @p859_l19

theorem p859_l22 {S T : Type u} [MetricSpace S] [MetricSpace T]
    {P : (W : Type u) → [MetricSpace W] → Prop} (hP : TopologicalProperty P)
    (hs : P S) (ht : ¬ P T) : ¬ TopologicallyEquivalent S T := by
  rintro ⟨e⟩
  exact ht ((hP S T e).mp hs)

abbrev DifferentTopologicalPropertiesPreventEquivalence := @p859_l22

theorem exercise_13_6_20_a (X : Type*) [MetricSpace X] : TopologicallyEquivalent X X :=
  ⟨Homeomorph.refl X⟩

abbrev TopologicalEquivalenceReflexive := exercise_13_6_20_a

theorem exercise_13_6_20_b (h : TopologicallyEquivalent X Y) : TopologicallyEquivalent Y X :=
  h.map Homeomorph.symm

abbrev TopologicalEquivalenceSymmetric := @exercise_13_6_20_b

theorem exercise_13_6_20_c (h : TopologicallyEquivalent X Y) (k : TopologicallyEquivalent Y Z) :
    TopologicallyEquivalent X Z := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  exact ⟨e.trans f⟩

abbrev TopologicalEquivalenceTransitive := @exercise_13_6_20_c

theorem exercise_13_6_21_a (h : X ≃ₜ Y) {A : Set X} (hA : IsOpen A) : IsOpen (h '' A) :=
  h.isOpenMap A hA

abbrev HomeomorphismsPreserveOpenSets := @exercise_13_6_21_a

theorem exercise_13_6_21_b (h : X ≃ₜ Y) {A : Set X} (hA : IsClosed A) : IsClosed (h '' A) :=
  h.isClosedMap A hA

abbrev HomeomorphismsPreserveClosedSets := @exercise_13_6_21_b

theorem exercise_13_6_21_c (h : X ≃ₜ Y) {A : Set X} (hA : Dense A) : Dense (h '' A) := by
  rw [dense_iff_closure_eq, ← h.image_closure, hA.closure_eq, image_univ, h.range_coe]

abbrev HomeomorphismsPreserveDenseSets := @exercise_13_6_21_c

theorem exercise_13_6_21_d (h : X ≃ₜ Y) {A : Set X} (hA : IsNowhereDense A) :
    IsNowhereDense (h '' A) :=
  h.isInducing.isNowhereDense_image hA

abbrev HomeomorphismsPreserveNowhereDenseSets := @exercise_13_6_21_d

theorem exercise_13_6_21_e (h : X ≃ₜ Y) {A : Set X} (hA : A.Countable) :
    (h '' A).Countable :=
  hA.image h

abbrev HomeomorphismsPreserveCountableSets := @exercise_13_6_21_e

theorem exercise_13_6_25 (h : X ≃ₜ Y) (u : ℕ → X) :
    (∀ x, Tendsto u atTop (𝓝 x) ↔ Tendsto (h ∘ u) atTop (𝓝 (h x))) ∧
    ((∃ x, Tendsto u atTop (𝓝 x)) ↔ ∃ y, Tendsto (h ∘ u) atTop (𝓝 y)) := by
  have ht (x : X) : Tendsto u atTop (𝓝 x) ↔ Tendsto (h ∘ u) atTop (𝓝 (h x)) :=
    h.isInducing.tendsto_nhds_iff
  refine ⟨ht, fun ⟨x, hx⟩ => ⟨h x, (ht x).mp hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := h.surjective y
  exact ⟨x, (ht x).mpr hy⟩

abbrev HomeomorphismsPreserveAndReflectSequenceLimits := @exercise_13_6_25

private def openIntervalAffine (a b c d k t : ℝ) (hk : 0 < k)
    (hl : k * a + t = c) (hr : k * b + t = d) : Ioo a b ≃ₜ Ioo c d :=
  ((affineHomeomorph k t hk.ne').image (Ioo a b)).trans
    (Homeomorph.setCongr (by rw [affineHomeomorph_image_Ioo k t a b hk, hl, hr]))

def example_13_35 : Ioo (-1 : ℝ) 1 ≃ₜ ℝ :=
  (openIntervalAffine (-1) 1 (-(π / 2)) (π / 2) (π / 2) 0 Real.pi_div_two_pos
    (by ring) (by ring)).trans Real.tanOrderIso.toHomeomorph

abbrev TangentHomeomorphism := example_13_35

theorem example_13_35_formula (x : Ioo (-1 : ℝ) 1) :
    TangentHomeomorphism x = Real.tan (π * x.val / 2) := by
  change Real.tan (π / 2 * x.val + 0) = _
  congr 1
  ring

abbrev TangentHomeomorphismFormula := example_13_35_formula

theorem exercise_13_6_23 :
    TangentHomeomorphism.symm '' univ = (Set.univ : Set (Ioo (-1 : ℝ) 1)) ∧
    IsClosed (TangentHomeomorphism.symm '' univ) ∧
    IsOpen (Ioo (-1 : ℝ) 1) ∧ ¬ IsClosed (Ioo (-1 : ℝ) 1) := by
  refine ⟨by rw [image_univ, Homeomorph.range_coe],
    TangentHomeomorphism.symm.isClosedMap _ isClosed_univ, isOpen_Ioo, ?_⟩
  rw [isClosed_Ioo_iff]
  norm_num

abbrev OpenIntervalIsClosedRelativeToItself := exercise_13_6_23

theorem example_13_38 {a b : ℝ} (hab : a < b) (c d : ℝ) :
    IsSeqCompact (Icc c d) ∧ ¬ IsSeqCompact (Ioo a b) ∧
      ¬ TopologicallyEquivalent (Ioo a b) (Icc c d) := by
  have hn : ¬ IsCompact (Ioo a b) := fun h => hab.not_ge (isCompact_Ioo_iff.mp h)
  refine ⟨isCompact_Icc.isSeqCompact, fun h => hn h.isCompact, ?_⟩
  rintro ⟨e⟩
  exact hn (isCompact_iff_compactSpace.mpr e.symm.compactSpace)

abbrev OpenAndClosedIntervalsDifferBySequentialCompactness := @example_13_38

theorem example_13_39 :
    ¬ TopologicallyEquivalent ℚ ↥((range ((↑) : ℚ → ℝ))ᶜ) := by
  rintro ⟨e⟩
  have hc : ((range ((↑) : ℚ → ℝ))ᶜ).Countable := by
    have he := (countable_range (fun q : ℚ => (e q).val))
    refine he.mono fun x hx => ?_
    obtain ⟨q, hq⟩ := e.surjective ⟨x, hx⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  apply Set.not_countable_univ (α := ℝ)
  simpa only [union_compl_self] using (countable_range ((↑) : ℚ → ℝ)).union hc

abbrev RationalsAndIrrationalsAreNotHomeomorphic := example_13_39

/-- Note 319's tangent reference is to Example 13.35, not 13.36. -/
theorem note_319 :
    TopologicallyEquivalent ℝ (Ioo (-1 : ℝ) 1) ∧ IsSeqCompact (Icc (0 : ℝ) 1) :=
  ⟨⟨TangentHomeomorphism.symm⟩, isCompact_Icc.isSeqCompact⟩

abbrev TangentAndBolzanoWeierstrassHint := note_319

def realToUnitInterval : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  TangentHomeomorphism.symm.trans
    (openIntervalAffine (-1) 1 0 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))

theorem exercise_13_6_26 :
    TopologicallyEquivalent ℝ (Ioo (0 : ℝ) 1) ∧ ¬ TopologicallyEquivalent ℝ (Icc (0 : ℝ) 1) := by
  refine ⟨⟨realToUnitInterval⟩, ?_⟩
  rintro ⟨h⟩
  letI : CompactSpace ℝ := h.symm.compactSpace
  exact NormedSpace.unbounded_univ ℝ ℝ isCompact_univ.isBounded

abbrev RealLineVersusOpenAndClosedUnitIntervals := exercise_13_6_26

theorem note_320 (h : Ici (0 : ℝ) ≃ₜ ℝ) : StrictMono h ∨ StrictAnti h := by
  letI : Inhabited (Ici (0 : ℝ)) := ⟨⟨0, mem_Ici.mpr le_rfl⟩⟩
  exact h.continuous.strictMono_of_inj h.injective

abbrev ClosedRayHomeomorphismWouldBeStrictlyMonotone := note_320

theorem exercise_13_6_27 :
    TopologicallyEquivalent ℝ (Ioi (0 : ℝ)) ∧ ¬ TopologicallyEquivalent ℝ (Ici (0 : ℝ)) := by
  refine ⟨⟨Real.expOrderIso.toHomeomorph⟩, ?_⟩
  rintro ⟨e⟩
  let h := e.symm
  let z : Ici (0 : ℝ) := ⟨0, mem_Ici.mpr le_rfl⟩
  have hz (x : Ici (0 : ℝ)) : z ≤ x := x.property
  rcases note_320 h with hm | hm
  · obtain ⟨x, hx⟩ := h.surjective (h z - 1)
    linarith [hm.monotone (hz x)]
  · obtain ⟨x, hx⟩ := h.surjective (h z + 1)
    linarith [hm.antitone (hz x)]

abbrev RealLineVersusOpenAndClosedRays := exercise_13_6_27

def planeGraph {S : Set ℝ} (f : C(S, ℝ)) : Set (Rn 2) :=
  {z | ∃ hx : z 0 ∈ S, z 1 = f ⟨z 0, hx⟩}

def planeGraphHomeomorph {S : Set ℝ} (f : C(S, ℝ)) : S ≃ₜ planeGraph f where
  toFun x := ⟨!₂[x.val, f x], x.property, rfl⟩
  invFun z := ⟨z.val 0, z.property.choose⟩
  left_inv x := Subtype.ext rfl
  right_inv z := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · exact z.property.choose_spec.symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun x : S => (![x.val, f x] : Fin 2 → ℝ)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_subtype_val
      · exact f.continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc
  continuous_invFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).subtype_mk _

theorem exercise_13_6_33 (a b : ℝ) (f : C(Icc a b, ℝ)) :
    TopologicallyEquivalent (Icc a b) {z : Rn 2 | ∃ hx : z 0 ∈ Icc a b, z 1 = f ⟨z 0, hx⟩} :=
  ⟨planeGraphHomeomorph f⟩

abbrev ClosedIntervalIsHomeomorphicToContinuousGraph := exercise_13_6_33

private def reciprocalBranch : C(Ioi (0 : ℝ), ℝ) :=
  ⟨fun x => 1 / x.val, continuous_const.div continuous_subtype_val fun x => x.property.ne'⟩

theorem example_13_36 :
    ∃ h : ↥{z : Rn 2 | z 1 = 1 / z 0 ∧ 0 < z 0} ≃ₜ Ioi (0 : ℝ),
      ∀ z, (h z).val = z.val 0 := by
  have he : {z : Rn 2 | z 1 = 1 / z 0 ∧ 0 < z 0} = planeGraph reciprocalBranch := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1⟩, fun ⟨hp, he⟩ => ⟨he, hp⟩⟩
  exact ⟨(Homeomorph.setCongr he).trans (planeGraphHomeomorph reciprocalBranch).symm,
    fun _ => rfl⟩

abbrev HyperbolaProjectionHomeomorphism := example_13_36

theorem exercise_13_6_35 :
    TopologicallyEquivalent (Ioo (0 : ℝ) 1) {z : Rn 2 | z 1 = Real.sin (1 / z 0) ∧ 0 < z 0} := by
  let f : C(Ioi (0 : ℝ), ℝ) :=
    ⟨fun x => Real.sin (reciprocalBranch x), Real.continuous_sin.comp reciprocalBranch.continuous⟩
  have he : planeGraph f = {z : Rn 2 | z 1 = Real.sin (1 / z 0) ∧ 0 < z 0} := by
    ext z
    exact ⟨fun ⟨hp, he⟩ => ⟨he, hp⟩, fun h => ⟨h.2, h.1⟩⟩
  exact ⟨((realToUnitInterval.symm.trans Real.expOrderIso.toHomeomorph).trans
    (planeGraphHomeomorph f)).trans (Homeomorph.setCongr he)⟩

abbrev OpenUnitIntervalIsHomeomorphicToPositiveSineCurve := exercise_13_6_35

end Bruckner.ElementaryRealAnalysis.Chapter13
