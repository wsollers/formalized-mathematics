import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Derivatives
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Metric Filter Complex
open scoped Topology
variable {n m : ℕ}

def definition_1_4_1 (U V : Set (Space n)) (F G : Space n → Space n) :=
  definition_1_3_4 U F ∧ definition_1_3_4 V G ∧ MapsTo F U V ∧ MapsTo G V U ∧
    LeftInvOn G F U ∧ LeftInvOn F G V
abbrev Biholomorphism := @definition_1_4_1

def p032_l27 (U V : Set (Space n)) :=
  Chapter00.p006_l08 U ∧ Chapter00.p006_l08 V ∧ ∃ F G, definition_1_4_1 U V F G
abbrev BiholomorphicDomains := @p032_l27

def euclid (n : ℕ) : Space n ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm

lemma norm_euclid (x : Space n) : ‖euclid n x‖ = p013_l45 x :=
  EuclideanSpace.norm_eq _

lemma mem_ball_euclid {x : Space n} :
    x ∈ UnitBall n ↔ euclid n x ∈ ball 0 1 := by
  simp [UnitBall, p014_l16, p014_l09, mem_ball, norm_euclid]

def exercise_1_4_1 (n : ℕ) : UnitBall n ≃ₜ UnitPolydisc n :=
  ((euclid n).toHomeomorph.subtype (p := fun x => x ∈ UnitBall n)
    (q := fun v => v ∈ ball 0 1) (fun _ => mem_ball_euclid)).trans
    (Homeomorph.unitBall.symm.trans ((euclid n).symm.toHomeomorph.trans Homeomorph.unitBall))
abbrev BallPolydiscHomeomorphism := exercise_1_4_1

section Topological
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

def definition_1_4_3 (f : X → Y) : Prop :=
  Continuous f ∧ ∀ ⦃K⦄, IsCompact K → IsCompact (f ⁻¹' K)
abbrev Proper := @definition_1_4_3

abbrev p033_l12 (K : Set X) := IsCompact (closure K)
abbrev RelativelyCompact := @p033_l12

theorem p033_l14 [T2Space X] [T2Space Y] (hf : Continuous f) :
    definition_1_4_3 f ↔ ∀ K : Set Y, p033_l12 K → p033_l12 (f ⁻¹' K) := by
  constructor
  · intro h K hK
    exact (h.2 hK).of_isClosed_subset isClosed_closure
      (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hf))
  · intro h
    refine ⟨hf, fun K hK => ?_⟩
    have hc := h K (by simpa [p033_l12, hK.isClosed.closure_eq])
    simpa [p033_l12, (hK.isClosed.preimage hf).closure_eq] using hc
abbrev RelativeProperCriterionHausdorff := @p033_l14

-- In the Sierpiński space {True} is compact but not closed. Its preimage
-- can be a proper nonempty open subset of a compact connected interval.
theorem p033_l14_counterexample :
    ∃ f : unitInterval → Prop, Continuous f ∧
      (∀ K : Set Prop, p033_l12 K → p033_l12 (f ⁻¹' K)) ∧ ¬ definition_1_4_3 f := by
  let V : Set unitInterval := {0}ᶜ
  have ho : IsOpen V := isClosed_singleton.isOpen_compl
  let f (x : unitInterval) := x ∈ V
  refine ⟨f,continuous_Prop.mpr ho,fun _ _ => isClosed_closure.isCompact,?_⟩
  intro h
  have eq : f ⁻¹' {True} = V := by ext; simp [f]
  have hc := h.2 (isCompact_singleton (x := True))
  rw [eq] at hc
  have hV := IsClopen.eq_univ ⟨hc.isClosed,ho⟩
    ⟨1,fun e => one_ne_zero (congrArg (fun x : unitInterval => (x : ℝ)) e)⟩
  have h0 : (0 : unitInterval) ∈ V := hV.symm ▸ mem_univ _
  exact h0 rfl
abbrev RelativeProperCounterexample := p033_l14_counterexample

theorem p033_l18 (e : X ≃ₜ Y) : definition_1_4_3 e := by
  exact ⟨e.continuous, fun _ hK => e.isCompact_preimage.mpr hK⟩
abbrev HomeomorphismsProper := @p033_l18

theorem exercise_1_4_4 [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y] :
    definition_1_4_3 f ↔ Continuous (OnePoint.map f) := by
  rw [OnePoint.continuous_map_iff, coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact,
    ← isProperMap_iff_tendsto_cocompact, isProperMap_iff_isCompact_preimage]
  rfl
abbrev ExtensionFixingInfinity := @exercise_1_4_4
end Topological

section Boundary
variable {E H : Type*} [MetricSpace E] [ProperSpace E] [MetricSpace H]
  {U : Set E} {V : Set H} {f : E → H}

def properOn (U : Set E) (V : Set H) (f : E → H) :=
  ContinuousOn f U ∧ MapsTo f U V ∧ ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)

theorem lemma_1_4_7 (hu : IsOpen U) (hv : IsOpen V) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn f U) (hf : MapsTo f U V) :
    properOn U V f ↔ ∀ (s : ℕ → E), (∀ i, s i ∈ U) → ∀ p ∈ frontier U,
      Tendsto s atTop (𝓝 p) → ∀ (φ : ℕ → ℕ), StrictMono φ →
        ∀ q, Tendsto (f ∘ s ∘ φ) atTop (𝓝 q) → q ∈ frontier V := by
  constructor
  · intro h s hs p hp ht φ hφ q hq
    rw [frontier, hv.interior_eq]
    refine ⟨isClosed_closure.mem_of_tendsto hq (Eventually.of_forall fun i =>
      subset_closure (hf (hs (φ i)))), fun hqV => ?_⟩
    let K := insert q (range (f ∘ s ∘ φ))
    have hk : K ⊆ V := insert_subset hqV (range_subset_iff.mpr fun i => hf (hs (φ i)))
    have he := (h.2.2 K hk hq.isCompact_insert_range).isClosed.mem_of_tendsto
      (ht.comp hφ.tendsto_atTop) (Eventually.of_forall fun i =>
        ⟨hs (φ i), Or.inr (mem_range_self i)⟩)
    exact hp.2 (hu.interior_eq.symm ▸ he.1)
  · intro h
    refine ⟨hc, hf, fun K hK hk => isCompact_iff_isSeqCompact.mpr ?_⟩
    intro s hs
    obtain ⟨p, hp, φ, hφ, ht⟩ := hb.isCompact_closure.tendsto_subseq
      (x := s) fun i => subset_closure (hs i).1
    by_cases hp' : p ∈ U
    · have hq := (hc.continuousAt (hu.mem_nhds hp')).tendsto.comp ht
      exact ⟨p, ⟨hp', hk.isClosed.mem_of_tendsto hq
        (Eventually.of_forall fun i => (hs (φ i)).2)⟩, φ, hφ, ht⟩
    · obtain ⟨q, hq, ψ, hψ, ht'⟩ := hk.tendsto_subseq (x := f ∘ s ∘ φ)
        fun i => (hs (φ i)).2
      have he := h (s ∘ φ) (fun i => (hs (φ i)).1) p
        ⟨hp, fun hi => hp' (interior_subset hi)⟩ ht ψ hψ q ht'
      exact (he.2 (hv.interior_eq.symm ▸ hK hq)).elim
abbrev BoundarySequenceCriterion := @lemma_1_4_7

theorem exercise_1_4_3 (hu : IsOpen U) (hv : IsOpen V) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn f (closure U)) (hf : MapsTo f U V) :
    properOn U V f ↔ MapsTo f (frontier U) (frontier V) := by
  rw [lemma_1_4_7 hu hv hb (hc.mono subset_closure) hf]
  have hlim (s : ℕ → E) (hs : ∀ i, s i ∈ U) (p) (hp : p ∈ frontier U)
      (ht : Tendsto s atTop (𝓝 p)) : Tendsto (f ∘ s) atTop (𝓝 (f p)) :=
    (hc p hp.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun i => subset_closure (hs i)⟩)
  constructor
  · intro h p hp
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hp.1
    exact h s hs p hp ht id strictMono_id _ (hlim s hs p hp ht)
  · intro h s hs p hp ht φ hφ q hq
    rw [tendsto_nhds_unique hq ((hlim s hs p hp ht).comp hφ.tendsto_atTop)]
    exact h hp
abbrev ContinuousBoundaryCriterion := @exercise_1_4_3

theorem p033_l21 : properOn Chapter00.UnitDisc Chapter00.UnitDisc (fun z => z ^ 2) ∧
    ¬ InjOn (fun z : ℂ => z ^ 2) Chapter00.UnitDisc ∧
    ¬ properOn Chapter00.UnitDisc univ (fun z => z ^ 2) := by
  have hc : Continuous (fun z : ℂ => z ^ 2) := by fun_prop
  have hm : MapsTo (fun z => z ^ 2) Chapter00.UnitDisc Chapter00.UnitDisc := by
    intro z hz
    rw [Chapter00.p009_l21.1] at hz ⊢
    change ‖z ^ 2‖ < 1
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
  refine ⟨(exercise_1_4_3 isOpen_ball isOpen_ball isBounded_ball hc.continuousOn hm).mpr ?_,
    ?_, ?_⟩
  · rw [Chapter00.p009_l21.2]
    intro z hz
    simp only [mem_setOf_eq] at *
    rw [norm_pow, hz, one_pow]
  · intro h
    have e := h (show (1 / 2 : ℂ) ∈ Chapter00.UnitDisc by
      norm_num [Chapter00.p009_l21.1]) (show -(1 / 2 : ℂ) ∈ Chapter00.UnitDisc by
      norm_num [Chapter00.p009_l21.1]) (by ring)
    norm_num at e
  · intro h
    have he := (exercise_1_4_3 isOpen_ball isOpen_univ isBounded_ball hc.continuousOn
      (mapsTo_univ _ _)).mp h (show (1 : ℂ) ∈ frontier Chapter00.UnitDisc by
        simp [Chapter00.p009_l21.2])
    simp at he
abbrev SquaringDependsOnCodomain := p033_l21
end Boundary

def definition_1_4_5 (g : ℂ → Space n) :=
  DifferentiableOn ℂ g Chapter00.UnitDisc ∧
    ∃ x ∈ Chapter00.UnitDisc, ∃ y ∈ Chapter00.UnitDisc, g x ≠ g y
abbrev AnalyticDisc := @definition_1_4_5

def p034_l04 (g : ℂ → Space n) :=
  definition_1_4_5 g ∧ ContinuousOn g (closure Chapter00.UnitDisc)
abbrev ClosedAnalyticDisc := @p034_l04

abbrev p034_l06 (g : ℂ → Space n) :=
  (g '' Chapter00.UnitDisc, g '' frontier Chapter00.UnitDisc)
abbrev DiscAndBoundaryImages := @p034_l06

theorem p034_l10 :
    ∃ f g : ℂ → Space 1, definition_1_4_5 f ∧ definition_1_4_5 g ∧
      f '' Chapter00.UnitDisc = g '' Chapter00.UnitDisc ∧ ¬ EqOn f g Chapter00.UnitDisc := by
  let f := fun z : ℂ => fun _ : Fin 1 => z
  let g := fun z : ℂ => fun _ : Fin 1 => -z
  have h₀ : (0:ℂ) ∈ Chapter00.UnitDisc := mem_ball_self one_pos
  have h₁ : (1/2:ℂ) ∈ Chapter00.UnitDisc := by norm_num [Chapter00.p009_l21.1]
  have hn {z : ℂ} (h : z ∈ Chapter00.UnitDisc) : -z ∈ Chapter00.UnitDisc := by
    simpa [Chapter00.p009_l21.1] using h
  refine ⟨f,g,⟨by unfold f; fun_prop,0,h₀,1/2,h₁,?_⟩,
    ⟨by unfold g; fun_prop,0,h₀,1/2,h₁,?_⟩,?_,?_⟩
  · intro e; have := congrFun e 0; norm_num [f] at this
  · intro e; have := congrFun e 0; norm_num [g] at this
  · ext y
    constructor <;> rintro ⟨x,hx,rfl⟩ <;> exact ⟨-x,hn hx,by simp [f,g]⟩
  · intro e; have := congrFun (e h₁) 0; norm_num [f,g] at this
abbrev DistinctDiscParametrizations := p034_l10

lemma disc_max {g : ℂ → Space n} (h : definition_1_4_5 g) {a : ℂ} (ha : a ∈ Chapter00.UnitDisc)
    (he : IsLocalMax (p013_l45 ∘ g) a) : False := by
  let G := euclid n ∘ g
  have hd : DifferentiableOn ℂ G Chapter00.UnitDisc :=
    (euclid n).differentiable.comp_differentiableOn h.1
  have hm : IsLocalMax (norm ∘ G) a := by simpa [G, comp_def, norm_euclid] using he
  have e := Complex.eventually_eq_of_isLocalMax_norm
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds ha)).mono fun _ hx =>
      hd.differentiableAt (isOpen_ball.mem_nhds hx)) hm
  have hl := (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := G a)) (convex_ball _ _).isPreconnected ha e
  obtain ⟨x, hx, y, hy, hne⟩ := h.2
  exact hne ((euclid n).injective ((hl hx).trans (hl hy).symm))

theorem exercise_1_4_2_a {g : ℂ → Space n} (h : definition_1_4_5 g)
    {a : ℂ} (ha : a ∈ Chapter00.UnitDisc) (he : p013_l45 (g a) = 1) :
    ∃ z ∈ Chapter00.UnitDisc, 1 < p013_l45 (g z) := by
  by_contra! hn
  exact disc_max h ha ((eventually_mem_set.mpr (isOpen_ball.mem_nhds ha)).mono
    fun z hz => (hn _ hz).trans_eq he.symm)
abbrev SphereContactForcesEscape := @exercise_1_4_2_a

theorem proposition_1_4_6 {g : ℂ → Space n} (h : definition_1_4_5 g) :
    ¬ ∀ z ∈ Chapter00.UnitDisc, p013_l45 (g z) = 1 := by
  intro he
  have h0 : (0 : ℂ) ∈ Chapter00.UnitDisc := mem_ball_self one_pos
  obtain ⟨z, hz, hgt⟩ := exercise_1_4_2_a h h0 (he _ h0)
  exact hgt.ne (he _ hz).symm
abbrev NoDiscInSphere := @proposition_1_4_6

theorem exercise_1_4_2_b {g : ℂ → Space n} (h : definition_1_4_5 g) :
    IsNowhereDense {z : ↥(g '' Chapter00.UnitDisc) | p013_l45 z.val = 1} := by
  have hc : Continuous (fun z : ↥(g '' Chapter00.UnitDisc) => p013_l45 z.val) := by
    simp_rw [← norm_euclid]; fun_prop
  rw [IsNowhereDense, (isClosed_eq hc continuous_const).closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨_, a, ha, rfl⟩ hz
  let L : ↥Chapter00.UnitDisc → ↥(g '' Chapter00.UnitDisc) :=
    fun x => ⟨g x, mem_image_of_mem g x.property⟩
  have hl : Continuous L := h.1.continuousOn.restrict.codRestrict
    (fun x => mem_image_of_mem g x.property)
  have ho := hl.isOpen_preimage (interior {z : ↥(g '' Chapter00.UnitDisc) | p013_l45 z.val = 1}) isOpen_interior
  obtain ⟨W, hW, hw⟩ := isOpen_induced_iff.mp ho
  have hwa : a ∈ W := by
    change (⟨a, ha⟩ : ↥Chapter00.UnitDisc) ∈ Subtype.val ⁻¹' W
    rw [hw]; exact hz
  apply disc_max h ha
  filter_upwards [isOpen_ball.mem_nhds ha, hW.mem_nhds hwa] with z hd hwz
  have he : (⟨z, hd⟩ : ↥Chapter00.UnitDisc) ∈ Subtype.val ⁻¹' W := hwz
  rw [hw] at he
  exact le_of_eq ((show p013_l45 (g z) = 1 from interior_subset (s := {z : ↥(g '' Chapter00.UnitDisc) | p013_l45 z.val = 1}) he).trans
    (show p013_l45 (g a) = 1 from interior_subset (s := {z : ↥(g '' Chapter00.UnitDisc) | p013_l45 z.val = 1}) hz).symm)
abbrev SphereNowhereDenseInImage := @exercise_1_4_2_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
