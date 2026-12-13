import Bruckner.ElementaryRealAnalysis.Chapter04.DerivedExercises
import Bruckner.ElementaryRealAnalysis.Chapter06.Borel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! §6.7.2, the construction in Theorem 6.28. Index `0` is the first index
in the book. In particular `G 0 = univ`; successive opens need not be distinct. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped Topology Classical

noncomputable section

def p405_l12 (U : ℕ → Set ℝ) (n : ℕ) : Set ℝ := ⋂ i ∈ Finset.range n, U i

abbrev PrefixOpenIntersections := p405_l12

theorem p405_l18 (U : ℕ → Set ℝ) (ho : ∀ i, IsOpen (U i)) :
    p405_l12 U 0 = univ ∧ Antitone (p405_l12 U) ∧
      (∀ n, IsOpen (p405_l12 U n)) ∧ (⋂ n, p405_l12 U n) = ⋂ i, U i := by
  refine ⟨by simp [p405_l12], ?_,
    fun n => isOpen_biInter_finset (s := Finset.range n) (f := U) fun i _ => ho i, ?_⟩
  · intro m n hmn x hx
    unfold p405_l12 at hx ⊢
    exact mem_iInter₂.mpr fun i hi =>
      mem_iInter₂.mp hx i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hmn))
  · unfold p405_l12
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun i => mem_iInter₂.mp (mem_iInter.mp hx (i + 1)) i
        (Finset.mem_range.mpr (Nat.lt_succ_self i))
    · intro hx
      exact mem_iInter.mpr fun _ => mem_iInter₂.mpr fun i _ => mem_iInter.mp hx i

abbrev NormalizeOpenIntersection := p405_l18

theorem p405_l19 {H : Set ℝ} (hH : IsGδ H) :
    ∃ G : ℕ → Set ℝ, G 0 = univ ∧ Antitone G ∧ (∀ n, IsOpen (G n)) ∧ H = ⋂ n, G n := by
  obtain ⟨U, ho, he⟩ := hH.eq_iInter_nat
  obtain ⟨h₀, ha, hu, hi⟩ := p405_l18 U ho
  exact ⟨p405_l12 U, h₀, ha, hu, he.trans hi.symm⟩

abbrev GDeltaAsDecreasingOpenIntersection := @p405_l19

structure InterlacedLevels (a b : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < b k
  gap : ∀ k, b k < a k
  step : ∀ k, a (k + 1) < b k
  limitA : Tendsto a atTop (𝓝 0)
  limitB : Tendsto b atTop (𝓝 0)

def ReciprocalLevels (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def MidpointLevels (n : ℕ) : ℝ := (ReciprocalLevels n + ReciprocalLevels (n + 1)) / 2

theorem p405_l20 : InterlacedLevels ReciprocalLevels MidpointLevels := by
  have h : ∀ n, ReciprocalLevels (n + 1) < ReciprocalLevels n := by
    intro n
    unfold ReciprocalLevels
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have ht : Tendsto ReciprocalLevels atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, ?_, ?_, ht, ?_⟩
  · intro n
    unfold MidpointLevels ReciprocalLevels
    positivity
  · intro n
    unfold MidpointLevels
    linarith only [h n]
  · intro n
    unfold MidpointLevels
    linarith only [h n]
  · change Tendsto (fun n => (ReciprocalLevels n + ReciprocalLevels (n + 1)) / 2) atTop (𝓝 0)
    simpa only [Function.comp_def, zero_add, zero_div] using
      (ht.add (ht.comp (tendsto_add_atTop_nat 1))).div_const 2

abbrev ReciprocalAndMidpointInterlacing := p405_l20

variable {a b : ℕ → ℝ} {G : ℕ → Set ℝ} {k : ℕ} {x : ℝ}

theorem InterlacedLevels.anti (h : InterlacedLevels a b) : StrictAnti a :=
  strictAnti_nat_of_succ_lt fun k => (h.step k).trans (h.gap k)

theorem InterlacedLevels.below (h : InterlacedLevels a b) {i j : ℕ} (hij : i < j) :
    a j < b i :=
  (h.anti.antitone (Nat.succ_le_of_lt hij)).trans_lt (h.step i)

def p405_l22 (G : ℕ → Set ℝ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ k, x ∈ G k \ G (k + 1) then
    if x ∈ RationalPoints then a h.choose else b h.choose
  else 0

abbrev TwoLevelLayerFunction := p405_l22

theorem p405_l27 (a b : ℕ → ℝ) (hx : x ∈ ⋂ n, G n) : p405_l22 G a b x = 0 := by
  have hn : ¬ ∃ k, x ∈ G k \ G (k + 1) := by
    rintro ⟨k, hk⟩
    exact hk.2 (mem_iInter.mp hx _)
  rw [p405_l22, dif_neg hn]

abbrev LayerFunctionZeroOnIntersection := @p405_l27

theorem p406_l09 (h₀ : G 0 = univ) (hx : x ∉ ⋂ n, G n) :
    ∃ k, x ∈ G k \ G (k + 1) := by
  by_contra hn
  apply hx
  apply mem_iInter.mpr
  intro k
  induction k with
  | zero => rw [h₀]; exact mem_univ _
  | succ k ih => exact Classical.byContradiction fun he => hn ⟨k, ih, he⟩

abbrev OutsideIntersectionLiesInLayer := @p406_l09

theorem p405_l29 (a b : ℕ → ℝ) (ha : Antitone G) (hx : x ∈ G k \ G (k + 1)) :
    p405_l22 G a b x = if x ∈ RationalPoints then a k else b k := by
  have he : ∃ i, x ∈ G i \ G (i + 1) := ⟨k, hx⟩
  have heq : he.choose = k := by
    have hi := he.choose_spec
    rcases lt_trichotomy he.choose k with h | h | h
    · exact (hi.2 (ha (Nat.succ_le_of_lt h) hx.1)).elim
    · exact h
    · exact (hx.2 (ha (Nat.succ_le_of_lt h) hi.1)).elim
  rw [p405_l22, dif_pos he, heq]

abbrev LayerFunctionValues := @p405_l29

theorem p406_l04 (h : InterlacedLevels a b) (h₀ : G 0 = univ) (ha : Antitone G)
    {n : ℕ} (hx : x ∈ G n) : 0 ≤ p405_l22 G a b x ∧ p405_l22 G a b x ≤ a n := by
  by_cases hi : x ∈ ⋂ i, G i
  · rw [p405_l27 a b hi]
    exact ⟨le_rfl, ((h.pos n).trans (h.gap n)).le⟩
  obtain ⟨i, hi⟩ := p406_l09 h₀ hi
  have hni : n ≤ i := le_of_not_gt fun hi' => hi.2 (ha (Nat.succ_le_of_lt hi') hx)
  rw [p405_l29 a b ha hi]
  split
  · exact ⟨((h.pos i).trans (h.gap i)).le, h.anti.antitone hni⟩
  · exact ⟨(h.pos i).le, (h.gap i).le.trans (h.anti.antitone hni)⟩

abbrev LayerFunctionBoundOnOpenSet := @p406_l04

theorem p405_l34 (h : InterlacedLevels a b) (h₀ : G 0 = univ) (ha : Antitone G)
    (ho : ∀ n, IsOpen (G n)) (hx : x ∈ ⋂ n, G n) : ContinuousAt (p405_l22 G a b) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (h.limitA.eventually (eventually_lt_nhds hε)).exists
  filter_upwards [(ho n).mem_nhds (mem_iInter.mp hx n)] with y hy
  obtain ⟨hp, hu⟩ := p406_l04 h h₀ ha hy
  rw [Real.dist_eq, p405_l27 a b hx, sub_zero, abs_of_nonneg hp]
  exact hu.trans_lt hn

abbrev LayerFunctionContinuousOnIntersection := @p405_l34

def p406_l18 (a b : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  {y | y = 0 ∨ ∃ i, i ≠ k ∧ (y = a i ∨ y = b i)}

abbrev OtherLayerValues := p406_l18

theorem p406_l17 (a b : ℕ → ℝ) (h₀ : G 0 = univ) (ha : Antitone G)
    (hx : x ∉ G k \ G (k + 1)) : p405_l22 G a b x ∈ p406_l18 a b k := by
  by_cases hi : x ∈ ⋂ n, G n
  · exact Or.inl (p405_l27 a b hi)
  obtain ⟨i, hi⟩ := p406_l09 h₀ hi
  refine Or.inr ⟨i, fun he => hx (he ▸ hi), ?_⟩
  rw [p405_l29 a b ha hi]
  split <;> simp

abbrev OffLayerValuesLieInOtherLevels := @p406_l17

theorem p406_l25 (h : InterlacedLevels a b) (k : ℕ) :
    derivedSet (p406_l18 a b k) = {0} ∧ IsClosed (p406_l18 a b k) := by
  have ha := exercise_4_2_19 a 0 h.limitA fun i => ((h.pos i).trans (h.gap i)).ne'
  have hb := exercise_4_2_19 b 0 h.limitB fun i => (h.pos i).ne'
  have hz : derivedSet ({0} : Set ℝ) = ∅ :=
    eq_empty_of_forall_notMem fun _ hx =>
      Set.Infinite.of_accPt (mem_derivedSet.mp hx) (finite_singleton _)
  have hu : p406_l18 a b k ⊆ {0} ∪ (range a ∪ range b) := by
    rintro y (rfl | ⟨i, _, rfl | rfl⟩)
    · exact Or.inl (mem_singleton _)
    · exact Or.inr (Or.inl (mem_range_self _))
    · exact Or.inr (Or.inr (mem_range_self _))
  have hsub := derivedSet_mono _ _ hu
  rw [derivedSet_union, derivedSet_union, ha, hb, hz, empty_union, union_self] at hsub
  have ht := exercise_4_2_19 (fun i => a (i + (k + 1))) 0
    (h.limitA.comp (tendsto_add_atTop_nat (k + 1)))
    (fun i => ((h.pos (i + (k + 1))).trans (h.gap _)).ne')
  refine ⟨Subset.antisymm hsub ?_, (isClosed_iff_derivedSet_subset _).mpr ?_⟩
  · rw [← ht]
    apply derivedSet_mono
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨i + (k + 1), by omega, Or.inl rfl⟩
  · exact fun _ hy => Or.inl (mem_singleton_iff.mp (hsub hy))

abbrev OtherLevelsClosedWithZeroAloneAccumulating := @p406_l25

theorem p406_l25_separation (h : InterlacedLevels a b) (k : ℕ) :
    a k ∉ p406_l18 a b k ∧ b k ∉ p406_l18 a b k ∧
      a k ∉ derivedSet (p406_l18 a b k) ∧ b k ∉ derivedSet (p406_l18 a b k) := by
  have he : ∀ y, b k ≤ y → y ≤ a k → y ∉ p406_l18 a b k := by
    rintro y hl hu (rfl | ⟨i, hi, hy⟩)
    · exact (h.pos k).not_ge hl
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hv := hu.trans_lt (h.below hlt)
      rcases hy with rfl | rfl
      · exact (h.gap i).not_ge hv.le
      · exact (lt_irrefl _ hv)
    · have hv := (h.below hgt).trans_le hl
      rcases hy with rfl | rfl
      · exact lt_irrefl _ hv
      · exact (h.gap i).not_ge hv.le
  have ha := he (a k) (h.gap k).le le_rfl
  have hb := he (b k) le_rfl (h.gap k).le
  have hc := (isClosed_iff_derivedSet_subset _).mp (p406_l25 h k).2
  exact ⟨ha, hb, fun hx => ha (hc hx), fun hx => hb (hc hx)⟩

abbrev OmittedLevelsSeparatedFromOtherValues := @p406_l25_separation

theorem p406_l10 (h : InterlacedLevels a b) (h₀ : G 0 = univ) (ha : Antitone G) (k : ℕ) :
    {x | p405_l22 G a b x = a k} = (G k \ G (k + 1)) ∩ RationalPoints ∧
    {x | p405_l22 G a b x = b k} = (G k \ G (k + 1)) ∩ RationalPointsᶜ := by
  obtain ⟨hna, hnb, _⟩ := p406_l25_separation h k
  constructor <;> ext y <;> simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff] <;>
    by_cases hy : y ∈ G k \ G (k + 1)
  · rw [p405_l29 a b ha hy, and_iff_right hy]
    by_cases hr : y ∈ RationalPoints <;> simp [hr, (h.gap k).ne]
  · have hn : p405_l22 G a b y ≠ a k := fun he => hna (he ▸ p406_l17 a b h₀ ha hy)
    exact ⟨fun he => (hn he).elim, fun hmem => (hy hmem.1).elim⟩
  · rw [p405_l29 a b ha hy, and_iff_right hy]
    by_cases hr : y ∈ RationalPoints <;> simp [hr, (h.gap k).ne']
  · have hn : p405_l22 G a b y ≠ b k := fun he => hnb (he ▸ p406_l17 a b h₀ ha hy)
    exact ⟨fun he => (hn he).elim, fun hmem => (hy hmem.1).elim⟩

abbrev RationalAndIrrationalLayerFibers := @p406_l10

private theorem oppositeFiber {E R : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hx : x ∈ interior E) (hd : Dense R) (hf : {y | f y = c} = E ∩ R) (hne : f x ≠ c) :
    x ∈ derivedSet {y | f y = c} ∧ ¬ ContinuousAt f x := by
  have he : ∀ᶠ y in 𝓝 x, y ∈ E := mem_interior_iff_mem_nhds.mp hx
  have hh : ∃ᶠ y in 𝓝 x, f y = c := by
    refine ((mem_closure_iff_frequently.mp (hd x)).and_eventually he).mono ?_
    intro y hy
    change y ∈ {z | f z = c}
    rw [hf]
    exact ⟨hy.2, hy.1⟩
  refine ⟨mem_derivedSet.mpr (accPt_iff_frequently.mpr ?_), ?_⟩
  · exact hh.mono fun y hy => ⟨fun hxy => hne (hxy ▸ hy), hy⟩
  · intro hc
    exact hne (tendsto_nhds_unique_of_frequently_eq hc.tendsto tendsto_const_nhds hh)

theorem p406_l11 (h : InterlacedLevels a b) (h₀ : G 0 = univ) (ha : Antitone G)
    (hx : x ∈ interior (G k \ G (k + 1))) :
    (p405_l22 G a b x = a k → x ∈ derivedSet {y | p405_l22 G a b y = b k}) ∧
    (p405_l22 G a b x = b k → x ∈ derivedSet {y | p405_l22 G a b y = a k}) ∧
    ¬ ContinuousAt (p405_l22 G a b) x := by
  obtain ⟨hA, hB⟩ := p406_l10 h h₀ ha k
  have h₁ := fun he : p405_l22 G a b x = a k =>
    oppositeFiber hx (show Dense RationalPointsᶜ from dense_irrational) hB
      (he.symm ▸ (h.gap k).ne' : p405_l22 G a b x ≠ b k)
  have h₂ := fun he : p405_l22 G a b x = b k =>
    oppositeFiber hx p396_l23.1 hA (he.symm ▸ (h.gap k).ne : p405_l22 G a b x ≠ a k)
  refine ⟨fun he => (h₁ he).1, fun he => (h₂ he).1, ?_⟩
  have hv := p405_l29 a b ha (interior_subset hx)
  split at hv
  · exact (h₁ hv).2
  · exact (h₂ hv).2

abbrev InteriorLayerPointsAccumulateOppositeValues := @p406_l11

theorem p406_l14 {E : Set ℝ} (hx : x ∈ frontier E) : ∃ᶠ y in 𝓝 x, y ∉ E := by
  rw [frontier_eq_closure_inter_closure] at hx
  exact mem_closure_iff_frequently.mp hx.2

abbrev BoundaryApproachedFromOutside := @p406_l14

theorem p406_l29 (h : InterlacedLevels a b) (h₀ : G 0 = univ) (ha : Antitone G)
    (hx : x ∈ G k \ G (k + 1)) (hf : x ∈ frontier (G k \ G (k + 1))) :
    let f := p405_l22 G a b
    let S := p406_l18 a b k
    let ε := Metric.infDist (f x) S / 2
    0 < ε ∧ (∃ᶠ y in 𝓝 x, f y ∈ S ∧ ε < |f y - f x|) ∧ ¬ ContinuousAt f x := by
  let f := p405_l22 G a b
  let S := p406_l18 a b k
  let ε := Metric.infDist (f x) S / 2
  have hn : f x ∉ S := by
    obtain ⟨hna, hnb, _⟩ := p406_l25_separation h k
    change p405_l22 G a b x ∉ S
    rw [p405_l29 a b ha hx]
    split <;> assumption
  have hd : 0 < Metric.infDist (f x) S :=
    ((p406_l25 h k).2.notMem_iff_infDist_pos ⟨0, Or.inl rfl⟩).mp hn
  have hε : 0 < ε := half_pos hd
  have he : ∃ᶠ y in 𝓝 x, f y ∈ S ∧ ε < |f y - f x| := by
    refine (p406_l14 hf).mono fun y hy => ?_
    have hs : f y ∈ S := p406_l17 a b h₀ ha hy
    refine ⟨hs, (half_lt_self hd).trans_le ?_⟩
    rw [← Real.dist_eq, dist_comm]
    exact Metric.infDist_le_dist_of_mem hs
  refine ⟨hε, he, ?_⟩
  intro hc
  obtain ⟨y, ⟨_, hy⟩, hl⟩ := (he.and_eventually (Metric.tendsto_nhds.mp hc ε hε)).exists
  rw [Real.dist_eq] at hl
  exact hy.not_ge hl.le

abbrev BoundaryLayerHalfDistanceDiscontinuity := @p406_l29

theorem p405_l33 (h : InterlacedLevels a b) (h₀ : G 0 = univ) (ha : Antitone G)
    (ho : ∀ n, IsOpen (G n)) : {x | ContinuousAt (p405_l22 G a b) x} = ⋂ n, G n := by
  ext x
  refine ⟨fun hc => ?_, p405_l34 h h₀ ha ho⟩
  by_contra hn
  obtain ⟨k, hx⟩ := p406_l09 h₀ hn
  by_cases hi : x ∈ interior (G k \ G (k + 1))
  · exact (p406_l11 h h₀ ha hi).2.2 hc
  · exact (p406_l29 h h₀ ha hx ((mem_frontier_iff_notMem_interior hx).mpr hi)).2.2 hc

abbrev LayerFunctionContinuitySet := @p405_l33

theorem theorem_6_28_converse {H : Set ℝ} (hH : IsGδ H) :
    ∃ f : ℝ → ℝ, {x | ContinuousAt f x} = H := by
  obtain ⟨G, h₀, ha, ho, he⟩ := p405_l19 hH
  exact ⟨p405_l22 G ReciprocalLevels MidpointLevels, (p405_l33 p405_l20 h₀ ha ho).trans he.symm⟩

abbrev RealizeEveryGDeltaAsContinuitySet := @theorem_6_28_converse

end

end Bruckner.ElementaryRealAnalysis.Chapter06
