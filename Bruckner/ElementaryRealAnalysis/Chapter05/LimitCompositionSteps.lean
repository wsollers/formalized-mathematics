import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter04.Cousin
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.IsLUB

/-! §5.2.6. An order-connected subset of the line is an interval, possibly
a singleton or empty. Fibers, including endpoint values, are taken in `D`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

noncomputable section

def p320_l33 (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (f '' D).Finite ∧ ∀ b ∈ f '' D, ∃ U : Set (Set ℝ), U.Finite ∧
    (∀ I ∈ U, I.OrdConnected) ∧ ⋃₀ U = {x ∈ D | f x = b}

abbrev IsRealStepOn := p320_l33

private def taggedCover (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ U : Set (Set ℝ × ℝ), U.Finite ∧
    (∀ p ∈ U, p.1.OrdConnected ∧ p.1 ⊆ D ∧ ∀ x ∈ p.1, f x = p.2) ∧
    ∀ x ∈ D, ∃ p ∈ U, x ∈ p.1

private theorem stepOfCover {D : Set ℝ} {f : ℝ → ℝ} (h : taggedCover D f) :
    IsRealStepOn D f := by
  obtain ⟨U, hu, hp, hc⟩ := h
  constructor
  · refine (hu.image Prod.snd).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, h, hx'⟩ := hc x hx
    exact ⟨p, h, ((hp p h).2.2 x hx').symm⟩
  · intro b _
    refine ⟨Prod.fst '' {p ∈ U | p.2 = b}, (hu.subset (sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨p, h, rfl⟩
      exact (hp p h.1).1
    ext x
    constructor
    · rintro ⟨_, ⟨p, ⟨h, he⟩, rfl⟩, hx⟩
      exact ⟨(hp p h).2.1 hx, ((hp p h).2.2 _ hx).trans he⟩
    · rintro ⟨hx, he⟩
      obtain ⟨p, h, hx'⟩ := hc x hx
      exact ⟨p.1, ⟨p, ⟨h, ((hp p h).2.2 x hx').symm.trans he⟩, rfl⟩, hx'⟩

private theorem coveredTerm (I : Set ℝ) (hi : I.OrdConnected) (a : ℝ) :
    taggedCover (Set.univ : Set ℝ) (fun x => a * RealCharacteristic I x) := by
  let L := {x : ℝ | ∀ y ∈ I, x < y}
  let R := {x : ℝ | ∀ y ∈ I, y < x}
  have hl : L.OrdConnected := by
    refine ordConnected_def.mpr ?_
    intro x _ y hy z hz t ht
    exact hz.2.trans_lt (hy t ht)
  have hr : R.OrdConnected := by
    refine ordConnected_def.mpr ?_
    intro x hx y _ z hz t ht
    exact (hx t ht).trans_le hz.1
  refine ⟨{(I, a), (L, 0), (R, 0)}, by simp, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hi, subset_univ _, fun x hx => by simp [RealCharacteristic, p318_l29, hx]⟩
    · refine ⟨hl, subset_univ _, fun x hx => ?_⟩
      have h : x ∉ I := fun h => lt_irrefl _ (hx x h)
      simp [RealCharacteristic, p318_l29, h]
    · refine ⟨hr, subset_univ _, fun x hx => ?_⟩
      have h : x ∉ I := fun h => lt_irrefl _ (hx x h)
      simp [RealCharacteristic, p318_l29, h]
  · intro x _
    by_cases h : x ∈ I
    · exact ⟨(I, a), by simp, h⟩
    by_cases hL : x ∈ L
    · exact ⟨(L, 0), by simp, hL⟩
    change ¬ ∀ y ∈ I, x < y at hL
    push Not at hL
    obtain ⟨y, hy, hyx⟩ := hL
    refine ⟨(R, 0), by simp, ?_⟩
    intro z hz
    exact lt_of_not_ge fun hxz => h (hi.out hy hz ⟨hyx, hxz⟩)

private theorem coveredSum {f g : ℝ → ℝ}
    (hf : taggedCover (Set.univ : Set ℝ) f) (hg : taggedCover (Set.univ : Set ℝ) g) :
    taggedCover (Set.univ : Set ℝ) (fun x => f x + g x) := by
  obtain ⟨U, hu, hp, hc⟩ := hf
  obtain ⟨V, hv, hq, hd⟩ := hg
  let meet (P Q : Set ℝ × ℝ) := (P.1 ∩ Q.1, P.2 + Q.2)
  refine ⟨image2 meet U V, Set.Finite.image2 meet hu hv, ?_, ?_⟩
  · rintro _ ⟨p, h, q, k, rfl⟩
    exact ⟨(hp p h).1.inter (hq q k).1, subset_univ _, fun x hx =>
      congrArg₂ (· + ·) ((hp p h).2.2 x hx.1) ((hq q k).2.2 x hx.2)⟩
  intro x hx
  obtain ⟨p, h, hx'⟩ := hc x hx
  obtain ⟨q, k, hx''⟩ := hd x hx
  exact ⟨meet p q, ⟨p, h, q, k, rfl⟩, hx', hx''⟩

theorem note_111 {ι : Type*} (P : Finset ι) (a : ι → ℝ) (A : ι → Set ℝ)
    (hA : ∀ i ∈ P, (A i).OrdConnected) :
    ∃ U : Set (Set ℝ × ℝ), U.Finite ∧
      (∀ p ∈ U, p.1.OrdConnected ∧ p.1 ⊆ (Set.univ : Set ℝ) ∧
        ∀ x ∈ p.1, (∑ i ∈ P, a i * RealCharacteristic (A i) x) = p.2) ∧
      ∀ x ∈ (Set.univ : Set ℝ), ∃ p ∈ U, x ∈ p.1 := by
  classical
  change taggedCover (Set.univ : Set ℝ) (fun x => ∑ i ∈ P, a i * RealCharacteristic (A i) x)
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨{((Set.univ : Set ℝ), 0)}, finite_singleton _, ?_,
      fun x h => ⟨((Set.univ : Set ℝ), 0), rfl, h⟩⟩
    intro p hp
    obtain rfl := mem_singleton_iff.mp hp
    exact ⟨ordConnected_univ, subset_rfl, by simp⟩
  | @insert i P hi ih =>
    simp only [Finset.sum_insert hi]
    exact coveredSum (coveredTerm _ (hA i (Finset.mem_insert_self i P)) (a i))
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

abbrev CommonIntervalRefinementForOverlappingIndicators := @note_111

theorem p321_l16 {ι : Type*} (P : Finset ι) (a : ι → ℝ) (A : ι → Set ℝ)
    (hA : ∀ i ∈ P, (A i).OrdConnected) :
    IsRealStepOn (Set.univ : Set ℝ) (fun x => ∑ i ∈ P, a i * RealCharacteristic (A i) x) := by
  exact stepOfCover (note_111 P a A hA)

abbrev IntervalIndicatorSumsAreStepFunctions := @p321_l16

theorem figure_5_2 (b₁ b₂ b₃ b₄ b₅ : ℝ) :
    ∃ f : ℝ → ℝ, IsRealStepOn (Icc 0 5) f ∧
      (Icc 0 5).graphOn f =
        (Ico 0 1 ∪ {3}) ×ˢ {b₁} ∪ Ioo 2 3 ×ˢ {b₂} ∪
        (insert 1 (Icc 4 5)) ×ˢ {b₃} ∪ Ioc 1 2 ×ˢ {b₄} ∪ Ioo 3 4 ×ˢ {b₅} := by
  let f (x : ℝ) := if x < 1 then b₁ else if x = 1 then b₃ else if x ≤ 2 then b₄
    else if x < 3 then b₂ else if x = 3 then b₁ else if x < 4 then b₅ else b₃
  let U : Set (Set ℝ × ℝ) := {(Ico 0 1, b₁), ({1}, b₃), (Ioc 1 2, b₄), (Ioo 2 3, b₂),
    ({3}, b₁), (Ioo 3 4, b₅), (Icc 4 5, b₃)}
  refine ⟨f, stepOfCover ⟨U, by simp [U], ?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [U, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by first | exact ordConnected_Ico | exact ordConnected_Ioc |
        exact ordConnected_Ioo | exact ordConnected_singleton | exact ordConnected_Icc, ?_, ?_⟩ <;>
      simp only [subset_def, mem_Icc, mem_Ioo, mem_Ioc, mem_Ico, mem_singleton_iff, f] <;> grind
  · intro x hx
    simp only [U, exists_mem_insert, exists_eq_left, mem_Icc, mem_Ioo, mem_Ioc,
      mem_Ico, mem_singleton_iff]
    grind [mem_Icc]
  · ext ⟨x, y⟩
    simp only [mem_graphOn, mem_prod, mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioo,
      mem_Icc, mem_Ioc, mem_Ico, f]
    grind

abbrev FiveLevelStepGraphIncludingExceptionalPoints := figure_5_2

theorem p321_l24 :
    IsRealStepOn (Set.univ : Set ℝ) RightClosedStep ∧
    range RightClosedStep = {0, 1} ∧
    RightClosedStep ⁻¹' {0} = Iio 0 ∧ RightClosedStep ⁻¹' {1} = Ici 0 := by
  have hr : range RightClosedStep = {0, 1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      unfold RightClosedStep p320_l13
      split <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨-1, by norm_num [RightClosedStep, p320_l13]⟩
      · exact ⟨0, by norm_num [RightClosedStep, p320_l13]⟩
  have h₀ : RightClosedStep ⁻¹' {0} = Iio 0 := by
    ext x; by_cases h : x < 0 <;> simp [RightClosedStep, p320_l13, h]
  have h₁ : RightClosedStep ⁻¹' {1} = Ici 0 := by
    ext x; by_cases h : x < 0 <;> simp [RightClosedStep, p320_l13, h, ← not_lt]
  refine ⟨?_, hr, h₀, h₁⟩
  unfold IsRealStepOn p320_l33
  rw [image_univ, hr]
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl
  · refine ⟨{Iio 0}, finite_singleton _, by simp [ordConnected_Iio], ?_⟩
    simpa [Set.preimage] using h₀.symm
  · refine ⟨{Ici 0}, finite_singleton _, by simp [ordConnected_Ici], ?_⟩
    simpa [Set.preimage] using h₁.symm

abbrev UnitJumpIsATwoLevelStep := p321_l24

private theorem finiteFrontierInterval (I : Set ℝ) (hi : I.OrdConnected) : (frontier I).Finite := by
  rcases I.eq_empty_or_nonempty with rfl | hn
  · simp
  refine (show ({sInf I, sSup I} : Set ℝ).Finite by simp).subset ?_
  intro x hx
  by_cases hl : ∀ y ∈ I, x ≤ y
  · exact .inl ((isGLB_of_mem_closure (fun _ hy => hl _ hy) hx.1).csInf_eq hn).symm
  by_cases hr : ∀ y ∈ I, y ≤ x
  · exact .inr ((isLUB_of_mem_closure (fun _ hy => hr _ hy) hx.1).csSup_eq hn).symm
  push Not at hl hr
  obtain ⟨a, ha, hax⟩ := hl
  obtain ⟨b, hb, hxb⟩ := hr
  exact (hx.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Icc_mem_nhds hax hxb) (hi.out ha hb)))).elim

private theorem finiteFrontierUnion (U : Set (Set ℝ)) (hu : U.Finite)
    (h : ∀ I ∈ U, I.OrdConnected) : (frontier (⋃₀ U)).Finite := by
  induction U, hu using Set.Finite.induction_on with
  | empty => simp
  | @insert I U _ _ ih =>
    rw [sUnion_insert]
    exact ((finiteFrontierInterval _ (h I (mem_insert _ _))).union
      (ih fun J hj => h J (mem_insert_of_mem _ hj))).subset ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))

theorem p321_l32 {D : Set ℝ} {f : ℝ → ℝ} (h : IsRealStepOn D f) :
    (⋃ b ∈ f '' D, frontier {x ∈ D | f x = b}).Finite ∧
    ∀ x ∈ D, ContinuousWithinAt f D x ↔ {y | f y = f x} ∈ 𝓝[D] x := by
  constructor
  · apply h.1.biUnion
    intro b hb
    obtain ⟨U, hu, hi, he⟩ := h.2 b hb
    rw [← he]
    exact finiteFrontierUnion U hu hi
  · intro x _
    constructor
    · intro hc
      have ho := (h.1.sdiff (t := {f x})).isClosed.isOpen_compl
      have hn : f x ∈ (f '' D \ {f x})ᶜ := fun he => he.2 rfl
      filter_upwards [self_mem_nhdsWithin, hc.tendsto.eventually (ho.mem_nhds hn)] with y hy hne
      by_contra hxy
      exact hne ⟨⟨y, hy, rfl⟩, hxy⟩
    · intro he
      exact tendsto_const_nhds.congr' ((show ∀ᶠ y in 𝓝[D] x, f y = f x from he).mono
        (fun _ h' => h'.symm))

abbrev FiniteFiberBoundariesAndLocalConstancy := @p321_l32

private theorem partitionAroundCuts (C : Set (Set ℝ)) (P : Set ℝ) (hp : P.Finite) :
    ∀ a b : ℝ, a < b → (∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      Disjoint (Ioo u v) P → Icc u v ∈ C) → Chapter04.ContainsIntervalPartition C a b := by
  induction P, hp using Set.Finite.induction_on with
  | empty =>
    intro a b hab h
    exact Chapter04.p269_l11 hab (h _ _ le_rfl hab le_rfl (by simp))
  | @insert c P _ _ ih =>
    intro a b hab h
    have piece (s t : ℝ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b)
        (hn : c ∉ Ioo s t) : Chapter04.ContainsIntervalPartition C s t := by
      refine ih s t hst ?_
      intro u v hu huv hv hd
      refine h u v (hs.trans hu) huv (hv.trans ht) (disjoint_left.mpr ?_)
      intro y hy hy'
      rcases mem_insert_iff.mp hy' with rfl | hy'
      · exact hn ⟨hu.trans_lt hy.1, hy.2.trans_le hv⟩
      exact disjoint_left.mp hd hy hy'
    by_cases hc : c ∈ Ioo a b
    · exact Chapter04.p269_l04 (piece a c le_rfl hc.1 hc.2.le (by simp))
        (piece c b hc.1.le hc.2 le_rfl (by simp))
    exact piece a b le_rfl hab le_rfl hc

theorem exercise_5_2_35 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (h : IsRealStepOn (Icc a b) f) :
    ∃ (n : ℕ) (x : ℕ → ℝ), Chapter04.IntervalPartition a b n x ∧
      ∀ i < n, ∃ c : ℝ, ∀ y ∈ Ioo (x i) (x (i + 1)), f y = c := by
  let C := {I : Set ℝ | ∃ c : ℝ, ∀ y ∈ interior I, f y = c}
  suffices Chapter04.ContainsIntervalPartition C a b by
    obtain ⟨n, x, hp, hc⟩ := this
    exact ⟨n, x, hp, fun i hi => by simpa only [C, mem_setOf_eq, interior_Icc] using hc i hi⟩
  apply partitionAroundCuts C _ (p321_l32 h).1 a b hab
  intro u v hu huv hv hd
  obtain ⟨t, hut, htv⟩ := exists_between huv
  have ht : t ∈ Icc a b := ⟨hu.trans hut.le, htv.le.trans hv⟩
  let F := {y ∈ Icc a b | f y = f t}
  have hsub : Ioo u v ⊆ interior F ∪ interior Fᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hy he => disjoint_left.mp hd hy (mem_iUnion₂.mpr ⟨f t, ⟨t, ht, rfl⟩, he⟩)
  have hsep : Disjoint (interior F) (interior Fᶜ) :=
    disjoint_left.mpr fun _ hy hy' => interior_subset hy' (interior_subset hy)
  have hs := isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hsep hsub
  have hh : Ioo u v ⊆ interior F := hs.resolve_right fun h' =>
    interior_subset (h' ⟨hut, htv⟩) ⟨ht, rfl⟩
  refine ⟨f t, ?_⟩
  rw [interior_Icc]
  exact fun _ hy => (show _ ∈ F from interior_subset (hh hy)).2

abbrev StepPartitionWithConstantOpenPieces := @exercise_5_2_35

theorem exercise_5_2_36 {ι : Type*} (P : Finset ι) (a : ι → ℝ) (A : ι → Set ℝ)
    (hA : ∀ i ∈ P, (A i).OrdConnected) :
    let f := fun x => ∑ i ∈ P, a i * RealCharacteristic (A i) x
    IsRealStepOn (Set.univ : Set ℝ) f ∧
    {x | ¬ ContinuousAt f x} = {x | x ∈ frontier {y | f y = f x}} ∧
    {x | ¬ ContinuousAt f x} ⊆ ⋃ i ∈ P, frontier (A i) := by
  intro f
  have h := p321_l16 P a A hA
  refine ⟨h, ?_, ?_⟩
  · ext x
    have he := (p321_l32 h).2 x (mem_univ _)
    rw [continuousWithinAt_univ, nhdsWithin_univ] at he
    have hc : x ∈ closure {y | f y = f x} := subset_closure rfl
    change ContinuousAt f x ↔ {y | f y = f x} ∈ 𝓝 x at he
    simp only [mem_setOf_eq, he, frontier, Set.mem_sdiff, hc, true_and, mem_interior_iff_mem_nhds]
  · intro x hx
    by_contra hn
    apply hx
    unfold ContinuousAt f
    apply tendsto_finsetSum
    intro i hi
    have hc : x ∈ (frontier (A i))ᶜ := fun he => hn (mem_iUnion₂.mpr ⟨i, hi, he⟩)
    rw [compl_frontier_eq_union_interior] at hc
    apply tendsto_const_nhds.congr'
    rcases hc with hi' | hi'
    · filter_upwards [mem_interior_iff_mem_nhds.mp hi'] with y hy
      simp [RealCharacteristic, p318_l29, interior_subset hi', hy]
    · filter_upwards [mem_interior_iff_mem_nhds.mp hi'] with y hy
      simp [RealCharacteristic, p318_l29, show x ∉ A i from interior_subset hi',
        show y ∉ A i from hy]

abbrev OverlappingIntervalSumsAndExactDiscontinuities := @exercise_5_2_36

end
end Bruckner.ElementaryRealAnalysis.Chapter05
