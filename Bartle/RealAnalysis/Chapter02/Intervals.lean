import Bartle.RealAnalysis.Chapter02.Bounds
import Mathlib.Order.Interval.Set.OrdConnected

/-! §2.5. The nine interval shapes, classified by bounds and endpoint membership. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

abbrev p056_l49 (a b : ℝ) := Ioo a b

abbrev p056_l55 (a b : ℝ) := Icc a b

abbrev p056_l59 (a b : ℝ) := Ico a b

abbrev p056_l60 (a b : ℝ) := Ioc a b

theorem p056_l53 (a b : ℝ) (h : a < b) : a ∉ Ioo a b ∧ b ∉ Ioo a b ∧
    insert a (Ioo a b) = Ico a b ∧ insert b (Ioo a b) = Ioc a b ∧
    insert a (insert b (Ioo a b)) = Icc a b := by
  refine ⟨by simp,by simp,?_,?_,?_⟩ <;> ext x <;>
    simp only [mem_insert_iff,mem_Ioo,mem_Ico,mem_Ioc,mem_Icc] <;> grind

theorem p056_l62 (a b : ℝ) (h : a < b) (I : Set ℝ)
    (hi : I = Ioo a b ∨ I = Ico a b ∨ I = Ioc a b ∨ I = Icc a b) :
    definition_2_3_1_c I ∧ sSup I-sInf I = b-a := by
  have hs : IsLUB I b ∧ IsGLB I a := by
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨isLUB_Ioo h,isGLB_Ioo h⟩
    · exact ⟨isLUB_Ico h,isGLB_Ico h⟩
    · exact ⟨isLUB_Ioc h,isGLB_Ioc h⟩
    · exact ⟨isLUB_Icc h.le,isGLB_Icc h.le⟩
  have he : I.Nonempty := by
    rcases hi with rfl|rfl|rfl|rfl <;> simp [h,h.le]
  exact ⟨⟨hs.1.bddAbove,hs.2.bddBelow⟩,by rw [hs.1.csSup_eq he,hs.2.csInf_eq he]⟩

theorem p056_l63 (a : ℝ) : Ioo a a = ∅ ∧ Icc a a = {a} := by simp

theorem p057_l07 (a b x : ℝ) : (x ∈ Ioi a ↔ a < x) ∧ (x ∈ Iio b ↔ x < b) :=
  ⟨Iff.rfl,Iff.rfl⟩

theorem p057_l09 (a b : ℝ) : insert a (Ioi a) = Ici a ∧ insert b (Iio b) = Iic b ∧
    ¬ BddAbove (Ioi a) ∧ ¬ BddBelow (Iio b) ∧ ¬ BddAbove (Ici a) ∧ ¬ BddBelow (Iic b) := by
  have ha : ¬ BddAbove (Ioi a) := not_bddAbove_iff.mpr fun x =>
    ⟨max a x+1,by rw [mem_Ioi]; linarith [le_max_left a x],by linarith [le_max_right a x]⟩
  have hb : ¬ BddBelow (Iio b) := not_bddBelow_iff.mpr fun x =>
    ⟨min b x-1,by rw [mem_Iio]; linarith [min_le_left b x],by linarith [min_le_right b x]⟩
  exact ⟨by ext; simp <;> grind,by ext; simp <;> grind,ha,hb,
    fun h => ha (h.mono Ioi_subset_Ici_self),fun h => hb (h.mono Iio_subset_Iic_self)⟩

theorem p057_l14 : ¬ BddAbove (univ : Set ℝ) ∧ ¬ BddBelow (univ : Set ℝ) :=
  ⟨not_bddAbove_univ,not_bddBelow_univ⟩

theorem p057_l25 (a b : ℝ) :
    OrdConnected (Ioo a b) ∧ OrdConnected (Ico a b) ∧ OrdConnected (Ioc a b) ∧
    OrdConnected (Icc a b) ∧ OrdConnected (Iio b) ∧ OrdConnected (Iic b) ∧
    OrdConnected (Ioi a) ∧ OrdConnected (Ici a) ∧ OrdConnected (univ : Set ℝ) :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,ordConnected_univ⟩

theorem p057_l24 (S : Set ℝ) : OrdConnected S ↔
    ∀ x ∈ S, ∀ y ∈ S, x < y → Icc x y ⊆ S := by
  rw [ordConnected_iff]
  refine ⟨fun h x hx y hy k => h x hx y hy k.le,?_⟩
  intro h x hx y hy k
  rcases k.eq_or_lt with rfl|e
  · simpa using hx
  exact h _ hx _ hy e

theorem exercise_2_5_1 (a b c d : ℝ) (h : a ≤ b) :
    Icc a b ⊆ Icc c d ↔ c ≤ a ∧ b ≤ d := Icc_subset_Icc_iff h

theorem hint_2_5_2 (S : Set ℝ) (a b : ℝ) :
    a ∈ lowerBounds S ∧ b ∈ upperBounds S ↔ S ⊆ Icc a b :=
  ⟨fun h _ hx => ⟨h.1 hx,h.2 hx⟩,fun h => ⟨fun _ hx => (h hx).1,fun _ hx => (h hx).2⟩⟩

theorem exercise_2_5_2 (S : Set ℝ) (h : S.Nonempty) :
    definition_2_3_1_c S ↔ ∃ a b, a ≤ b ∧ S ⊆ Icc a b := by
  constructor
  · rintro ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    obtain ⟨x,hx⟩ := h
    exact ⟨a,b,(ha hx).trans (hb hx),(hint_2_5_2 _ _ _).mp ⟨ha,hb⟩⟩
  · rintro ⟨a,b,_,k⟩
    obtain ⟨l,u⟩ := (hint_2_5_2 _ _ _).mpr k
    exact ⟨⟨b,u⟩,⟨a,l⟩⟩

theorem exercise_2_5_3 (S : Set ℝ) (h : S.Nonempty) (b : definition_2_3_1_c S) :
    S ⊆ Icc (sInf S) (sSup S) ∧
    ∀ a c, S ⊆ Icc a c → Icc (sInf S) (sSup S) ⊆ Icc a c :=
  ⟨fun _ hx => ⟨csInf_le b.2 hx,le_csSup b.1 hx⟩,fun _ _ k =>
    Icc_subset_Icc (le_csInf h fun _ hx => (k hx).1) (csSup_le h fun _ hx => (k hx).2)⟩

theorem p057_l40 (S : Set ℝ) (h : S.Nonempty) (b : definition_2_3_1_c S) (hc : OrdConnected S) :
    let a := sInf S
    let u := sSup S
    Ioo a u ⊆ S ∧ S ⊆ Icc a u ∧ (S = Ioo a u ∨ S = Ico a u ∨ S = Ioc a u ∨ S = Icc a u) := by
  intro a u
  have h1 : Ioo a u ⊆ S := by
    rintro z ⟨l,r⟩
    obtain ⟨x,hx,k⟩ := (isGLB_lt_iff (isGLB_csInf h b.2)).mp l
    obtain ⟨y,hy,t⟩ := (lt_isLUB_iff (isLUB_csSup h b.1)).mp r
    exact hc.out hx hy ⟨k.le,t.le⟩
  have h2 : S ⊆ Icc a u := (exercise_2_5_3 S h b).1
  refine ⟨h1,h2,?_⟩
  have inner (x : ℝ) (l : a < x) (k : x < u) : x ∈ S := h1 ⟨l,k⟩
  have outer (x : ℝ) (hx : x ∈ S) : a ≤ x ∧ x ≤ u := h2 hx
  by_cases ha : a ∈ S <;> by_cases hu : u ∈ S
  · right; right; right; ext x; rw [mem_Icc]; grind
  · right; left; ext x; rw [mem_Ico]; grind
  · right; right; left; ext x; rw [mem_Ioc]; grind
  · left; ext x; rw [mem_Ioo]; grind

theorem exercise_2_5_4 (S : Set ℝ) (h : S.Nonempty) (b : BddAbove S) (l : ¬ BddBelow S)
    (z : ℝ) (hz : z < sSup S) : (∃ x ∈ S, x < z) ∧ ∃ y ∈ S, z < y :=
  ⟨not_bddBelow_iff.mp l z,(lt_isLUB_iff (isLUB_csSup h b)).mp hz⟩

theorem p057_l51 (S : Set ℝ) (h : S.Nonempty) (b : BddAbove S) (l : ¬ BddBelow S)
    (hc : OrdConnected S) : S = Iio (sSup S) ∨ S = Iic (sSup S) := by
  have inside (z : ℝ) (hz : z < sSup S) : z ∈ S := by
    obtain ⟨⟨_,hx,k⟩,_,hy,t⟩ := exercise_2_5_4 S h b l z hz
    exact hc.out hx hy ⟨k.le,t.le⟩
  have outside (z : ℝ) (hz : z ∈ S) : z ≤ sSup S := le_csSup b hz
  by_cases k : sSup S ∈ S
  · right; ext; rw [mem_Iic]; grind
  · left; ext; rw [mem_Iio]; grind

theorem p057_l55 (S : Set ℝ) (h : S.Nonempty) (b : BddBelow S) (u : ¬ BddAbove S)
    (hc : OrdConnected S) : S = Ioi (sInf S) ∨ S = Ici (sInf S) := by
  have inside (z : ℝ) (hz : sInf S < z) : z ∈ S := by
    obtain ⟨_,hx,k⟩ := (isGLB_lt_iff (isGLB_csInf h b)).mp hz
    obtain ⟨_,hy,t⟩ := not_bddAbove_iff.mp u z
    exact hc.out hx hy ⟨k.le,t.le⟩
  have outside (z : ℝ) (hz : z ∈ S) : sInf S ≤ z := csInf_le b hz
  by_cases k : sInf S ∈ S
  · right; ext; rw [mem_Ici]; grind
  · left; ext; rw [mem_Ioi]; grind

theorem exercise_2_5_5 (S : Set ℝ) (l : ¬ BddBelow S) (u : ¬ BddAbove S)
    (hc : OrdConnected S) : S = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨_,hx,k⟩ := not_bddBelow_iff.mp l z
  obtain ⟨_,hy,t⟩ := not_bddAbove_iff.mp u z
  exact hc.out hx hy ⟨k.le,t.le⟩

theorem theorem_2_5_1 (S : Set ℝ) (h : S.Nontrivial)
    (k : ∀ x ∈ S, ∀ y ∈ S, x < y → Icc x y ⊆ S) :
    (∃ a b, a < b ∧ (S = Ioo a b ∨ S = Ico a b ∨ S = Ioc a b ∨ S = Icc a b)) ∨
    (∃ b, S = Iio b ∨ S = Iic b) ∨ (∃ a, S = Ioi a ∨ S = Ici a) ∨ S = univ := by
  have hc := (p057_l24 S).mpr k
  have he := h.nonempty
  by_cases u : BddAbove S <;> by_cases l : BddBelow S
  · obtain ⟨x,hx,y,hy,hne⟩ := h
    exact .inl ⟨_,_,isGLB_lt_isLUB_of_ne (isGLB_csInf he l) (isLUB_csSup he u) hx hy hne,
      (p057_l40 S he ⟨u,l⟩ hc).2.2⟩
  · exact .inr (.inl ⟨_,p057_l51 S he u l hc⟩)
  · exact .inr (.inr (.inl ⟨_,p057_l55 S he l u hc⟩))
  · exact .inr (.inr (.inr (exercise_2_5_5 S l u hc)))

abbrev OpenInterval := @p056_l49
abbrev ClosedInterval := @p056_l55
abbrev LeftClosed := @p056_l59
abbrev RightClosed := @p056_l60
abbrev FiniteEndpoints := @p056_l53
abbrev IntervalLengths := @p056_l62
abbrev CoincidentEndpoints := @p056_l63
abbrev OpenRays := @p057_l07
abbrev ClosedRays := @p057_l09
abbrev EndpointFreeLine := @p057_l14
abbrev NineConnectedForms := @p057_l25
abbrev IntervalTest := @p057_l24
abbrev ClosedContainment := @exercise_2_5_1
abbrev BoundPair := @hint_2_5_2
abbrev BoundedByInterval := @exercise_2_5_2
abbrev IntervalHull := @exercise_2_5_3
abbrev BoundedClassification := @p057_l40
abbrev BracketLeftRay := @exercise_2_5_4
abbrev LeftRayClassification := @p057_l51
abbrev RightRayClassification := @p057_l55
abbrev UnboundedClassification := @exercise_2_5_5
abbrev IntervalCharacterization := @theorem_2_5_1

end

end Bartle.RealAnalysis.Chapter02
