import Bartle.RealAnalysis.Chapter11.Boundary
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Finset.Option

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter04 Bornology

variable {K F : Set ℝ} {ι κ : Type} {U : ι → Set ℝ}

def definition_11_2_1 (K : Set ℝ) (U : ι → Set ℝ) :=
  (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i

def definition_11_2_1_sub (K : Set ℝ) (U : ι → Set ℝ) (V : κ → Set ℝ) :=
  range V ⊆ range U ∧ K ⊆ ⋃ i, V i

def definition_11_2_1_finite (K : Set ℝ) (U : ι → Set ℝ) (s : Finset ι) :=
  K ⊆ ⋃ i ∈ s, U i

abbrev idx (n : ℕ) : ℝ := (n:ℝ)+1
abbrev invIdx (n : ℕ) : ℝ := 1/idx n
abbrev openUp (n : ℕ) := Ioo (0:ℝ) (idx n)
abbrev around (r : ℝ) := Ioo (r-1) (r+1)
abbrev qAround (r : {q : ℚ // 0 < q}) := around (r.val:ℝ)

theorem idxPos (n : ℕ) : 0 < idx n := by unfold idx; positivity
theorem invPos (n : ℕ) : 0 < invIdx n := one_div_pos.mpr (idxPos n)
theorem invAnti : Antitone invIdx :=
  fun i j h => one_div_le_one_div_of_le (idxPos i) (by unfold idx; gcongr)

theorem invSmall {x : ℝ} (h : 0 < x) : ∃ n, invIdx n < x := by
  obtain ⟨n,hn,e⟩ := smallRecip h
  exact ⟨n,lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (show (n:ℝ) ≤ idx n by unfold idx; linarith)) e⟩

theorem p331_l57 : definition_11_2_1 (Ici 1) (fun _ : Unit => Ioi 0) :=
  ⟨fun _ => isOpen_Ioi,fun _ h => mem_iUnion.mpr ⟨(),mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp h))⟩⟩

theorem p331_l59 : definition_11_2_1 (Ici 1) (fun n => around (idx n)) := by
  refine ⟨fun _ => isOpen_Ioo,fun x h => mem_iUnion.mpr ?_⟩
  have l : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using (show 1 ≤ x from h))
  refine ⟨⌊x⌋₊-1,?_⟩
  have e : idx (⌊x⌋₊-1) = ⌊x⌋₊ := by simp [idx,Nat.cast_sub l]
  rw [e]
  exact ⟨by linarith [Nat.floor_le (zero_le_one.trans (show 1 ≤ x from h))],Nat.lt_floor_add_one x⟩

theorem p332_l03_a : definition_11_2_1_sub (Ici 1) qAround (fun n => around (idx n)) := by
  refine ⟨?_,p331_l59.2⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨(n:ℚ)+1,by positivity⟩,by simp [qAround,idx]⟩

theorem p331_l58 : definition_11_2_1 (Ici 1) qAround := by
  refine ⟨fun _ => isOpen_Ioo,fun x hx => ?_⟩
  obtain ⟨n,h⟩ := mem_iUnion.mp (p331_l59.2 hx)
  obtain ⟨r,e⟩ := p332_l03_a.1 ⟨n,rfl⟩
  exact mem_iUnion.mpr ⟨r,by rw [e]; exact h⟩

theorem p331_l61 : definition_11_2_1 (Ici 1) openUp := by
  refine ⟨fun _ => isOpen_Ioo,fun x hx => ?_⟩
  obtain ⟨n,p⟩ := exists_nat_gt x
  exact mem_iUnion.mpr ⟨n,zero_lt_one.trans_le hx,by unfold idx; linarith⟩

theorem p331_l62 : definition_11_2_1 (Ici 1) (fun n => openUp (n+22)) := by
  refine ⟨fun _ => isOpen_Ioo,fun x hx => ?_⟩
  obtain ⟨n,p⟩ := exists_nat_gt x
  exact mem_iUnion.mpr ⟨n,zero_lt_one.trans_le hx,by unfold idx; push_cast; linarith⟩

theorem p332_l03_b : definition_11_2_1_sub (Ici 1) openUp (fun n => openUp (n+22)) :=
  ⟨range_comp_subset_range (fun n => n+22) openUp,p331_l62.2⟩

theorem definition_11_2_2 : IsCompact K ↔
    ∀ {ι : Type} (U : ι → Set ℝ), definition_11_2_1 K U → ∃ s, definition_11_2_1_finite K U s :=
  ⟨fun h _ U c => h.elim_finite_subcover U c.1 c.2,fun h =>
    isCompact_of_finite_subcover fun U o s => h U ⟨o,s⟩⟩

def Misses (K : Set ℝ) (U : ι → Set ℝ) :=
  definition_11_2_1 K U ∧ ∀ s : Finset ι, ¬ definition_11_2_1_finite K U s

theorem p332_l13 : ¬ IsCompact K ↔ ∃ (ι : Type) (U : ι → Set ℝ), Misses K U := by
  constructor
  · intro h
    by_contra e
    apply h
    apply definition_11_2_2.mpr
    intro ι U c
    by_contra n
    exact e ⟨ι,U,c,fun s p => n ⟨s,p⟩⟩
  · rintro ⟨ι,U,c,n⟩ h
    obtain ⟨s,p⟩ := definition_11_2_2.mp h U c
    exact n s p

theorem example_11_2_3_a (h : K.Finite) : IsCompact K := h.isCompact

theorem p332_l32 {V : ℕ → Set ℝ} (m : Monotone V) {s : Finset ℕ} (hs : s.Nonempty) :
    (⋃ i ∈ s, V i) = V (s.max' hs) := by
  exact Subset.antisymm (iUnion₂_subset fun _ hi => m (Finset.le_max' _ _ hi))
    (fun _ hx => mem_iUnion₂.mpr ⟨_, Finset.max'_mem _ hs, hx⟩)

theorem escaping {V : ℕ → Set ℝ} (o : ∀ n, IsOpen (V n)) (m : Monotone V)
    (c : ∀ x ∈ K, ∃ n, x ∈ V n) (p : ∀ n, ∃ x ∈ K, x ∉ V n) : Misses K V := by
  refine ⟨⟨o,fun x hx => mem_iUnion.mpr (c x hx)⟩,fun s h => ?_⟩
  obtain ⟨y,hy,_⟩ := p 0
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h hy)
  obtain ⟨j,_⟩ := mem_iUnion.mp hi
  have hs : s.Nonempty := ⟨i,j⟩
  obtain ⟨x,hx,e⟩ := p (s.max' hs)
  exact e (by rw [← p332_l32 m hs]; exact h hx)

abbrev rayCover (n : ℕ) := Ioo (-1:ℝ) (idx n)
abbrev trim (n : ℕ) := Ioo (invIdx n) 1

theorem example_11_2_3_b : Misses (Ici 0) rayCover ∧ ¬ IsCompact (Ici (0:ℝ)) := by
  have H : Misses (Ici 0) rayCover := by
    apply escaping (fun _ => isOpen_Ioo) (fun i j hij =>
      Ioo_subset_Ioo le_rfl (by unfold idx; gcongr))
    · intro x hx
      obtain ⟨n,e⟩ := exists_nat_gt x
      exact ⟨n,by linarith [show 0 ≤ x from hx],by unfold idx; linarith⟩
    · exact fun n => ⟨_,(idxPos n).le,fun h => lt_irrefl _ h.2⟩
  exact ⟨H,p332_l13.mpr ⟨_,_,H⟩⟩

theorem p332_l47_counterexample : invIdx 0 = 1 ∧ invIdx 0 ∉ Ioo (0:ℝ) 1 ∧ trim 0 = ∅ := by
  norm_num [trim,invIdx,idx]

theorem p332_l47_corrected (n : ℕ) :
    invIdx n/2 ∈ Ioo (0:ℝ) 1 ∧ invIdx n/2 ∉ trim n := by
  have h := invPos n
  have u := invAnti (Nat.zero_le n)
  rw [p332_l47_counterexample.1] at u
  exact ⟨⟨by linarith,by linarith⟩,fun e => by linarith [e.1]⟩

theorem example_11_2_3_c : Misses (Ioo 0 1) trim ∧ ¬ IsCompact (Ioo (0:ℝ) 1) := by
  have H : Misses (Ioo 0 1) trim := by
    apply escaping (fun _ => isOpen_Ioo) (fun _ _ h => Ioo_subset_Ioo (invAnti h) le_rfl)
    · intro x hx
      obtain ⟨n,e⟩ := invSmall hx.1
      exact ⟨n,e,hx.2⟩
    · exact fun n => ⟨_,p332_l47_corrected n⟩
  exact ⟨H,p332_l13.mpr ⟨_,_,H⟩⟩

theorem exercise_11_2_1 : Misses (Ioc 1 2) (fun n => Ioo (1+invIdx n) 3) := by
  apply escaping (fun _ => isOpen_Ioo) (fun _ _ h =>
    Ioo_subset_Ioo (by linarith [invAnti h]) le_rfl)
  · intro x hx
    obtain ⟨n,e⟩ := invSmall (sub_pos.mpr hx.1)
    exact ⟨n,by linarith,by linarith [hx.2]⟩
  · intro n
    have h := (p332_l47_corrected n).1
    exact ⟨1+invIdx n/2,⟨by linarith [h.1],by linarith [h.2]⟩,fun p => by linarith [p.1,h.1]⟩

theorem exercise_11_2_2 : Misses naturals rayCover := by
  apply escaping (fun _ => isOpen_Ioo) (fun i j h =>
    Ioo_subset_Ioo le_rfl (by unfold idx; gcongr))
  · rintro _ ⟨n,_,rfl⟩
    exact ⟨n,by linarith [Nat.cast_nonneg (α := ℝ) n],by unfold idx; linarith⟩
  · exact fun n => ⟨idx n,⟨n+1,Nat.succ_pos _,by simp [idx]⟩,fun p => lt_irrefl _ p.2⟩

theorem exercise_11_2_3 : Misses (reciprocal '' Ici 1) (fun n => Ioo (invIdx n/2) 2) := by
  apply escaping (fun _ => isOpen_Ioo) (fun _ _ h =>
    Ioo_subset_Ioo (by linarith [invAnti h]) le_rfl)
  · rintro _ ⟨n,h,rfl⟩
    have p : 0 < reciprocal n := (reciprocalPath.2 n h).1
    obtain ⟨i,e⟩ := invSmall p
    have u : reciprocal n ≤ 1 := (one_div_le_one_div_of_le (zero_lt_one : (0:ℝ) < 1)
      (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n from h))).trans (by norm_num)
    exact ⟨i,by linarith,by linarith⟩
  · intro n
    obtain ⟨m,hm,e⟩ := smallRecip (half_pos (invPos n))
    exact ⟨_,⟨m,hm,rfl⟩,fun p => e.not_ge p.1.le⟩

theorem exercise_11_2_4 (c : IsClosed F) (k : IsCompact K) (s : F ⊆ K) : IsCompact F := by
  classical
  apply definition_11_2_2.mpr
  intro ι U h
  let V : Option ι → Set ℝ := fun i => i.elim Fᶜ U
  have cov : definition_11_2_1 K V := by
    constructor
    · rintro (_|i)
      · exact c.isOpen_compl
      · exact h.1 i
    · intro x _
      by_cases p : x ∈ F
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (h.2 p)
        exact mem_iUnion.mpr ⟨some i,hi⟩
      · exact mem_iUnion.mpr ⟨none,p⟩
  obtain ⟨t,ht⟩ := definition_11_2_2.mp k V cov
  refine ⟨t.eraseNone,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (s hx))
  obtain ⟨m,p⟩ := mem_iUnion.mp hi
  cases i with
  | none => exact (p hx).elim
  | some i => exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨by simpa using m,p⟩⟩

theorem hint_11_2_5 {κ : Type} {V : κ → Set ℝ} (a : definition_11_2_1 K U)
    (b : definition_11_2_1 F V) : definition_11_2_1 (K ∪ F) (Sum.elim U V) := by
  refine ⟨by rintro (i|i); exact a.1 i; exact b.1 i,?_⟩
  rintro x (h|h)
  · obtain ⟨i,p⟩ := mem_iUnion.mp (a.2 h)
    exact mem_iUnion.mpr ⟨.inl i,p⟩
  · obtain ⟨i,p⟩ := mem_iUnion.mp (b.2 h)
    exact mem_iUnion.mpr ⟨.inr i,p⟩

theorem exercise_11_2_5 (k : IsCompact K) (f : IsCompact F) : IsCompact (K ∪ F) := by
  classical
  apply definition_11_2_2.mpr
  intro ι U h
  obtain ⟨s,hs⟩ := definition_11_2_2.mp k U ⟨h.1,subset_union_left.trans h.2⟩
  obtain ⟨t,ht⟩ := definition_11_2_2.mp f U ⟨h.1,subset_union_right.trans h.2⟩
  refine ⟨s ∪ t,?_⟩
  rintro x (p|p)
  · obtain ⟨i,q⟩ := mem_iUnion.mp (hs p)
    obtain ⟨m,r⟩ := mem_iUnion.mp q
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_union_left _ m,r⟩⟩
  · obtain ⟨i,q⟩ := mem_iUnion.mp (ht p)
    obtain ⟨m,r⟩ := mem_iUnion.mp q
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_union_right _ m,r⟩⟩

abbrev OpenCover := @definition_11_2_1
abbrev LargestSelectedMember := @p332_l32
abbrev Subcover := @definition_11_2_1_sub
abbrev FiniteSubcover := @definition_11_2_1_finite
abbrev SingleRayCover := @p331_l57
abbrev IntegerCentersCover := @p331_l59
abbrev IntegerSubcover := @p332_l03_a
abbrev RationalCentersCover := @p331_l58
abbrev InitialIntervalsCover := @p331_l61
abbrev TruncatedInitialCover := @p331_l62
abbrev LaterIntervalsSubcover := @p332_l03_b
abbrev CompactCoverCriterion := @definition_11_2_2
abbrev NoncompactCoverCriterion := @p332_l13
abbrev FiniteCompact := @example_11_2_3_a
abbrev NoncompactClosedRay := @example_11_2_3_b
abbrev FirstCutOutside := @p332_l47_counterexample
abbrev HalfCutInside := @p332_l47_corrected
abbrev NoncompactOpenInterval := @example_11_2_3_c
abbrev MissingLeftEndpointCover := @exercise_11_2_1
abbrev EscapingNaturalCover := @exercise_11_2_2
abbrev EscapingReciprocalCover := @exercise_11_2_3
abbrev ClosedSubsetByCovers := @exercise_11_2_4
abbrev CombineOpenCovers := @hint_11_2_5
abbrev UnionByCovers := @exercise_11_2_5

end
end Bartle.RealAnalysis.Chapter11
