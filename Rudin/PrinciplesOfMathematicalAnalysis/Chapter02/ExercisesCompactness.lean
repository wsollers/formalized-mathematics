import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Exercises01
import Mathlib.Topology.Instances.RatLemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology
noncomputable section

def exercise_2_12_set : Set ℝ := insert 0 (Set.range (fun n : ℕ => 1/((n:ℝ)+1)))
abbrev PositiveIntegerReciprocalsTogetherWithZero := @exercise_2_12_set

theorem exercise_2_12 : definition_2_32 exercise_2_12_set := by
  classical
  intro I G hG
  obtain ⟨i₀,hi₀⟩ := Set.mem_iUnion.mp (hG.2 (show (0:ℝ) ∈ exercise_2_12_set from Set.mem_insert _ _))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hG.1 i₀) 0 hi₀
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (Metric.ball_mem_nhds 0 hr))
  have hc (n : ℕ) : ∃ i, 1/((n:ℝ)+1) ∈ G i := Set.mem_iUnion.mp
    (hG.2 (Set.mem_insert_of_mem 0 (Set.mem_range_self n)))
  choose j hj using hc
  refine ⟨insert i₀ ((Finset.range N).image j),?_⟩
  rintro x (hx | ⟨n,rfl⟩)
  · subst x; exact Set.mem_iUnion₂.mpr ⟨i₀,Finset.mem_insert_self _ _,hi₀⟩
  · by_cases hn : n < N
    · exact Set.mem_iUnion₂.mpr ⟨j n,Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩),hj n⟩
    · exact Set.mem_iUnion₂.mpr ⟨i₀,Finset.mem_insert_self _ _,hball (hN n (Nat.le_of_not_gt hn))⟩
abbrev ReciprocalsWithZeroAreCompactByOpenCovers := @exercise_2_12

def exercise_2_13_set : Set ℝ := Set.image2 (·+·) exercise_2_12_set exercise_2_12_set
abbrev SumOfTwoReciprocalCompactSets := @exercise_2_13_set

theorem exercise_2_13 : definition_2_32 exercise_2_13_set ∧
    definition_2_4_countable (definition_2_26_derived exercise_2_13_set) := by
  have hc := (helper_compact_iff _).mp exercise_2_12
  have hk : IsCompact exercise_2_13_set := by
    have he : exercise_2_13_set = (fun p : ℝ × ℝ => p.1+p.2) ''
        (exercise_2_12_set ×ˢ exercise_2_12_set) := by
      ext z
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩; exact ⟨x,hx,y,hy,rfl⟩
    rw [he]
    exact (hc.prod hc).image continuous_add
  have hs : exercise_2_12_set.Countable := (Set.countable_range _).insert 0
  have hcount : exercise_2_13_set.Countable := hs.image2 hs _
  have hdsub : definition_2_26_derived exercise_2_13_set ⊆ exercise_2_13_set := by
    rw [helper_derived_set_eq]
    exact (isClosed_iff_derivedSet_subset _).mp hk.isClosed
  have hrange : (Set.range (fun n : ℕ => (0:ℝ)+1/((n:ℝ)+1))).Infinite :=
    helper_convergent_range_infinite _ 0 (helper_translated_reciprocal_tendsto 0)
      (fun n => by
        have h : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        dsimp
        linarith)
  have hinf : exercise_2_12_set.Infinite := hrange.mono (by
    rintro x ⟨n,rfl⟩; exact Set.mem_insert_of_mem _ ⟨n,by simp⟩)
  have hsder : exercise_2_12_set ⊆ definition_2_26_derived exercise_2_13_set := by
    intro p hp
    have hsub : Set.range (fun n : ℕ => p+1/((n:ℝ)+1)) ⊆ exercise_2_13_set := by
      rintro x ⟨n,rfl⟩
      exact ⟨p,hp,1/((n:ℝ)+1),Set.mem_insert_of_mem _ (Set.mem_range_self n),rfl⟩
    have hpd : p ∈ definition_2_26_derived (Set.range (fun n : ℕ => p+1/((n:ℝ)+1))) := by
      rw [helper_translated_reciprocal_derived]; exact Set.mem_singleton p
    rw [helper_derived_set_eq] at hpd ⊢
    exact derivedSet_mono _ _ hsub hpd
  exact ⟨(helper_compact_iff _).mpr hk,(helper_countable_iff _).mpr
    ⟨hcount.mono hdsub,(hinf.mono hsder).to_subtype⟩⟩
abbrev CompactRealSetWithCountablyInfiniteDerivedSet := @exercise_2_13

def exercise_2_14_cover (n : ℕ) : Set ℝ := Set.Ioo (1/((n:ℝ)+2)) 1
abbrev IncreasingOpenCoverOfUnitSegment := @exercise_2_14_cover

theorem exercise_2_14 : definition_2_31 (Set.Ioo (0:ℝ) 1) exercise_2_14_cover ∧
    ¬ ∃ t : Finset ℕ, Set.Ioo (0:ℝ) 1 ⊆ ⋃ n ∈ t, exercise_2_14_cover n := by
  constructor
  · refine ⟨fun _ => isOpen_Ioo,?_⟩
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_,hx.2⟩
    have hp : (0:ℝ) < (n:ℝ)+2 := by positivity
    apply (div_lt_iff₀ hp).mpr
    have h := (div_lt_iff₀ hx.1).mp hn
    nlinarith
  · rintro ⟨t,ht⟩
    let N := t.sup id
    have hx : 1/((N:ℝ)+2) ∈ Set.Ioo (0:ℝ) 1 := by
      constructor
      · positivity
      · apply (div_lt_iff₀ (by positivity)).mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨n,hn,hmem⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hnN : n ≤ N := Finset.le_sup (f := id) hn
    have hle : 1/((N:ℝ)+2) ≤ 1/((n:ℝ)+2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 2)
    exact (not_lt_of_ge hle) hmem.1
abbrev OpenUnitSegmentHasCoverWithoutFiniteSubcover := @exercise_2_14

theorem helper_nested_finite_intersection {X : Type*} (K : ℕ → Set X)
    (hK : Antitone K) (hne : ∀ n, (K n).Nonempty) (t : Finset ℕ) :
    (⋂ n ∈ t, K n).Nonempty := by
  obtain ⟨x,hx⟩ := hne (t.sup id)
  exact ⟨x,Set.mem_iInter₂.mpr fun n hn => hK (Finset.le_sup (f := id) hn) hx⟩
abbrev NestedNonemptySequenceHasFiniteIntersectionProperty := @helper_nested_finite_intersection

theorem exercise_2_15_closed :
    (∀ n : ℕ, definition_2_18d (Set.Ici (n:ℝ))) ∧
    (∀ n : ℕ, (Set.Ici (n:ℝ)).Nonempty) ∧
    Antitone (fun n : ℕ => Set.Ici (n:ℝ)) ∧
    (∀ t : Finset ℕ, (⋂ n ∈ t, Set.Ici (n:ℝ)).Nonempty) ∧
    (⋂ n : ℕ, Set.Ici (n:ℝ)) = ∅ := by
  have hm : Antitone (fun n : ℕ => Set.Ici (n:ℝ)) :=
    fun n m h => Set.Ici_subset_Ici.mpr (by exact_mod_cast h)
  have hn (n : ℕ) : (Set.Ici (n:ℝ)).Nonempty := ⟨(n:ℝ),show (n:ℝ) ≤ n from le_rfl⟩
  refine ⟨fun _ => (helper_closed_iff _).mpr isClosed_Ici,hn,hm,
    helper_nested_finite_intersection _ hm hn,?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (not_le_of_gt hn) (Set.mem_iInter.mp hx n)
abbrev ClosedNestedRaysHaveEmptyIntersection := @exercise_2_15_closed

theorem exercise_2_15_bounded :
    (∀ n : ℕ, definition_2_18i (Set.Ioo (0:ℝ) (1/((n:ℝ)+1)))) ∧
    (∀ n : ℕ, (Set.Ioo (0:ℝ) (1/((n:ℝ)+1))).Nonempty) ∧
    Antitone (fun n : ℕ => Set.Ioo (0:ℝ) (1/((n:ℝ)+1))) ∧
    (∀ t : Finset ℕ, (⋂ n ∈ t, Set.Ioo (0:ℝ) (1/((n:ℝ)+1))).Nonempty) ∧
    (⋂ n : ℕ, Set.Ioo (0:ℝ) (1/((n:ℝ)+1))) = ∅ := by
  have hm : Antitone (fun n : ℕ => Set.Ioo (0:ℝ) (1/((n:ℝ)+1))) := by
    intro n m h x hx
    exact ⟨hx.1,hx.2.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))⟩
  have hn (n : ℕ) : (Set.Ioo (0:ℝ) (1/((n:ℝ)+1))).Nonempty :=
    Set.nonempty_Ioo.mpr (by positivity)
  refine ⟨fun _ => (helper_bounded_iff _).mpr (Metric.isBounded_Ioo _ _),hn,hm,
    helper_nested_finite_intersection _ hm hn,?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx0 : 0 < x := (Set.mem_iInter.mp hx 0).1
  obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
  have hxn := (Set.mem_iInter.mp hx n).2
  have h1 := (div_lt_iff₀ hx0).mp hn
  have h2 := (lt_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mp hxn
  nlinarith
abbrev BoundedNestedSegmentsHaveEmptyIntersection := @exercise_2_15_bounded

theorem exercise_2_15 : ∃ F G : ℕ → Set ℝ,
    (∀ n, definition_2_18d (F n) ∧ definition_2_18i (G n)) ∧
    Antitone F ∧ Antitone G ∧ (∀ n, (F n).Nonempty ∧ (G n).Nonempty) ∧
    (∀ t : Finset ℕ, (⋂ n ∈ t, F n).Nonempty ∧ (⋂ n ∈ t, G n).Nonempty) ∧
    (⋂ n, F n) = ∅ ∧ (⋂ n, G n) = ∅ := by
  obtain ⟨hc,hnc,hmc,hfc,hec⟩ := exercise_2_15_closed
  obtain ⟨hb,hnb,hmb,hfb,heb⟩ := exercise_2_15_bounded
  exact ⟨_,_,fun n => ⟨hc n,hb n⟩,hmc,hmb,fun n => ⟨hnc n,hnb n⟩,
    fun t => ⟨hfc t,hfb t⟩,hec,heb⟩
abbrev ClosedOrBoundedCannotReplaceCompactInIntersectionTheorem := @exercise_2_15

def exercise_2_16_set : Set ℚ := {q | (2:ℝ) < (q:ℝ)^2 ∧ (q:ℝ)^2 < 3}
abbrev RationalSquareBandBetweenTwoAndThree := @exercise_2_16_set

theorem helper_rational_square_not_prime (n : ℕ) (hn : n.Prime) (q : ℚ) :
    (q:ℝ)^2 ≠ n := by
  intro he
  have hs : Real.sqrt (n:ℝ) = |(q:ℝ)| := by rw [← he,Real.sqrt_sq_eq_abs]
  apply hn.irrational_sqrt
  exact ⟨|q|,by rw [Rat.cast_abs,hs]⟩
abbrev RationalSquareCannotEqualPrimeInteger := @helper_rational_square_not_prime

theorem exercise_2_16 : definition_2_18d exercise_2_16_set ∧ definition_2_18i exercise_2_16_set ∧
    ¬ definition_2_32 exercise_2_16_set ∧ definition_2_18f exercise_2_16_set := by
  have ho : IsOpen exercise_2_16_set := isOpen_Ioo.preimage (Rat.continuous_coe_real.pow 2)
  have he : exercise_2_16_set = (fun q : ℚ => (q:ℝ)^2) ⁻¹' Set.Icc (2:ℝ) 3 := by
    ext q
    change (2 < (q:ℝ)^2 ∧ (q:ℝ)^2 < 3) ↔ (2 ≤ (q:ℝ)^2 ∧ (q:ℝ)^2 ≤ 3)
    constructor
    · exact fun h => ⟨h.1.le,h.2.le⟩
    · intro h
      exact ⟨lt_of_le_of_ne h.1 (Ne.symm (helper_rational_square_not_prime 2 Nat.prime_two q)),
        lt_of_le_of_ne h.2 (helper_rational_square_not_prime 3 Nat.prime_three q)⟩
  have hc : IsClosed exercise_2_16_set := by rw [he]; exact isClosed_Icc.preimage (Rat.continuous_coe_real.pow 2)
  have hn : (3/2:ℚ) ∈ exercise_2_16_set := by norm_num [exercise_2_16_set]
  refine ⟨(helper_closed_iff _).mpr hc,?_,?_,(helper_open_iff _).mpr ho⟩
  · refine ⟨2,0,?_⟩
    intro q hq
    have hs : (q:ℝ)^2 < 3 := hq.2
    have ha : |(q:ℝ)| < 2 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
    rw [dist_zero_right,← Rat.norm_cast_real,Real.norm_eq_abs]
    exact ha
  · intro hk
    have hi := Rat.interior_compact_eq_empty ((helper_compact_iff _).mp hk)
    rw [ho.interior_eq] at hi
    exact (Set.notMem_empty (3/2:ℚ)) (hi ▸ hn)
abbrev RationalSquareBandIsClopenBoundedAndNotCompact := @exercise_2_16

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
