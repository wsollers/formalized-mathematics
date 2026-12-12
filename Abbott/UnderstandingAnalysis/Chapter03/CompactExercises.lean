import Abbott.UnderstandingAnalysis.Chapter03.MixedSets
import Mathlib.Topology.Algebra.Group.Pointwise

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

open scoped Pointwise

theorem HalfIntervalNotClosed : ¬ IsClosed (Ioc (0:ℝ) 1) := by
  intro h
  have he := h.closure_eq
  rw [closure_Ioc zero_ne_one] at he
  exact (show (0:ℝ) ∉ Ioc 0 1 by simp) (he ▸ (show (0:ℝ) ∈ Icc 0 1 by norm_num))

theorem exercise_3_3_4_b (K F : Set ℝ) (hk : IsCompact K) : IsClosed (closure (Fᶜ ∪ Kᶜ)) ∧
    ¬ IsCompact (closure (Fᶜ ∪ Kᶜ)) := by
  refine ⟨isClosed_closure,fun h => ?_⟩
  have hs : PositiveIntegers ⊆ K ∪ closure (Fᶜ ∪ Kᶜ) := by
    intro x _
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · exact Or.inr (subset_closure (Or.inr hx))
  exact exercise_3_3_2_a ((hk.union h).of_isClosed_subset exercise_3_2_3_b.1 hs)
abbrev ClosureComplementUnion := @exercise_3_3_4_b

theorem exercise_3_3_4_c : ∃ K F : Set ℝ, IsCompact K ∧ IsClosed F ∧ ¬ IsClosed (K \ F) ∧ ¬ IsCompact (K \ F) := by
  refine ⟨Icc 0 1,Iic 0,isCompact_Icc,isClosed_Iic,?_⟩
  have he : Icc (0:ℝ) 1 \ Iic 0 = Ioc 0 1 := by ext x; simp; grind
  rw [he]
  exact ⟨HalfIntervalNotClosed,fun h => HalfIntervalNotClosed h.isClosed⟩
abbrev DifferenceMayFailClosed := @exercise_3_3_4_c

theorem exercise_3_3_5_b : ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧ ¬ IsCompact (⋃ n, K n) := by
  refine ⟨fun n => {(n:ℝ)+1},fun _ => isCompact_singleton,?_⟩
  rw [show (⋃ n : ℕ, {(n:ℝ)+1}) = PositiveIntegers by ext; simp [PositiveIntegers]]
  exact exercise_3_3_2_a
abbrev UnionMayFailCompact := @exercise_3_3_5_b

theorem exercise_3_3_5_c : ∃ A K : Set ℝ, IsCompact K ∧ ¬ IsCompact (A ∩ K) := by
  obtain ⟨K,F,hk,_,_,h⟩ := exercise_3_3_4_c
  exact ⟨Fᶜ,K,hk,by rw [inter_comm]; exact h⟩
abbrev ArbitraryIntersectionCounterexample := @exercise_3_3_5_c

theorem exercise_3_3_5_d : ∃ F : ℕ → Set ℝ, Antitone F ∧ (∀ n, IsClosed (F n) ∧ (F n).Nonempty) ∧
    (⋂ n, F n) = ∅ := exercise_3_2_6_b
abbrev ClosedNestedCounterexample := @exercise_3_3_5_d

theorem exercise_3_3_6_a : (∀ A : Set ℝ, A.Nonempty → A.Finite → ∃ x, IsGreatest A x) ∧
    (∀ A : Set ℝ, A.Nonempty → IsCompact A → ∃ x, IsGreatest A x) ∧
    (∃ A : Set ℝ, A.Nonempty ∧ IsClosed A ∧ ¬ ∃ x, IsGreatest A x) := by
  refine ⟨fun A hn hf => ⟨_,(exercise_3_3_1 A hf.isCompact hn).1⟩,
    fun A hn hc => ⟨_,(exercise_3_3_1 A hc hn).1⟩,univ,univ_nonempty,isClosed_univ,?_⟩
  rintro ⟨x,hx⟩
  exact (lt_add_one x).not_ge (hx.2 (mem_univ _))
abbrev MaximumClassification := @exercise_3_3_6_a

def FiniteIntersectionProperty (A : ℕ → Set ℝ) :=
  ∀ t : Finset ℕ, (⋂ i ∈ t, A i).Nonempty

theorem CompactFamilyIntersection (A : ℕ → Set ℝ) (h : ∀ i, IsCompact (A i))
    (hf : FiniteIntersectionProperty A) : (⋂ i, A i).Nonempty := by
  refine ((h 0).inter_iInter_nonempty A (fun i => (h i).isClosed) ?_).mono inter_subset_right
  intro t
  obtain ⟨x,hx⟩ := hf (insert 0 t)
  rw [mem_iInter₂] at hx
  exact ⟨x,hx 0 (by simp),mem_iInter₂.mpr fun i hi => hx i (by simp [hi])⟩

theorem exercise_3_3_6_c : (∀ A : ℕ → Set ℝ, (∀ n, (A n).Finite) → FiniteIntersectionProperty A →
      (⋂ n, A n).Nonempty) ∧
    (∀ A : ℕ → Set ℝ, (∀ n, IsCompact (A n)) → FiniteIntersectionProperty A →
      (⋂ n, A n).Nonempty) ∧
    ∃ A : ℕ → Set ℝ, (∀ n, IsClosed (A n)) ∧ FiniteIntersectionProperty A ∧ (⋂ n, A n) = ∅ := by
  obtain ⟨A,hm,h,he⟩ := exercise_3_2_6_b
  refine ⟨fun B hf => CompactFamilyIntersection B (fun i => (hf i).isCompact),
    CompactFamilyIntersection,A,fun n => (h n).1,?_,he⟩
  intro t
  obtain ⟨x,hx⟩ := (h (t.sup id)).2
  exact ⟨x,mem_iInter₂.mpr fun i hi => hm (Finset.le_sup (f := id) hi) hx⟩
abbrev FiniteIntersectionClassification := @exercise_3_3_6_c

theorem exercise_3_3_8_a (K L : Set ℝ) (hk : IsCompact K) (hl : IsCompact L) (hn : K.Nonempty)
    (hm : L.Nonempty) (hd : Disjoint K L) :
    ∃ x ∈ K, ∃ y ∈ L, 0 < |x-y| ∧ IsLeast (image2 (fun a b => |a-b|) K L) |x-y| := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩ := (hk.prod hl).exists_isMinOn (hn.prod hm)
    (f := fun z : ℝ × ℝ => |z.1-z.2|) (continuous_fst.sub continuous_snd).abs.continuousOn
  refine ⟨x,hx,y,hy,abs_pos.mpr (sub_ne_zero.mpr (fun he => disjoint_left.mp hd hx (he.symm ▸ hy))),
    ⟨x,hx,y,hy,rfl⟩,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact h (show (a,b) ∈ K ×ˢ L from ⟨ha,hb⟩)
abbrev CompactDistanceAttained := @exercise_3_3_8_a

theorem BadOpenCover (K : Set ℝ) (h : ¬ IsCompact K) :
    ∃ (ι : Type) (U : ι → Set ℝ), OpenCoverOf K U ∧ ¬ FiniteCoverOf K U := by
  rw [(theorem_3_3_8 K).2] at h
  push Not at h
  exact h

theorem exercise_3_3_11 (K : Set ℝ) (h : K = PositiveIntegers ∨ K = RationalPoints ∩ Icc 0 1 ∨ K = range SquaresPartial) :
    ∃ (ι : Type) (U : ι → Set ℝ), OpenCoverOf K U ∧ ¬ FiniteCoverOf K U := by
  apply BadOpenCover
  rcases h with rfl|rfl|rfl
  · exact exercise_3_3_2_a
  · exact exercise_3_3_2_b
  · exact exercise_3_3_2_d
abbrev NoncompactCovers := @exercise_3_3_11

theorem exercise_3_3_13 (K : Set ℝ) : (∀ {ι : Type} (U : ι → Set ℝ), (∀ i, IsClosed (U i)) →
    K ⊆ ⋃ i, U i → FiniteCoverOf K U) ↔ K.Finite := by
  classical
  constructor
  · intro h
    obtain ⟨t,ht⟩ := h (fun x : ℝ => {x}) (fun _ => isClosed_singleton)
      (fun x _ => mem_iUnion.mpr ⟨x,rfl⟩)
    apply t.finite_toSet.subset
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact (show x = y from hxy).symm ▸ hy
  · intro h ι U _ hs
    choose f hf using fun x : K => mem_iUnion.mp (hs x.property)
    letI := h.fintype
    exact ⟨Finset.univ.image f,fun x hx => mem_iUnion₂.mpr
      ⟨f ⟨x,hx⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf ⟨x,hx⟩⟩⟩
abbrev ClompactExactlyFinite := @exercise_3_3_13

end Abbott.UnderstandingAnalysis.Chapter03
