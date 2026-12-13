import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Exercise 4.3.22. Consecutive squares give gaps moving right and growing;
consecutive negative powers of two give gaps moving left and shrinking. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

namespace ComponentProof

abbrev HasListing (G : Set ℝ) (R : Set ℝ → Set ℝ → Prop) : Prop :=
  ∃ I : ℕ → Set ℝ, Function.Injective I ∧ range I = ComponentIntervals G ∧
    ∀ i j, i < j → R (I i) (I j)

abbrev ListingExamples (R : Set ℝ → Set ℝ → Prop) : Prop :=
  (∃ G : Set ℝ, IsOpen G ∧ (ComponentIntervals G).Infinite ∧ HasListing G R) ∧
  (∃ H : Set ℝ, IsOpen H ∧ (ComponentIntervals H).Infinite ∧ ¬ HasListing H R)

abbrev LeftOf (I J : Set ℝ) : Prop := ∀ x ∈ I, ∀ y ∈ J, x < y

abbrev NoLonger (I J : Set ℝ) : Prop := Metric.ediam I ≤ Metric.ediam J

private theorem separated {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hbc : b ≤ c) :
    Disjoint (Ioo a b) (Ioo c d) ∧ LeftOf (Ioo a b) (Ioo c d) ∧
      ¬ LeftOf (Ioo c d) (Ioo a b) := by
  have h : LeftOf (Ioo a b) (Ioo c d) :=
    fun _ hx _ hy => (hx.2.trans_le hbc).trans hy.1
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hcd
  exact ⟨Set.disjoint_left.mpr fun z hz hz' => (lt_irrefl z) (h z hz z hz'), h,
    fun h' => (h x hx y hy).not_ge (h' y hy x hx).le⟩

private theorem no_reverse {G : Set ℝ} {I : ℕ → Set ℝ} {R : Set ℝ → Set ℝ → Prop}
    (hinj : Function.Injective I) (hr : range I = ComponentIntervals G)
    (h : ∀ i j, i < j → ¬ R (I i) (I j)) : ¬ HasListing G R := by
  rintro ⟨J, _, hJ, hord⟩
  have he := hJ.trans hr.symm
  obtain ⟨i, hi⟩ := (show J 0 ∈ range I from he ▸ mem_range_self 0)
  obtain ⟨j, hj⟩ := (show I (i + 1) ∈ range J from he.symm ▸ mem_range_self (i + 1))
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (Nat.lt_succ_self i).ne (hinj (hi.trans hj))
  have hfirst := hord 0 j (Nat.pos_of_ne_zero hj0)
  rw [← hi, hj] at hfirst
  exact h i (i + 1) (Nat.lt_succ_self i) hfirst

private abbrev TwoOrders (R S : Set ℝ → Set ℝ → Prop) : Prop :=
  ∃ G : Set ℝ, IsOpen G ∧ (ComponentIntervals G).Infinite ∧
    HasListing G R ∧ ¬ HasListing G (fun I J => R J I) ∧
    HasListing G S ∧ ¬ HasListing G (fun I J => S J I)

private theorem ordered_gaps (a b : ℕ → ℝ) (R S : Set ℝ → Set ℝ → Prop)
    (hab : ∀ n, a n < b n)
    (h : ∀ i j, i < j →
      let I := Ioo (a i) (b i)
      let J := Ioo (a j) (b j)
      Disjoint I J ∧ (R I J ∧ ¬ R J I) ∧ (S I J ∧ ¬ S J I)) :
    TwoOrders R S := by
  let I := fun n => Ioo (a n) (b n)
  let G := ⋃ n, I n
  have ho : IsOpen G := isOpen_iUnion fun _ => isOpen_Ioo
  have hd : (range I).Pairwise Disjoint :=
    disjoint_range fun i j hij => (h i j hij).1
  have hi : ∀ J ∈ range I, J.Nonempty ∧ IsOpen J ∧ J.OrdConnected := by
    rintro _ ⟨i, rfl⟩
    exact ⟨nonempty_Ioo.mpr (hab i), isOpen_Ioo, ordConnected_Ioo⟩
  have hr : range I = ComponentIntervals G := (p254_l16 hi hd (sUnion_range I)).symm
  have ne : ∀ i j, i < j → I i ≠ I j := by
    intro i j hij he
    have hp : R (I i) (I j) := (h i j hij).2.1.1
    rw [he] at hp
    have hn : ¬ R (I j) (I i) := (h i j hij).2.1.2
    rw [he] at hn
    exact hn hp
  have hinj : Function.Injective I := by
    intro i j he
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (ne i j hlt he).elim
    · rfl
    · exact (ne j i hgt he.symm).elim
  have hinf : (ComponentIntervals G).Infinite := hr ▸ infinite_range_of_injective hinj
  exact ⟨G, ho, hinf,
    ⟨I, hinj, hr, fun i j hij => (h i j hij).2.1.1⟩,
    no_reverse hinj hr (fun i j hij => (h i j hij).2.1.2),
    ⟨I, hinj, hr, fun i j hij => (h i j hij).2.2.1⟩,
    no_reverse hinj hr (fun i j hij => (h i j hij).2.2.2)⟩

private theorem growing_right : TwoOrders NoLonger LeftOf := by
  have h : ∀ n : ℕ, (n : ℝ) ^ 2 < ((n : ℝ) + 1) ^ 2 := by
    intro n
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ordered_gaps (fun n => (n : ℝ) ^ 2) (fun n => ((n : ℝ) + 1) ^ 2)
    NoLonger LeftOf h ?_
  intro i j hij
  have hle : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr hij
  rw [Nat.cast_add, Nat.cast_one] at hle
  have hs := separated (h i) (h j) (pow_le_pow_left₀ (by positivity) hle 2)
  have hl : Metric.ediam (Ioo ((i : ℝ) ^ 2) (((i : ℝ) + 1) ^ 2)) <
      Metric.ediam (Ioo ((j : ℝ) ^ 2) (((j : ℝ) + 1) ^ 2)) := by
    rw [Real.ediam_Ioo, Real.ediam_Ioo, ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (h j))]
    nlinarith
  exact ⟨hs.1, ⟨hl.le, hl.not_ge⟩, hs.2⟩

private theorem shrinking_left :
    TwoOrders (fun I J => NoLonger J I) (fun I J => LeftOf J I) := by
  let r : ℝ := 1 / 2
  have hp : 0 < r := by norm_num [r]
  have hu : r < 1 := by norm_num [r]
  have h : ∀ n : ℕ, r ^ (n + 1) < r ^ n :=
    fun n => pow_lt_pow_right_of_lt_one₀ hp hu (Nat.lt_succ_self n)
  refine ordered_gaps (fun n => r ^ (n + 1)) (fun n => r ^ n)
    (fun I J => NoLonger J I) (fun I J => LeftOf J I) h ?_
  intro i j hij
  have hs := separated (h j) (h i) (pow_le_pow_of_le_one hp.le hu.le
    (show i + 1 ≤ j from hij))
  have hl : Metric.ediam (Ioo (r ^ (j + 1)) (r ^ j)) <
      Metric.ediam (Ioo (r ^ (i + 1)) (r ^ i)) := by
    rw [Real.ediam_Ioo, Real.ediam_Ioo, ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (h i)),
      pow_succ, pow_succ]
    have hlt := pow_lt_pow_right_of_lt_one₀ hp hu hij
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hu)]
  exact ⟨hs.1.symm, ⟨hl.le, hl.not_ge⟩, hs.2⟩

end ComponentProof

open ComponentProof

theorem exercise_4_3_22_a : ListingExamples (fun I J => NoLonger J I) := by
  obtain ⟨G, ho, hi, hs, _⟩ := shrinking_left
  obtain ⟨H, ho', hi', _, hn, _⟩ := growing_right
  exact ⟨⟨G, ho, hi, hs⟩, ⟨H, ho', hi', hn⟩⟩

abbrev ListingLongestFirstExamples := exercise_4_3_22_a

theorem exercise_4_3_22_b : ListingExamples NoLonger := by
  obtain ⟨G, ho, hi, hs, _⟩ := growing_right
  obtain ⟨H, ho', hi', _, hn, _⟩ := shrinking_left
  exact ⟨⟨G, ho, hi, hs⟩, ⟨H, ho', hi', hn⟩⟩

abbrev ListingShortestFirstExamples := exercise_4_3_22_b

theorem exercise_4_3_22_c : ListingExamples LeftOf := by
  obtain ⟨G, ho, hi, _, _, hs, _⟩ := growing_right
  obtain ⟨H, ho', hi', _, _, _, hn⟩ := shrinking_left
  exact ⟨⟨G, ho, hi, hs⟩, ⟨H, ho', hi', hn⟩⟩

abbrev ListingLeftToRightExamples := exercise_4_3_22_c

theorem exercise_4_3_22_d : ListingExamples (fun I J => LeftOf J I) := by
  obtain ⟨G, ho, hi, _, _, hs, _⟩ := shrinking_left
  obtain ⟨H, ho', hi', _, _, _, hn⟩ := growing_right
  exact ⟨⟨G, ho, hi, hs⟩, ⟨H, ho', hi', hn⟩⟩

abbrev ListingRightToLeftExamples := exercise_4_3_22_d

end Bruckner.ElementaryRealAnalysis.Chapter04
