import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Mathlib.Data.Bool.Basic

/-! §4.3, PDF 252: open unions and the scope of uniqueness in Theorem 4.15. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

theorem p252_l11 {a b : ℝ} (hab : a < b) :
    IsOpen (Ioo a b) ∧ ComponentIntervals (Ioo a b) = {Ioo a b} := by
  refine ⟨isOpen_Ioo, p254_l16 ?_ (pairwise_singleton _ _) (sUnion_singleton _)⟩
  intro I hI
  obtain rfl := mem_singleton_iff.mp hI
  exact ⟨nonempty_Ioo.mpr hab, isOpen_Ioo, ordConnected_Ioo⟩

abbrev SingleOpenIntervalComponent := @p252_l11

theorem p252_l14 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsOpen (Ioo a b ∪ Ioo c d) ∧
    (∀ x ∈ Ioo a b ∪ Ioo c d, x ∈ interior (Ioo a b ∪ Ioo c d)) ∧
    (Disjoint (Ioo a b) (Ioo c d) →
      ComponentIntervals (Ioo a b ∪ Ioo c d) = {Ioo a b, Ioo c d}) := by
  have ho : IsOpen (Ioo a b ∪ Ioo c d) := isOpen_Ioo.union isOpen_Ioo
  refine ⟨ho, fun _ hx => ho.interior_eq.symm ▸ hx, fun hd =>
    p254_l16 ?_ (pairwise_pair.mpr fun _ => ⟨hd, hd.symm⟩) (sUnion_pair _ _)⟩
  intro I hI
  rcases mem_insert_iff.mp hI with rfl | h
  · exact ⟨nonempty_Ioo.mpr hab, isOpen_Ioo, ordConnected_Ioo⟩
  · obtain rfl := mem_singleton_iff.mp h
    exact ⟨nonempty_Ioo.mpr hcd, isOpen_Ioo, ordConnected_Ioo⟩

abbrev TwoOpenIntervalsAndTheirComponents := @p252_l14

theorem p252_l16 {n : ℕ} (a b : Fin n → ℝ) :
    IsOpen (⋃ i, Ioo (a i) (b i)) ∧
      ∀ x ∈ (⋃ i, Ioo (a i) (b i)), x ∈ interior (⋃ i, Ioo (a i) (b i)) := by
  have ho : IsOpen (⋃ i, Ioo (a i) (b i)) := isOpen_iUnion fun _ => isOpen_Ioo
  exact ⟨ho, fun _ hx => ho.interior_eq.symm ▸ hx⟩

abbrev InteriorPointsOfFiniteIntervalUnions := @p252_l16

theorem p252_l18 (a b : ℕ → ℝ) : IsOpen (⋃ n, Ioo (a n) (b n)) := by
  exact isOpen_iUnion fun _ => isOpen_Ioo

abbrev OpenSequenceOfIntervalsUnion := p252_l18

theorem p252_l20 :
    let I := fun n : ℕ => Ioo (((1 : ℝ) / 4) ^ n / 2) ((1 / 4) ^ n)
    let G := Iio (-3 : ℝ) ∪ ⋃ n, I n
    IsOpen G ∧ ComponentIntervals G = insert (Iio (-3 : ℝ)) (range I) := by
  let I := fun n : ℕ => Ioo (((1 : ℝ) / 4) ^ n / 2) ((1 / 4) ^ n)
  have hd : (range I).Pairwise Disjoint := by
    apply ComponentProof.disjoint_range
    intro i j hij
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 : ℝ) / 4)
      (by norm_num) (show i + 1 ≤ j from hij)
    rw [pow_succ] at h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hp : 0 < ((1 : ℝ) / 4) ^ i := by positivity
    linarith [hx.1, hy.2]
  refine ⟨isOpen_Iio.union (isOpen_iUnion fun n => (show IsOpen (I n) from isOpen_Ioo)),
    p254_l16 ?_ ?_ ?_⟩
  · intro J hJ
    rcases mem_insert_iff.mp hJ with rfl | ⟨n, rfl⟩
    · exact ⟨nonempty_Iio, isOpen_Iio, ordConnected_Iio⟩
    · have hp : 0 < ((1 : ℝ) / 4) ^ n := by positivity
      exact ⟨nonempty_Ioo.mpr (by linarith), isOpen_Ioo, ordConnected_Ioo⟩
  · refine hd.insert_of_symm ?_
    rintro _ ⟨n, rfl⟩ _
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hp : 0 < ((1 : ℝ) / 4) ^ n / 2 := by positivity
    exact (not_lt_of_ge (hp.trans hy.1).le) (lt_trans hx (by norm_num : (-3 : ℝ) < 0))
  · rw [sUnion_insert, sUnion_range]

abbrev RayAndShrinkingQuarterScaleIntervals := p252_l20

theorem p252_l23 (G : Set ℝ) :
    IsOpen G ↔ ∃ S : Set (Set ℝ), S.Countable ∧
      (∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧
      S.Pairwise Disjoint ∧ ⋃₀ S = G := by
  constructor
  · intro hG
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, countable_empty, fun _ h => (notMem_empty _ h).elim, pairwise_empty _, sUnion_empty⟩
    · obtain ⟨S, ⟨_, hc, _, hi, hd, hu⟩, _⟩ := theorem_4_15 hG hne
      exact ⟨S, hc, hi, hd, hu⟩
  · rintro ⟨S, _, hi, _, rfl⟩
    exact isOpen_sUnion fun I h => (hi I h).2.1

abbrev OpenIffCountableDisjointIntervalUnion := p252_l23

/-- The order of the two components of the punctured line is not forced. -/
theorem theorem_4_15_permutation :
    ∃ G : Set ℝ, IsOpen G ∧ G.Nonempty ∧
      ∃ A B : Bool → Set ℝ, Function.Injective A ∧ Function.Injective B ∧
        range A = ComponentIntervals G ∧ range B = ComponentIntervals G ∧ A ≠ B := by
  let A : Bool → Set ℝ := fun i => if i then Ioi 0 else Iio 0
  let B : Bool → Set ℝ := fun i => A (!i)
  have hn : A false ≠ A true := by
    intro he
    have h : (-1 : ℝ) ∈ A true := he ▸ (show (-1 : ℝ) ∈ A false from by
      change (-1 : ℝ) < 0
      norm_num)
    change (0 : ℝ) < -1 at h
    norm_num at h
  have hd : Disjoint (A false) (A true) :=
    Set.disjoint_left.mpr fun x hx hy => lt_asymm (show x < 0 from hx) (show 0 < x from hy)
  let G := A false ∪ A true
  have he : ComponentIntervals G = {A false, A true} := by
    refine p254_l16 ?_ (pairwise_pair.mpr fun _ => ⟨hd, hd.symm⟩) (sUnion_pair _ _)
    intro I hI
    rcases mem_insert_iff.mp hI with rfl | h
    · exact ⟨nonempty_Iio, isOpen_Iio, ordConnected_Iio⟩
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨nonempty_Ioi, isOpen_Ioi, ordConnected_Ioi⟩
  have hr : range A = ComponentIntervals G := by
    rw [he]
    ext I
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp
    · intro hI
      rcases mem_insert_iff.mp hI with rfl | h
      · exact ⟨false, rfl⟩
      · exact ⟨true, (mem_singleton_iff.mp h).symm⟩
  refine ⟨G, isOpen_Iio.union isOpen_Ioi, ⟨-1, Or.inl (by change (-1 : ℝ) < 0; norm_num)⟩,
    A, B, Bool.injective_iff.mpr hn, Bool.injective_iff.mpr hn.symm, hr, ?_,
    fun h => hn (congrFun h false)⟩
  rw [← hr]
  ext I
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨!i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨!i, by simp [B]⟩

abbrev TwoOrdersForTheSameOpenSet := theorem_4_15_permutation

end Bruckner.ElementaryRealAnalysis.Chapter04
