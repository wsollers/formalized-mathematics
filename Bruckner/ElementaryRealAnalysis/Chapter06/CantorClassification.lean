import Bruckner.ElementaryRealAnalysis.Chapter04.CountableCantor
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Perfect

/-! §6.5.1, Exercises 6.5.4–6 (PDF 388, printed 366).
For the classification, split at a gap in each current piece. Give the nth
member of a fixed dense sequence priority at level n whenever it separates
the piece. This makes the binary addresses distinguish every pair of points. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter
open scoped Topology

noncomputable section

def exercise_6_5_4_definition (E : Set ℝ) : Prop :=
  E.Nonempty ∧ Bornology.IsBounded E ∧ Perfect E ∧ IsNowhereDense E

abbrev IsRealCantorSet := exercise_6_5_4_definition

theorem exercise_6_5_4_obstruction :
    (∅ : Set (Set ℝ)).Finite ∧ (∀ E ∈ (∅ : Set (Set ℝ)), IsRealCantorSet E) ∧
      ¬ IsRealCantorSet (⋃₀ (∅ : Set (Set ℝ))) := by
  refine ⟨finite_empty, by simp, fun h => ?_⟩
  simpa using h.1

abbrev EmptyFamilyHasNoCantorUnion := exercise_6_5_4_obstruction

theorem exercise_6_5_4_corrected (F : Set (Set ℝ)) (hF : F.Finite)
    (h : ∀ E ∈ F, IsRealCantorSet E) : IsRealCantorSet (⋃₀ F) ↔ F.Nonempty := by
  constructor
  · intro hU
    obtain ⟨E, hE, _⟩ := nonempty_sUnion.mp hU.1
    exact ⟨E, hE⟩
  rintro ⟨E, hE⟩
  have hcomp : ∀ U ∈ compl '' F, IsOpen U ∧ Dense U := by
    rintro _ ⟨A, hA, rfl⟩
    exact isClosed_isNowhereDense_iff_compl.mp ⟨(h A hA).2.2.1.closed, (h A hA).2.2.2⟩
  have hclosed : IsClosed (⋃₀ F) ∧ IsNowhereDense (⋃₀ F) := by
    rw [isClosed_isNowhereDense_iff_compl, compl_sUnion]
    have hf := hF.image compl
    exact ⟨hf.isOpen_sInter fun U hU => (hcomp U hU).1,
      hf.dense_sInter (fun U hU => (hcomp U hU).1) (fun U hU => (hcomp U hU).2)⟩
  refine ⟨nonempty_sUnion.mpr ⟨E, hE, (h E hE).1⟩,
    (Bornology.isBounded_sUnion hF).mpr fun A hA => (h A hA).2.1,
    ⟨hclosed.1, ?_⟩, hclosed.2⟩
  rintro x ⟨A, hA, hx⟩
  exact ((h A hA).2.2.1.acc x hx).mono (principal_mono.mpr (subset_sUnion_of_mem hA))

abbrev FiniteCantorUnionIffNonemptyFamily := exercise_6_5_4_corrected

theorem exercise_6_5_5 (E : Set ℝ) (hE : IsRealCantorSet E) : ¬ E.Countable := by
  obtain ⟨f, hf, _, hi⟩ := hE.2.2.1.exists_nat_bool_injection hE.1
  intro hc
  letI : Countable E := hc.to_subtype
  let g : cantorSet → E := fun x =>
    ⟨f (cantorSetEquivNatToBool x), hf ⟨cantorSetEquivNatToBool x, rfl⟩⟩
  have hg : Function.Injective g := fun _ _ he =>
    cantorSetEquivNatToBool.injective (hi (congrArg Subtype.val he))
  exact Chapter04.exercise_4_6_5.2 (Set.countable_coe_iff.mp hg.countable)

abbrev EveryRealCantorSetIsUncountable := exercise_6_5_5

abbrev exercise_6_5_6_homeomorphism (A B : Set ℝ) := A ≃ₜ B

abbrev RealSetHomeomorphism := exercise_6_5_6_homeomorphism

abbrev exercise_6_5_6_homeomorphic (A B : Set ℝ) := Nonempty (RealSetHomeomorphism A B)

abbrev RealSetsHomeomorphic := exercise_6_5_6_homeomorphic

namespace CantorClassification

private abbrev Piece := {A : Set ℝ // IsRealCantorSet A}

private theorem compactPiece (A : Piece) : IsCompact A.val :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨A.property.2.2.1.closed, A.property.2.1⟩

private theorem gaps (A : Piece) : IsOpen A.valᶜ ∧ Dense A.valᶜ :=
  isClosed_isNowhereDense_iff_compl.mp ⟨A.property.2.2.1.closed, A.property.2.2.2⟩

private def side (t : ℝ) : Bool → Set ℝ
  | false => Iio t
  | true => Ioi t

private theorem openSide (t : ℝ) (b : Bool) : IsOpen (side t b) := by
  cases b
  · exact isOpen_Iio
  · exact isOpen_Ioi

private theorem side_iff {x t : ℝ} (hne : x ≠ t) (b : Bool) :
    x ∈ side t b ↔ decide (t < x) = b := by
  rcases lt_or_gt_of_ne hne with h | h <;> cases b <;> simp [side, h, h.not_gt, h.le]

private def divides (A : Piece) (t : ℝ) : Prop :=
  t ∉ A.val ∧ ∀ b, (side t b ∩ A.val).Nonempty

private theorem divides_between {A : Piece} {x y t : ℝ} (hx : x ∈ A.val)
    (hy : y ∈ A.val) (ht : t ∉ A.val) (h : t ∈ Ioo x y) : divides A t := by
  refine ⟨ht, ?_⟩
  intro b
  cases b
  · exact ⟨x, h.1, hx⟩
  · exact ⟨y, h.2, hy⟩

private theorem exists_divider (A : Piece) : ∃ t, divides A t := by
  obtain ⟨x, hx⟩ := A.property.1
  obtain ⟨y, ⟨_, hy⟩, hne⟩ :=
    preperfect_iff_nhds.mp A.property.2.2.1.acc x hx univ univ_mem
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨t, ht, hty⟩ := (gaps A).2.exists_between h
    exact ⟨t, divides_between hy hx ht hty⟩
  · obtain ⟨t, ht, htx⟩ := (gaps A).2.exists_between h
    exact ⟨t, divides_between hx hy ht htx⟩

open TopologicalSpace (denseSeq denseRange_denseSeq)

private theorem choose_cut (A : Piece) (n : ℕ) :
    ∃ t, divides A t ∧ (divides A (denseSeq ℝ n) → t = denseSeq ℝ n) := by
  by_cases h : divides A (denseSeq ℝ n)
  · exact ⟨_, h, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := exists_divider A
  exact ⟨t, ht, fun hd => (h hd).elim⟩

private def cut (A : Piece) (n : ℕ) := (choose_cut A n).choose

private theorem cut_spec (A : Piece) (n : ℕ) :
    divides A (cut A n) ∧ (divides A (denseSeq ℝ n) → cut A n = denseSeq ℝ n) :=
  (choose_cut A n).choose_spec

private theorem ne_cut (A : Piece) (n : ℕ) {x : ℝ} (hx : x ∈ A.val) : x ≠ cut A n :=
  fun he => (cut_spec A n).1.1 (he ▸ hx)

private def child (A : Piece) (n : ℕ) (b : Bool) : Piece := by
  refine ⟨side (cut A n) b ∩ A.val, (cut_spec A n).1.2 b,
    A.property.2.1.subset inter_subset_right, ⟨?_, A.property.2.2.1.acc.open_inter (openSide _ _)⟩,
    IsNowhereDense.mono inter_subset_right A.property.2.2.2⟩
  have he : side (cut A n) b ∩ A.val = (side (cut A n) (!b))ᶜ ∩ A.val := by
    ext x
    by_cases hx : x ∈ A.val
    · simp only [mem_inter_iff, mem_compl_iff, side_iff (ne_cut A n hx)]
      cases b <;> by_cases hlt : cut A n < x <;> simp [hlt]
    · simp [hx]
  rw [he]
  exact (openSide _ _).isClosed_compl.inter A.property.2.2.1.closed

private def branch (A : Piece) (u : ℕ → Bool) : ℕ → Piece
  | 0 => A
  | n + 1 => child (branch A u n) n (u n)

private theorem nested (A : Piece) (u : ℕ → Bool) (n : ℕ) :
    (branch A u (n + 1)).val ⊆ (branch A u n).val := inter_subset_right

private theorem cylinder_open (A : Piece) (u : ℕ → Bool) (n : ℕ) :
    IsOpen ((Subtype.val : A.val → ℝ) ⁻¹' (branch A u n).val) := by
  induction n with
  | zero =>
    have h : (Subtype.val : A.val → ℝ) ⁻¹' A.val = univ :=
      eq_univ_iff_forall.mpr fun x => x.property
    rw [branch, h]
    exact isOpen_univ
  | succ n ih =>
    exact ((openSide (cut (branch A u n) n) (u n)).preimage continuous_subtype_val).inter ih

private theorem has_address (A : Piece) (x : A.val) :
    ∃ u : ℕ → Bool, ∀ n, x.val ∈ (branch A u n).val := by
  let D : ℕ → Piece := Nat.rec (motive := fun _ => Piece) A
    (fun n P => child P n (decide (cut P n < x.val)))
  let u := fun n => decide (cut (D n) n < x.val)
  have he : ∀ n, branch A u n = D n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [branch, ih] <;> rfl
  refine ⟨u, fun n => ?_⟩
  rw [he]
  induction n with
  | zero => exact x.property
  | succ n ih => exact ⟨(side_iff (ne_cut (D n) n ih) (u n)).mpr rfl, ih⟩

private def address (A : Piece) (x : A.val) := (has_address A x).choose

private theorem address_mem (A : Piece) (x : A.val) (n : ℕ) :
    x.val ∈ (branch A (address A x) n).val := (has_address A x).choose_spec n

private theorem unique_bit (A : Piece) (n : ℕ) {x : ℝ} {b c : Bool}
    (hb : x ∈ (child A n b).val) (hc : x ∈ (child A n c).val) : b = c :=
  ((side_iff (ne_cut A n hb.2) b).mp hb.1).symm.trans ((side_iff (ne_cut A n hc.2) c).mp hc.1)

private theorem read_bit (A : Piece) (x : A.val) (u : ℕ → Bool) (n : ℕ)
    (hx : x.val ∈ (branch A u (n + 1)).val) : address A x n = u n := by
  have same : ∀ k, x.val ∈ (branch A u k).val → branch A (address A x) k = branch A u k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have he := ih (nested A u k hk)
      have h := address_mem A x (k + 1)
      rw [branch, he] at h
      rw [branch] at hk
      change child (branch A (address A x) k) k (address A x k) = child (branch A u k) k (u k)
      rw [he, unique_bit _ _ h hk]
  have h := address_mem A x (n + 1)
  rw [branch, same n (nested A u n hx)] at h
  rw [branch] at hx
  exact unique_bit _ _ h hx

private theorem address_continuous (A : Piece) : Continuous (address A) := by
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [(cylinder_open A (address A x) (n + 1)).mem_nhds
    (show x ∈ (Subtype.val : A.val → ℝ) ⁻¹' (branch A (address A x) (n + 1)).val from
      address_mem A x (n + 1))] with y hy
  exact (read_bit A y (address A x) n hy).symm

private theorem address_surjective (A : Piece) : Function.Surjective (address A) := by
  intro u
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (branch A u n).val) (nested A u) (fun n => (branch A u n).property.1)
    (compactPiece A) (fun n => (branch A u n).property.2.2.1.closed)
  have h := mem_iInter.mp hx
  let z : A.val := ⟨x, h 0⟩
  exact ⟨z, funext fun n => read_bit A z u n (h (n + 1))⟩

private theorem no_ordered_pair (A : Piece) (u : ℕ → Bool) {x y : ℝ}
    (hx : ∀ n, x ∈ (branch A u n).val) (hy : ∀ n, y ∈ (branch A u n).val) : ¬ x < y := by
  intro hxy
  obtain ⟨t, ht, htxy⟩ := (gaps A).2.exists_between hxy
  obtain ⟨n, hn, hgap⟩ := (denseRange_denseSeq ℝ).exists_mem_open
    (isOpen_Ioo.inter (gaps A).1) ⟨t, htxy, ht⟩
  have hsub : (branch A u n).val ⊆ A.val :=
    antitone_nat_of_succ_le (f := fun k => (branch A u k).val) (nested A u) (Nat.zero_le n)
  have he := (cut_spec (branch A u n) n).2
    (divides_between (hx n) (hy n) (fun h => hgap (hsub h)) hn)
  have h₁ : x ∈ side (cut (branch A u n) n) (u n) := (hx (n + 1)).1
  have h₂ : y ∈ side (cut (branch A u n) n) (u n) := (hy (n + 1)).1
  rw [he] at h₁ h₂
  cases hu : u n
  · rw [hu] at h₂
    exact hn.2.not_gt h₂
  · rw [hu] at h₁
    exact hn.1.not_gt h₁

private theorem address_injective (A : Piece) : Function.Injective (address A) := by
  intro x y he
  have hx := address_mem A x
  rw [he] at hx
  have hy := address_mem A y
  exact Subtype.ext (le_antisymm (not_lt.mp (no_ordered_pair A _ hy hx))
    (not_lt.mp (no_ordered_pair A _ hx hy)))

private def binaryHomeomorph (A : Piece) : A.val ≃ₜ (ℕ → Bool) :=
  letI : CompactSpace A.val := isCompact_iff_compactSpace.mp (compactPiece A)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (address A) ⟨address_injective A, address_surjective A⟩)
    (address_continuous A)

private theorem preperfect_of_homeomorph {C : Set ℝ} (e : C ≃ₜ cantorSet) : Preperfect C := by
  apply preperfect_iff_nhds.mpr
  intro x hx U hU
  let z : C := ⟨x, hx⟩
  obtain ⟨u, _, hu, hlim, _⟩ := (Chapter05.note_112 (e z).val).2 (e z).property
  let v : ℕ → cantorSet := fun n => ⟨u n, (hu n).1⟩
  have hv : Tendsto v atTop (𝓝 (e z)) := tendsto_subtype_rng.mpr hlim
  have ht := (e.symm.continuous.tendsto (e z)).comp hv
  rw [Homeomorph.symm_apply_apply] at ht
  have hw : Tendsto (fun n => (e.symm (v n)).val) atTop (𝓝 x) :=
    (continuous_subtype_val.tendsto z).comp ht
  obtain ⟨n, hn⟩ := (hw.eventually (eventually_mem_set.mpr hU)).exists
  refine ⟨_, ⟨hn, (e.symm (v n)).property⟩, fun he => (hu n).2.1 ?_⟩
  have hz : e.symm (v n) = z := Subtype.ext he
  exact congrArg Subtype.val ((e.apply_symm_apply _).symm.trans (congrArg e hz))

private theorem cantor_of_homeomorph {C : Set ℝ} (e : C ≃ₜ cantorSet) : IsRealCantorSet C := by
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hc : IsCompact C := isCompact_iff_compactSpace.mpr e.symm.compactSpace
  let z := e.symm ⟨0, zero_mem_cantorSet⟩
  refine ⟨⟨z.val, z.property⟩, hc.isBounded, ⟨hc.isClosed, preperfect_of_homeomorph e⟩,
    hc.isClosed.isNowhereDense_iff.mpr ?_⟩
  have hd : IsTotallyDisconnected C := by
    apply totallyDisconnectedSpace_subtype_iff.mp
    apply (e.trans cantorSetHomeomorphNatToBool).isEmbedding.isTotallyDisconnected_range.mp
    exact isTotallyDisconnected_of_totallyDisconnectedSpace _
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a, b, h, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y, hxy, hyb⟩ := exists_between h.2
  exact hxy.ne (hd (Icc x y) ((Icc_subset_Ioo h.1 hyb).trans hs) isPreconnected_Icc
    ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩)

end CantorClassification

theorem exercise_6_5_6 (C : Set ℝ) :
    IsRealCantorSet C ↔ RealSetsHomeomorphic C cantorSet := by
  constructor
  · intro hC
    exact ⟨(CantorClassification.binaryHomeomorph ⟨C, hC⟩).trans cantorSetHomeomorphNatToBool.symm⟩
  · rintro ⟨e⟩
    exact CantorClassification.cantor_of_homeomorph e

abbrev RealCantorSetsIffHomeomorphicToTernaryCantorSet := exercise_6_5_6

end
end Bruckner.ElementaryRealAnalysis.Chapter06
