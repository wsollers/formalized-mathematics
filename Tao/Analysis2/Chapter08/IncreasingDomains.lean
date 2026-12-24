import Tao.Analysis2.Chapter08.NonnegativeProperties
import Tao.Analysis2.Chapter07.MonotoneMeasureLimits

/-! The last step of Tao's monotone convergence proof, PDF 188.
Apply continuity of measure from below to each fixed level set. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal Function

variable {n : ℕ} {Ω E : Set (Coordinates n)} {s : Coordinates n → ℝ}

def cutLevels (hs : SimpleOn Ω s) (he : Lebesgue E) : Pieces E (s '' Ω) where
  sets i := (levelPieces hs).sets i ∩ E
  measurable i := (lemma_7_4_4_c ((levelPieces hs).measurable i) he).1
  subset _ := inter_subset_right
  disjoint := fun _ _ h =>
    ((levelPieces hs).disjoint h).mono inter_subset_left inter_subset_left

theorem p188_l23 (hs : SimpleOn Ω s) (he : Lebesgue E) (hsub : E ⊆ Ω) :
    letI := hs.2.fintype
    simpleIntegral E s = ∑ i : s '' Ω, ENNReal.ofReal i.val * outer (level Ω s i.val ∩ E) := by
  letI := hs.2.fintype
  apply integralOnPieces (cutLevels hs he) Subtype.val
  intro x hx
  exact ((cutLevels hs he).sumOnPiece Subtype.val
    (i := ⟨s x,mem_image_of_mem _ (hsub hx)⟩) ⟨⟨hsub hx,rfl⟩,hx⟩).symm

abbrev RestrictLevelExpansion := @p188_l23

variable [NeZero n] {A : ℕ → Set (Coordinates n)}

theorem p188_l37 (ha : ∀ k, Lebesgue (A k)) (hm : Monotone A)
    (hu : ⋃ k, A k = Ω) (he : Lebesgue E) (hs : E ⊆ Ω) :
    (⨆ k, outer (E ∩ A k)) = outer E := by
  have h : Monotone (fun k => E ∩ A k) :=
    fun _ _ hij => inter_subset_inter_right _ (hm hij)
  have lim := exercise_7_2_3_a p175_l42
    (fun k => (lemma_7_4_4_c he (ha k)).1) h
  rw [← inter_iUnion,hu,inter_eq_self_of_subset_left hs] at lim
  exact tendsto_nhds_unique (tendsto_atTop_iSup
    (show Monotone (fun k => outer (E ∩ A k)) from
      fun _ _ hij => lemma_7_2_5_vii (h hij))) lim

abbrev LevelMeasureIncreasingLimit := @p188_l37

theorem p188_l03 (hs : SimpleOn Ω s) (ha : ∀ k, Lebesgue (A k))
    (hm : Monotone A) (hu : ⋃ k, A k = Ω) :
    (⨆ k, simpleIntegral (A k) s) = simpleIntegral Ω s := by
  letI := hs.2.fintype
  let P := levelPieces hs
  let v (i : s '' Ω) (k : ℕ) := ENNReal.ofReal i.val * outer (P.sets i ∩ A k)
  have hv (i) : Monotone (v i) := fun _ _ h =>
    mul_le_mul_right (lemma_7_2_5_vii (inter_subset_inter_right _ (hm h))) _
  have he (k) : simpleIntegral (A k) s = ∑ i, v i k :=
    p188_l23 hs (ha k) (hu ▸ subset_iUnion A k)
  simp_rw [he]
  rw [← ENNReal.finsetSum_iSup_of_monotone hv,integralOnPieces P _ (lemma_8_1_4 hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold v
  rw [← ENNReal.mul_iSup,p188_l37 ha hm hu (P.measurable i) (P.subset i)]

abbrev SimpleIntegralIncreasingDomains := @p188_l03

end

end Tao.Analysis2.Chapter08
