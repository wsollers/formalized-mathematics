import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology
open scoped Pointwise

namespace EscapingRows

abbrev Row := ℕ →₀ ℤ
abbrev Tables := Multiplicative (ℕ →₀ Row)

def total := Finsupp.linearCombination ℤ (fun _ : ℕ => (1 : ℤ))

def totals : Tables →* Multiplicative (ℕ → ℤ) where
  toFun x := .ofAdd fun i => total (x.toAdd i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    exact map_zero total
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    exact map_add total (x.toAdd i) (y.toAdd i)

-- Inspect entire initial rows, and arbitrarily long finite prefixes in all other rows.
def window (n : ℕ) (cut : ℕ → ℕ) : Set Tables :=
  {x | ∀ i j, i < n ∨ j < cut i → x.toAdd i j = 0}

def basis : GroupFilterBasis Tables := by
  apply groupFilterBasisOfComm {U | ∃ n cut, U = window n cut}
  · exact ⟨_,0,0,rfl⟩
  · rintro _ _ ⟨n,c,rfl⟩ ⟨m,d,rfl⟩
    refine ⟨_,⟨max n m,fun i => max (c i) (d i),rfl⟩,fun x inside => ⟨?_,?_⟩⟩
    · exact fun i j test => inside i j
        (test.imp (fun h => h.trans_le (le_max_left ..)) (fun h => h.trans_le (le_max_left ..)))
    exact fun i j test => inside i j
      (test.imp (fun h => h.trans_le (le_max_right ..)) (fun h => h.trans_le (le_max_right ..)))
  · rintro _ ⟨n,c,rfl⟩
    exact fun _ _ _ => rfl
  · rintro _ ⟨n,c,rfl⟩
    refine ⟨_,⟨n,c,rfl⟩,?_⟩
    rintro _ ⟨x,left,y,right,rfl⟩ i j test
    change x.toAdd i j + y.toAdd i j = 0
    rw [left i j test,right i j test,zero_add]
  rintro _ ⟨n,c,rfl⟩
  refine ⟨_,⟨n,c,rfl⟩,fun x inside i j test => ?_⟩
  change -(x.toAdd i j) = 0
  rw [inside i j test,neg_zero]

def stage (cut : ℕ → ℕ) (n : ℕ) : Tables :=
  .ofAdd (Finsupp.onFinset (Finset.range n)
    (fun i => if i < n then Finsupp.single (cut i) (1 : ℤ) else 0)
    (fun i nonzero => Finset.mem_range.mpr (by
      by_contra missed
      exact nonzero (if_neg missed))))

private theorem stageRow (cut : ℕ → ℕ) (n i : ℕ) :
    (stage cut n).toAdd i = if i < n then Finsupp.single (cut i) (1 : ℤ) else 0 := rfl

abbrev project := QuotientGroup.mk' totals.ker
def partialTotals (n : ℕ) := project (stage 0 n)

private theorem projectStage (cut : ℕ → ℕ) (n : ℕ) : project (stage cut n) = partialTotals n := by
  apply QuotientGroup.kerLift_injective totals
  change totals (stage cut n) = totals (stage 0 n)
  apply Multiplicative.toAdd.injective
  funext i
  change total ((stage cut n).toAdd i) = total ((stage 0 n).toAdd i)
  by_cases early : i < n <;> simp [stageRow,early,total]

local instance : TopologicalSpace Tables := basis.topology
local instance : IsTopologicalGroup Tables := basis.isTopologicalGroup

private theorem partialsCauchy :
    @Cauchy _ (LeftStructure (Tables ⧸ totals.ker)) (map partialTotals atTop) := by
  letI := LeftStructure (Tables ⧸ totals.ker)
  refine theorem_12_1_1.1.cauchy_iff.mpr ⟨by infer_instance,fun U near => ?_⟩
  have quotient : IsQuotientMap project := QuotientGroup.isQuotientMap_mk _
  have around : project ⁻¹' U ∈ 𝓝 (1 : Tables) :=
    quotient.continuous.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨_,⟨n,cut,rfl⟩,inside⟩ := basis.nhds_one_hasBasis.mem_iff.mp around
  refine ⟨partialTotals '' Ici n,image_mem_map (Ici_mem_atTop n),?_⟩
  rintro _ ⟨a,largeA,rfl⟩ _ ⟨b,largeB,rfl⟩
  change (partialTotals a)⁻¹ * partialTotals b ∈ U
  rw [← projectStage cut a,← projectStage cut b,← map_inv,← map_mul]
  refine inside (show (stage cut a)⁻¹ * stage cut b ∈ window n cut from ?_)
  intro i j test
  change -((stage cut a).toAdd i j) + (stage cut b).toAdd i j = 0
  rcases test with early | short
  · rw [stageRow,stageRow,if_pos (early.trans_le largeA),if_pos (early.trans_le largeB),
      neg_add_cancel]
  rw [stageRow,stageRow]
  split_ifs <;> simp [Finsupp.single_apply,short.ne']

private theorem cannotLift (L : Filter Tables) (small : @Cauchy _ (LeftStructure Tables) L)
    (lifts : map project L = map partialTotals atTop) : False := by
  letI := LeftStructure Tables
  haveI := small.1
  have agrees (n : ℕ) (cut : ℕ → ℕ) :
      ∃ x : Tables, ∀ᶠ y in L, ∀ i j, i < n ∨ j < cut i → y.toAdd i j = x.toAdd i j := by
    obtain ⟨A,large,close⟩ := (theorem_12_1_1.1.cauchy_iff.mp small).2 (window n cut)
      (basis.mem_nhds_one ⟨n,cut,rfl⟩)
    obtain ⟨x,member⟩ := Filter.nonempty_of_mem large
    refine ⟨x,?_⟩
    filter_upwards [large] with y inside i j test
    have difference : -(x.toAdd i j) + y.toAdd i j = 0 := close x member y inside i j test
    exact (neg_add_eq_zero.mp difference).symm
  have active (i : ℕ) : ∃ j, ∀ᶠ y in L, y.toAdd i j ≠ 0 := by
    obtain ⟨x,stable⟩ := agrees (i+1) 0
    have eventuallyOne : ∀ᶠ z in map project L,
        (QuotientGroup.kerLift totals z).toAdd i = 1 := by
      rw [lifts,eventually_map]
      filter_upwards [eventually_gt_atTop i] with n large
      change total ((stage 0 n).toAdd i) = 1
      simp [stageRow,large,total]
    obtain ⟨z,same,unit⟩ := (stable.and (eventually_map.mp eventuallyOne)).exists
    have nonzero : z.toAdd i ≠ 0 := by
      change total (z.toAdd i) = 1 at unit
      intro zero
      rw [zero,map_zero] at unit
      exact zero_ne_one unit
    have detected : ∃ j, z.toAdd i j ≠ 0 := by
      by_contra! invisible
      exact nonzero (Finsupp.ext invisible)
    obtain ⟨j,hit⟩ := detected
    refine ⟨j,?_⟩
    filter_upwards [stable] with y agreement
    rw [agreement i j (.inl (Nat.lt_succ_self _)),← same i j (.inl (Nat.lt_succ_self _))]
    exact hit
  choose column visible using active
  obtain ⟨x,stable⟩ := agrees 0 (fun i => column i + 1)
  obtain ⟨i,absent⟩ := Infinite.exists_notMem_finset x.toAdd.support
  obtain ⟨y,same,nonzero⟩ := (stable.and (visible i)).exists
  apply nonzero
  rw [same i (column i) (.inr (Nat.lt_succ_self _)),Finsupp.notMem_support_iff.mp absent]
  rfl

end EscapingRows
open EscapingRows
local instance : TopologicalSpace Tables := basis.topology
local instance : IsTopologicalGroup Tables := basis.isTopologicalGroup

theorem problem_12_3_104_lift_note :
    IsQuotientMap project ∧ @Cauchy _ (LeftStructure (Tables ⧸ totals.ker)) (map partialTotals atTop) ∧
      ¬ ∃ L : Filter Tables, @Cauchy _ (LeftStructure Tables) L ∧
        map project L = map partialTotals atTop := by
  refine ⟨QuotientGroup.isQuotientMap_mk _,partialsCauchy,?_⟩
  rintro ⟨L,small,lifts⟩
  exact cannotLift L small lifts

abbrev RowSumQuotientHasCauchyFilterWithoutLift := problem_12_3_104_lift_note -- 286:31-33

end Wilansky.TopologyForAnalysis.Chapter12
