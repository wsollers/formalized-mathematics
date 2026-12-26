import Wilansky.TopologyForAnalysis.Chapter14.OrdinalIntervals
import Wilansky.TopologyForAnalysis.Chapter11.CompactOrders

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology TopologicalSpace Order Ordinal Cardinal OnePoint Chapter07 Chapter08 Chapter11
open scoped Uniformity
local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval
local instance : Nonempty W := ⟨ordinalZero⟩
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2
local instance : CountablyCompactSpace W := p340_l17
local instance : CompactSpace W₊ := p339_l36.1

theorem compactInitial (x : W) : IsCompact (Iic x) := by
  rw [Subtype.isCompact_iff]
  have eq : Subtype.val '' Iic x = Iic x.val := by
    ext a
    constructor
    · rintro ⟨b,below,rfl⟩
      change b.val ≤ x.val at below
      exact mem_Iic.mpr below
    intro below
    have small := (mem_Iic.mp below).trans_lt (mem_Iio.mp x.property)
    refine ⟨⟨a,mem_Iio.mpr small⟩,?_,rfl⟩
    change a ≤ x.val
    exact mem_Iic.mp below
  rw [eq]
  exact compactOrdinalSegment _

theorem tailSquare {U : Set (W × W)} (near : U ∈ DiagonalFilter W) :
    ∃ a, Ici a ×ˢ Ici a ⊆ U := by
  by_contra none
  have bad (a : W) : ∃ x y, a ≤ x ∧ a ≤ y ∧ (x,y) ∉ U := by
    by_contra! good
    exact none ⟨a,fun p hit => good _ _ hit.1 hit.2⟩
  choose left right low high miss using bad
  let steps : ℕ → W := Nat.rec ordinalZero (fun _ a => max (left a) (right a))
  have rising : Monotone steps :=
    monotone_nat_of_le_succ fun n => (low _).trans (le_max_left _ _)
  obtain ⟨a,limit⟩ := problem_14_5_8_a steps rising
  have shifted := limit.comp (tendsto_add_atTop_nat 1)
  have first : Tendsto (left ∘ steps) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le limit shifted
      (fun n => low _) (fun n => le_max_left _ _)
  have second : Tendsto (right ∘ steps) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le limit shifted
      (fun n => high _) (fun n => le_max_right _ _)
  obtain ⟨n,hit⟩ := ((first.prodMk_nhds second).eventually
    (mem_nhdsSet_iff_forall.mp near (a,a) rfl)).exists
  exact miss (steps n) hit

theorem p340_l40 (f : C(W,ℝ)) (a : W) : IsCompact (f '' Ici a) :=
  (isClosed_Ici.isCountablyCompact.image f.continuous).isCompact
abbrev OrdinalTailImageCompact := p340_l40 -- 340:40-43 | A closed tail is countably compact and its real image is compact.
theorem p340_l51 (f : C(W,ℝ)) : ∃ a, ∀ x ≥ a, f x = f a := by
  have control (n : ℕ) : ∃ a, ∀ x ≥ a, ∀ y ≥ a, dist (f x) (f y) < 1 / ((n:ℝ) + 1) := by
    let U := {p : W × W | dist (f p.1) (f p.2) < 1 / ((n:ℝ) + 1)}
    have opened : IsOpen U := isOpen_lt ((f.continuous.comp continuous_fst).dist
      (f.continuous.comp continuous_snd)) continuous_const
    obtain ⟨a,inside⟩ := tailSquare (U := U) (opened.mem_nhdsSet.mpr (by
      rintro ⟨x,y⟩ (same : x = y)
      subst y; simp [U]; positivity))
    exact ⟨a,fun x hx y hy => inside (show (x,y) ∈ Ici a ×ˢ Ici a from
      ⟨mem_Ici.mpr hx,mem_Ici.mpr hy⟩)⟩
  choose bound tight using control
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 bound
  refine ⟨a,fun x hx => dist_le_zero.mp ?_⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  exact Eventually.of_forall fun n => (tight n x ((upper (mem_range_self n)).trans hx)
    a (upper (mem_range_self n))).le
abbrev RealFunctionsConstantOnOrdinalTails := p340_l51 -- 340:40-54 | Simultaneous shrinking distance tests on tail squares force exact equality.

theorem p341_l06 : CEmbedded ((↑) : W → OnePoint W) := by
  intro f
  obtain ⟨a,stable⟩ := p340_l51 f
  let extend : OnePoint W → ℝ := fun p => p.elim (f a) f
  refine ⟨⟨extend,continuous_iff_continuousAt.mpr ?_⟩,rfl⟩
  intro point
  induction point using OnePoint.rec with
  | coe x => exact continuousAt_coe.mpr f.continuous.continuousAt
  | infty =>
    refine continuousAt_infty.mpr fun S near => ⟨Iic a,isClosed_Iic,compactInitial a,?_⟩
    intro x outside
    change f x ∈ S
    change ¬ x ≤ a at outside
    rw [stable x (not_le.mp outside).le]
    exact mem_of_mem_nhds near
abbrev CountableOrdinalsRealEmbedded := p341_l06 -- 340:54-341:7 | Extend at infinity by the stable value.
theorem p341_l07 : EquivalentOver (eta (X := W)) ((↑) : W → OnePoint W) := by
  obtain ⟨h,agrees⟩ := theorem_8_5_2 ⟨p172_l08,inferInstance⟩ (example_8_5_2_a p341_l06)
  exact ⟨h.symm,funext fun x => h.symm_apply_eq.mpr (congrFun agrees x).symm⟩
abbrev OrdinalBetaIsOnePoint := p341_l07 -- 341:6-7 | This one-point compactification identifies beta over the original space.
theorem problem_14_5_10 : ∃! u : UniformSpace W, u.toTopologicalSpace = (inferInstance : TopologicalSpace W) :=
  problem_11_5_108 p341_l07
abbrev UniqueOrdinalUniformity := problem_14_5_10 -- 341:46 | Countable compactness and the beta identification imply uniqueness.
theorem problem_14_5_11_c : NormalSpace W ∧ SeqCompactSpace (Beta W) := by
  obtain ⟨h,_⟩ := p341_l07
  let change := h.trans OrdinalCompactification
  letI := problem_14_5_11_b
  refine ⟨p340_l26,isSeqCompact_univ_iff.mp ?_⟩
  intro terms _
  obtain ⟨limit,indices,rises,converges⟩ := SeqCompactSpace.tendsto_subseq (change ∘ terms)
  exact ⟨change.symm limit,mem_univ _,indices,rises,by
    simpa [Function.comp_def] using (change.symm.continuous.tendsto limit).comp converges⟩
abbrev NormalExampleWithSequentiallyCompactBeta := problem_14_5_11_c -- 341:49-50 | Transport sequential compactness along the compactification equivalence.

theorem problem_14_5_201 :
    (AlphaUniformity W).toTopologicalSpace = (inferInstance : TopologicalSpace W) ∧
      𝓤[AlphaUniformity W] = DiagonalFilter W := by
  refine ⟨example_11_4_2_alphaTopology,le_antisymm ?_ ?_⟩
  · letI : UniformSpace (OnePoint W) := uniformSpaceOfCompactR1
    intro U near
    obtain ⟨a,small⟩ := tailSquare near
    let embed := ((↑) : W → OnePoint W)
    let pairs := Prod.map embed embed
    have embedded : IsOpenEmbedding pairs := isOpenEmbedding_coe.prodMap isOpenEmbedding_coe
    let outside := (embed '' Iic a)ᶜ
    let V := (pairs '' U) ∪ (outside ×ˢ outside)
    have around : V ∈ 𝓤 (OnePoint W) := by
      rw [← nhdsSet_diagonal_eq_uniformity]
      apply mem_nhdsSet_iff_forall.mpr
      rintro ⟨x,y⟩ (same : x = y)
      subst y
      induction x using OnePoint.rec with
      | infty =>
        have far : outside ∈ 𝓝 ∞ := ((compactInitial a).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
          OnePoint.infty_notMem_image_coe
        exact mem_of_superset (prod_mem_nhds far far) subset_union_right
      | coe x =>
        have localNear : U ∈ 𝓝 (x,x) := mem_nhdsSet_iff_forall.mp near (x,x) rfl
        exact mem_of_superset (embedded.isOpenMap.image_mem_nhds localNear) subset_union_left
    change U ∈ comap pairs (𝓤 (OnePoint W))
    refine mem_comap.mpr ⟨V,around,?_⟩
    rintro ⟨b,c⟩ (⟨p,hit,same⟩ | far)
    · exact embedded.injective same ▸ hit
    have tail (x : W) (hx : embed x ∈ outside) : x ∈ Ici a :=
      mem_Ici.mpr (lt_of_not_ge fun h => hx (mem_image_of_mem embed (mem_Iic.mpr h))).le
    exact small (show (b,c) ∈ Ici a ×ˢ Ici a from ⟨tail b far.1,tail c far.2⟩)
  have weaker : @DiagonalFilter W (AlphaUniformity W).toTopologicalSpace ≤ 𝓤[AlphaUniformity W] :=
    @nhdsSet_diagonal_le_uniformity W (AlphaUniformity W)
  rw [example_11_4_2_alphaTopology] at weaker
  exact weaker
abbrev OrdinalDiagonalUniformity := problem_14_5_201 -- 342:25 | A large square on a tail supplies the missing neighborhood at infinity.
theorem problem_14_5_202 : ¬ @CompleteSpace W (AlphaUniformity W) :=
  problem_11_3_22_c problem_7_1_114 p339_l50.2.2 _ example_11_4_2_alphaTopology
abbrev OrdinalDiagonalIncomplete := problem_14_5_202 -- 342:26 | The compatible diagonal uniformity is incomplete by pseudocompactness and noncompactness.

theorem p338_l31 :
    𝓤[AlphaUniformity W] = DiagonalFilter W ∧ ¬ @allCoversUniform W (AlphaUniformity W) :=
  ⟨problem_14_5_201.2,fun covers => problem_14_5_202
    (@problem_14_4_2 W (AlphaUniformity W) covers)⟩
abbrev LargestStructureMayMissOpenCovers := p338_l31 -- 338:31-34 | The ordinal diagonal uniformity is incomplete, so some open cover fails to be uniform.

end Wilansky.TopologyForAnalysis.Chapter14
