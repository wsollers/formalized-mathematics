import Wilansky.TopologyForAnalysis.Chapter12.GroupUniformities
import Wilansky.TopologyForAnalysis.Chapter11.Gauges
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace Chapter02
open scoped Uniformity

section OrbitDistance
variable {G : Type*} [Group G] [PseudoMetricSpace G]

private def orbitDistance (x y : G) : ℝ := ⨆ a : G, min (dist (a*x) (a*y)) 1

private theorem orbitBound (a x y : G) : min (dist (a*x) (a*y)) 1 ≤ orbitDistance x y :=
  le_ciSup (show BddAbove (range (fun b : G => min (dist (b*x) (b*y)) 1)) from
    ⟨1,by rintro _ ⟨b,rfl⟩; exact min_le_right _ _⟩) a

private theorem orbitNonneg (x y : G) : 0 ≤ orbitDistance x y :=
  (le_min dist_nonneg zero_le_one).trans (orbitBound 1 x y)

private theorem orbitLaws : IsSemimetric (orbitDistance (G := G)) := by
  refine ⟨orbitNonneg,fun x y => ?_,fun x => ?_,fun x y z => ?_⟩
  · unfold orbitDistance
    exact iSup_congr fun a => by rw [dist_comm]
  · simp [orbitDistance]
  apply ciSup_le
  intro a
  have left := orbitBound a x y
  have right := orbitBound a y z
  rcases le_total (dist (a*x) (a*y)) 1 with first | first
  · rw [min_eq_left first] at left
    rcases le_total (dist (a*y) (a*z)) 1 with second | second
    · rw [min_eq_left second] at right
      exact (min_le_left _ _).trans ((dist_triangle _ _ _).trans (add_le_add left right))
    rw [min_eq_right second] at right
    exact (min_le_right _ _).trans (by linarith [orbitNonneg x y])
  rw [min_eq_right first] at left
  exact (min_le_right _ _).trans (by linarith [orbitNonneg y z])

private theorem orbitInvariant : LeftInvariant (orbitDistance (G := G)) := by
  intro b x y
  apply le_antisymm
  · apply ciSup_le
    intro a
    simpa only [mul_assoc] using orbitBound (a*b) x y
  apply ciSup_le
  intro a
  simpa only [mul_assoc,inv_mul_cancel_left] using orbitBound (a*b⁻¹) (b*x) (b*y)

private theorem orbitUniformity [IsTopologicalGroup G]
    (compatible : 𝓤 G = 𝓤[LeftStructure G]) :
    (asSpace (orbitLaws (G := G))).toUniformSpace = LeftStructure G := by
  apply UniformSpace.ext
  rw [← compatible]
  have strips : (𝓤[(asSpace (orbitLaws (G := G))).toUniformSpace]).HasBasis
      (fun r : ℝ => 0 < r) (fun r => {p : G × G | orbitDistance p.1 p.2 < r}) :=
    @Metric.uniformity_basis_dist G (asSpace orbitLaws)
  apply strips.ext Metric.uniformity_basis_dist
  · intro r positive
    have near : {p : G × G | orbitDistance p.1 p.2 < r} ∈ 𝓤 G := by
      have small := (Metric.uniformity_basis_dist (α := G)).mem_of_mem (half_pos positive)
      rw [compatible] at small
      obtain ⟨U,valid,sub⟩ := theorem_12_1_1.1.mem_iff.mp small
      rw [compatible]
      refine mem_of_superset (theorem_12_1_1.1.mem_of_mem valid) ?_
      rintro ⟨x,y⟩ (hit : x⁻¹*y ∈ U)
      change orbitDistance x y < r
      refine lt_of_le_of_lt (ciSup_le fun a => ?_) (half_lt_self positive)
      have shifted : (a*x,a*y) ∈ LeftConnector U := by
        change (a*x)⁻¹*(a*y) ∈ U
        simpa [mul_assoc]
      exact (min_le_left _ _).trans (show dist (a*x) (a*y) < r/2 from sub shifted).le
    exact Metric.uniformity_basis_dist.mem_iff.mp near
  intro r positive
  refine ⟨min r 1,lt_min positive zero_lt_one,?_⟩
  rintro ⟨x,y⟩ (hit : orbitDistance x y < min r 1)
  have strict : min (dist x y) 1 < min r 1 := by simpa using (orbitBound 1 x y).trans_lt hit
  exact show dist x y < r from lt_of_not_ge fun opposite =>
    (not_le_of_gt strict) (min_le_min opposite le_rfl)
end OrbitDistance

section AbelianGauges
variable {A : Type*} [CommGroup A] [topology : TopologicalSpace A] [IsTopologicalGroup A]

theorem problem_12_2_130 {V : Set A} (near : V ∈ 𝓝 1) :
    ∃ (p : A → ℝ) (ε : ℝ), AbsoluteValueFunction p ∧ Continuous p ∧ 0 < ε ∧
      {x | p x < ε} ⊆ V := by
  obtain ⟨m,coarse,controls⟩ := @Chapter11.lemma_11_5_2 A (LeftStructure A)
    (LeftConnector V) (theorem_12_1_1.1.mem_of_mem near)
  let d := @orbitDistance A _ m
  let p := fun x : A => d x 1
  have law : IsSemimetric d := @orbitLaws A _ m
  have left : LeftInvariant d := @orbitInvariant A _ m
  have valid : AbsoluteValueFunction p := p258_l43 (p259_l27 left law)
  obtain ⟨r,positive,small⟩ := (@Metric.uniformity_basis_dist A m).mem_iff.mp controls
  refine ⟨p,min r 1,valid,?_,lt_min positive zero_lt_one,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    have strip := (@Metric.uniformity_basis_dist A m).mem_of_mem (half_pos pos)
    obtain ⟨U,around,inside⟩ := theorem_12_1_1.1.mem_iff.mp (UniformSpace.le_def.mp coarse strip)
    filter_upwards [(continuous_const.mul continuous_id : Continuous (x⁻¹ * ·)).continuousAt
      |>.preimage_mem_nhds (show U ∈ 𝓝 (x⁻¹*x) by simpa)] with y member
    have close : d x y < ε := by
      refine lt_of_le_of_lt (ciSup_le fun a => ?_) (half_lt_self pos)
      have hit : (a*x,a*y) ∈ LeftConnector U := by
        change (a*x)⁻¹*(a*y) ∈ U
        simpa [mul_assoc] using (show x⁻¹*y ∈ U from member)
      exact (min_le_left _ _).trans (show @dist A m.toDist (a*x) (a*y) < ε/2 from inside hit).le
    rw [Real.dist_eq,abs_lt]
    unfold p
    constructor <;> linarith [law.triangle x y 1,law.triangle y x 1,law.symmetric x y]
  intro x hit
  have strict : min (@dist A m.toDist 1 x) 1 < min r 1 := by
    have lower := @orbitBound A _ m 1 1 x
    simpa only [one_mul] using lower.trans_lt ((law.symmetric 1 x).trans_lt hit)
  have close : @dist A m.toDist 1 x < r := lt_of_not_ge fun opposite =>
    (not_le_of_gt strict) (min_le_min opposite le_rfl)
  simpa [LeftConnector,p262_l13] using small (show (1,x) ∈
    {pair : A × A | @dist A m.toDist pair.1 pair.2 < r} from close)
abbrev ContinuousAbelianLengthRefiningNeighborhood := @problem_12_2_130 -- 280:65-281:10

abbrev ContinuousLength (A : Type*) [CommGroup A] [TopologicalSpace A] :=
  {p : A → ℝ // AbsoluteValueFunction p ∧ Continuous p}
def LengthCopy (_ : ContinuousLength A) := A
instance lengthCopyGroup (p : ContinuousLength A) : CommGroup (LengthCopy p) :=
  inferInstanceAs (CommGroup A)
instance lengthCopyMetric (p : ContinuousLength A) : PseudoMetricSpace (LengthCopy p) :=
  asSpace (example_12_1_1 p.property.1.toLengthLaws)
instance lengthCopyLaw (p : ContinuousLength A) : IsTopologicalGroup (LengthCopy p) :=
  p259_l04 p.property.1

def lengthDiagonal (A : Type*) [CommGroup A] [TopologicalSpace A] :
    A →* ∀ p : ContinuousLength A, LengthCopy p where
  toFun x _ := x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem problem_12_2_131 : IsEmbedding (lengthDiagonal A) := by
  have regular : Continuous (lengthDiagonal A) := by
    apply continuous_pi
    intro p
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun y : A => p.val (y⁻¹*x)) (𝓝 x) (𝓝 0)
    simpa [p.property.1.unit,Function.comp_def] using
      (p.property.2.comp (continuous_inv.mul (continuous_const (y := x)))).tendsto x
  refine ⟨IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_,?_⟩
  · refine le_antisymm (tendsto_iff_comap.mp (by simpa using regular.tendsto 1)) ?_
    intro U near
    obtain ⟨p,r,valid,continuousP,positive,small⟩ := problem_12_2_130 near
    let coordinate : ContinuousLength A := ⟨p,valid,continuousP⟩
    have around := (continuous_apply coordinate :
      Continuous (fun f : ∀ p : ContinuousLength A, LengthCopy p => f coordinate)).continuousAt
      (x := 1) |>.preimage_mem_nhds (Metric.ball_mem_nhds _ positive)
    refine mem_of_superset (preimage_mem_comap around) (fun x hit => small ?_)
    change p (x⁻¹ * 1) < r at hit
    simpa [valid.inverse] using hit
  obtain ⟨p,_,valid,continuousP,_⟩ := problem_12_2_130 (A := A) univ_mem
  exact fun x y equal => congrFun equal ⟨p,valid,continuousP⟩
abbrev AbelianDiagonalEmbeddingIntoSemimetricGroups := @problem_12_2_131 -- 281:11-13
end AbelianGauges

variable {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]

theorem theorem_12_2_3 [FirstCountableTopology G] :
    ∃ m : PseudoMetricSpace G, m.toUniformSpace = LeftStructure G ∧
      LeftInvariant (@dist G m.toDist) := by
  letI := LeftStructure G
  haveI : IsCountablyGenerated (𝓤 G) := by
    change IsCountablyGenerated (comap (fun p : G × G => p.1⁻¹*p.2) (𝓝 1))
    infer_instance
  letI := UniformSpace.pseudoMetricSpace G
  exact ⟨asSpace orbitLaws,orbitUniformity rfl,orbitInvariant⟩
abbrev FirstCountableGroupLeftInvariantMetrization := @theorem_12_2_3 -- 273:32-274:42 UniformSpace.pseudoMetricSpace

theorem p274_l43 [FirstCountableTopology G] :
    ∃ d : G → G → ℝ, IsSemimetric d ∧ RightInvariant d ∧
      ∀ x, (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | d y x < r}) := by
  obtain ⟨m,compatible,left⟩ := theorem_12_2_3 (G := G)
  let d := @dist G m.toDist
  have law := @distSemimetric G m
  refine ⟨fun x y => d x⁻¹ y⁻¹,
    ⟨fun _ _ => law.nonnegative _ _,fun _ _ => law.symmetric _ _,fun _ => law.diagonal _,
      fun _ _ _ => law.triangle _ _ _⟩,?_,fun x => ?_⟩
  · intro a x y
    simpa using left a⁻¹ x⁻¹ y⁻¹
  have same : m.toUniformSpace.toTopologicalSpace = t :=
    (congrArg (fun u : UniformSpace G => u.toTopologicalSpace) compatible).trans theorem_12_1_1.2
  have basis : (𝓝 x⁻¹).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | d y x⁻¹ < r}) := by
    rw [← same]
    exact @Metric.nhds_basis_ball G m x⁻¹
  rw [(Homeomorph.inv G).isInducing.nhds_eq_comap x]
  exact basis.comap Inv.inv
abbrev InvertedRightInvariantMetrization := @p274_l43 -- 274:43-46

theorem example_12_2_5 : PseudoMetrizableSpace G ↔ FirstCountableTopology G := by
  refine ⟨fun _ => inferInstance,fun countable => ?_⟩
  obtain ⟨m,equal,_⟩ := theorem_12_2_3 (G := G)
  exact @Chapter11.p247_l46_a G (LeftStructure G) ⟨m,equal⟩
abbrev SemimetrizableGroupIffFirstCountable := @example_12_2_5 -- 275:52-57

theorem p273_l26 (u : UniformSpace G)
    (side : u = LeftStructure G ∨ u = RightStructure G ∨ u = BilateralStructure G) :
    (Chapter11.CountableUniformBase u ↔ Chapter11.SemimetrizableUniformity u) ∧
    (Chapter11.SemimetrizableUniformity u ↔ PseudoMetrizableSpace G) ∧
    (PseudoMetrizableSpace G ↔ FirstCountableTopology G) := by
  have compatible : u.toTopologicalSpace = t := by
    rcases side with rfl|rfl|rfl
    · rfl
    · rfl
    exact p262_l55
  refine ⟨(Chapter11.p247_l43 u).symm,⟨?_,?_⟩,example_12_2_5⟩
  · intro metric
    rw [← compatible]
    exact @Chapter11.p247_l46_a G u metric
  intro metric
  haveI := (example_12_2_5 (G := G)).mp metric
  apply (Chapter11.p247_l43 u).mpr
  have left : IsCountablyGenerated (𝓤[LeftStructure G]) := by
    change IsCountablyGenerated (comap (fun p : G × G => p.1⁻¹*p.2) (𝓝 1))
    infer_instance
  have right : IsCountablyGenerated (𝓤[RightStructure G]) := by
    change IsCountablyGenerated (comap (fun p : G × G => p.2*p.1⁻¹) (𝓝 1))
    infer_instance
  rcases side with rfl|rfl|rfl
  · exact left
  · exact right
  change IsCountablyGenerated (𝓤[LeftStructure G] ⊓ 𝓤[RightStructure G])
  infer_instance
abbrev GroupCountabilityAndMetrizationEquivalences := @p273_l26 -- 273:24-31
theorem p276_l03 {ι A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A] :
    MetrizableSpace (ι → A) ↔ FirstCountableTopology (ι → A) := by
  refine ⟨fun _ => inferInstance,fun countable => ?_⟩
  haveI := (example_12_2_5 (G := ι → A)).mpr countable
  infer_instance
abbrev DiscreteGroupPowersMetrization := @p276_l03 -- 275:58-276:10

theorem problem_12_3_107 [LocallyCompactSpace G] (pin : IsGδ ({1} : Set G)) :
    MetrizableSpace G := by
  haveI := theorem_12_1_4_regular (G := G)
  obtain ⟨K,compact,near⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  haveI : (𝓝 (1 : G)).IsCountablyGenerated := Chapter05.problem_5_4_201 pin near compact
  haveI : FirstCountableTopology G := ⟨fun x => by rw [← map_mul_left_nhds_one x]; infer_instance⟩
  haveI : T0Space G := theorem_12_1_4_iii.mpr (by
    obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp pin
    apply Subset.antisymm
    · rw [equal]
      exact subset_iInter fun n => iInter₂_subset (U n)
        ((opened n).mem_nhds (mem_iInter.mp (show (1 : G) ∈ ⋂ i, U i by rw [← equal]; exact rfl) n))
    rw [p263_l45]
    exact subset_closure)
  haveI := (example_12_2_5 (G := G)).mpr inferInstance
  infer_instance
abbrev LocallyCompactGroupMetrizationAtSingleton := @problem_12_3_107 -- 286:41-43

end Wilansky.TopologyForAnalysis.Chapter12
