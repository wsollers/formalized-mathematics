import Wilansky.TopologyForAnalysis.Chapter12.GeneralCompletion
import Wilansky.TopologyForAnalysis.Chapter09.AlmostOpen

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace

-- Alternate two lifts: neither individual lift has to control both sided differences.
private theorem translatedImagesMeet {X Y : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [TopologicalSpace Y] [T2Space Y] (f g : X → Y) (regularF : Continuous f)
    (regularG : Continuous g) (openF : Chapter04.AlmostOpen f) (openG : Chapter04.AlmostOpen g)
    (denseG : DenseRange g) (start : X) : ∃ a b, f a = g b := by
  let radius (n : ℕ) := (1/2 : ℝ)^n
  have positive (n : ℕ) : 0 < radius n := by unfold radius; positivity
  let Links (n : ℕ) := {p : X × X // g p.2 ∈ closure (f '' Metric.ball p.1 (radius n))}
  obtain ⟨_,initial,y,rfl⟩ := mem_closure_iff_nhds.mp (denseG (f start)) _
    (openF start _ (Metric.ball_mem_nhds _ (positive 0)))
  have refineLink (n : ℕ) (p : Links n) : ∃ q : Links (n+1),
      dist p.val.1 q.val.1 ≤ radius n ∧ dist p.val.2 q.val.2 ≤ radius n := by
    obtain ⟨_,overlap,x,closeX,rfl⟩ := mem_closure_iff_nhds.mp p.property _
      (openG p.val.2 _ (Metric.ball_mem_nhds _ (positive n)))
    obtain ⟨_,link,z,closeZ,rfl⟩ := mem_closure_iff_nhds.mp overlap _
      (openF x _ (Metric.ball_mem_nhds _ (positive (n+1))))
    exact ⟨⟨(x,z),link⟩,(dist_comm ..).trans_le (Metric.mem_ball.mp closeX).le,
      (dist_comm ..).trans_le (Metric.mem_ball.mp closeZ).le⟩
  let links : ∀ n, Links n := Nat.rec (motive := Links) ⟨(start,y),initial⟩
    (fun n p => (refineLink n p).choose)
  let left (n : ℕ) := (links n).val.1
  let right (n : ℕ) := (links n).val.2
  have firstStep (n : ℕ) : dist (left n) (left (n+1)) ≤ 1 * (1/2 : ℝ)^n := by
    rw [one_mul]
    exact (refineLink n (links n)).choose_spec.1
  have secondStep (n : ℕ) : dist (right n) (right (n+1)) ≤ 1 * (1/2 : ℝ)^n := by
    rw [one_mul]
    exact (refineLink n (links n)).choose_spec.2
  obtain ⟨a,limitA⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) 1 (by norm_num) firstStep)
  obtain ⟨b,limitB⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) 1 (by norm_num) secondStep)
  refine ⟨a,b,?_⟩
  by_contra apart
  obtain ⟨U,V,openedU,openedV,insideA,insideB,disjoint⟩ := t2_separation apart
  obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp ((regularF.tendsto a)
    (openedU.mem_nhds insideA))
  have shrinks : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,close,short,hit⟩ := ((limitA.eventually (Metric.ball_mem_nhds a (half_pos pos))).and
    ((shrinks.eventually (gt_mem_nhds (half_pos pos))).and
      (((regularG.tendsto b).comp limitB).eventually (openedV.mem_nhds insideB)))).exists
  obtain ⟨_,member,z,near,rfl⟩ := mem_closure_iff.mp (links n).property V openedV hit
  apply disjoint_left.mp disjoint _ member
  apply inside
  change dist z (left n) < radius n at near
  change dist (left n) a < ε/2 at close
  change radius n < ε/2 at short
  rw [Metric.mem_ball]
  linarith [dist_triangle z (left n) a]

private theorem denseAlmostOpenSurjective {X H : Type*} [Group X] [PseudoMetricSpace X]
    [CompleteSpace X] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : X →* H) (regular : Continuous f) (almost : Chapter04.AlmostOpen f)
    (dense : DenseRange f) : Function.Surjective f := by
  intro k
  let translate := Homeomorph.mulLeft k
  have shifted : Chapter04.AlmostOpen (translate ∘ f) := by
    intro x U near
    rw [Set.image_comp,← translate.image_closure]
    exact translate.isOpenMap.image_mem_nhds (almost x U near)
  obtain ⟨a,b,equal⟩ := translatedImagesMeet f (translate ∘ f) regular
    (translate.continuous.comp regular) almost shifted
    (translate.surjective.denseRange.comp dense translate.continuous) 1
  change f a = k * f b at equal
  exact ⟨a*b⁻¹,by rw [map_mul,map_inv,equal,mul_inv_cancel_right]⟩

theorem problem_12_3_204 {G : Type*} [Group G] [t : TopologicalSpace G]
    [IsTopologicalGroup G] [FirstCountableTopology G] (N : Subgroup G) [N.Normal]
    (complete : @CompleteSpace G (BilateralStructure G)) :
    @CompleteSpace (G ⧸ N) (BilateralStructure (G ⧸ N)) := by
  obtain ⟨m,compatible,bilateral⟩ := p273_l33 (G := G)
  subst t
  haveI : @CompleteSpace G m.toUniformSpace := by
    rw [example_12_1_8 bilateral]
    exact complete
  let q := QuotientGroup.mk' N
  have quotient : IsQuotientMap q := QuotientGroup.isQuotientMap_mk N
  let separated : G ⧸ N →* SeparationQuotient (G ⧸ N) := SeparationQuotient.mkMonoidHom
  obtain ⟨H,groupH,topologyH,lawH,inclusion,hausdorff,completeH,embedding,dense⟩ :=
    theorem_12_2_4 (G := SeparationQuotient (G ⧸ N))
  let e := inclusion.comp separated
  have induced : IsInducing e := embedding.isInducing.comp SeparationQuotient.isInducing_mk
  have full : DenseRange e :=
    dense.comp SeparationQuotient.surjective_mk.denseRange embedding.continuous
  have lift : IsDenseInducing e := ⟨induced,full⟩
  have almost : Chapter04.AlmostOpen (e.comp q) := by
    intro x U near
    change closure ((e ∘ q) '' U) ∈ 𝓝 (e (q x))
    rw [Set.image_comp]
    exact lift.closure_image_mem_nhds ((theorem_12_3_3_a quotient).image_mem_nhds near)
  have covers := denseAlmostOpenSurjective (e.comp q)
    (induced.continuous.comp quotient.continuous) almost
    (full.comp quotient.surjective.denseRange induced.continuous)
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨x,equal⟩ := covers y
    exact ⟨q x,equal⟩
  have uniform : @IsUniformInducing (G ⧸ N) H
      (BilateralStructure (G ⧸ N)) (BilateralStructure H) e :=
    isUniformInducing_iff_uniformSpace.mpr (p276_l30 (f := e) induced)
  exact (uniform.completeSpace_congr onto).mpr completeH
abbrev BilateralCompletenessDescendsToNormalQuotients := @problem_12_3_204 -- 287:9

end Wilansky.TopologyForAnalysis.Chapter12
