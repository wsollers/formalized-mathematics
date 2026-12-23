import Wilansky.TopologyForAnalysis.Chapter05.Connectedness
import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology Metric Filter

private theorem sameCompactness {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (change : X ≃ₜ Y) (compact : CompactSpace X) : CompactSpace Y := by
  rw [← isCompact_univ_iff,← change.range_coe]
  exact isCompact_range change.continuous

abbrev UnitSphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1

def puncturedSphereChart {n : ℕ} (pole : UnitSphere n) :
    ({pole}ᶜ : Set ↥(UnitSphere n)) ≃ₜ EuclideanSpace ℝ (Fin n) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let chart := stereographic' n pole
  exact (Homeomorph.setCongr (stereographic'_source (n := n) pole).symm).trans
    (chart.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := n) pole)).trans (Homeomorph.Set.univ _)))

theorem problem_5_2_105 (point : UnitSphere 2) :
    ∃ U : Set ↥(UnitSphere 2), IsOpen U ∧ point ∈ U ∧ Homeomorphic U Plane :=
  ⟨{-point}ᶜ,isOpen_compl_singleton,ne_neg_of_mem_unit_sphere ℝ point,⟨puncturedSphereChart (-point)⟩⟩
abbrev SphereHasPlaneNeighborhoods := problem_5_2_105

theorem problem_5_2_4_a : ¬ Homeomorphic (Ico (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  rintro ⟨change⟩
  exact zero_lt_one.not_ge (isCompact_Ico_iff.1
    (isCompact_iff_compactSpace.2 (sameCompactness change.symm
      (isCompact_iff_compactSpace.1 isCompact_Icc))))
abbrev HalfOpenNotClosedSegment := problem_5_2_4_a

theorem problem_5_2_4_b : ¬ Homeomorphic (Ico (0 : ℝ) 1) (UnitSphere 1) := by
  rintro ⟨change⟩
  exact zero_lt_one.not_ge (isCompact_Ico_iff.1
    (isCompact_iff_compactSpace.2 (sameCompactness change.symm
      (isCompact_iff_compactSpace.1 (isCompact_sphere _ _)))))
abbrev HalfOpenNotCircle := problem_5_2_4_b

private theorem middleCuts {S : Set ℝ} {a b c : S} (left : a < b) (right : b < c) :
    ¬ IsPreconnected ({b}ᶜ : Set S) := by
  intro connected
  have member := connected.ordConnected.out
    (show a ∈ ({b}ᶜ : Set S) from left.ne) (show c ∈ ({b}ᶜ : Set S) from right.ne')
    (show b ∈ Icc a c from ⟨left.le,right.le⟩)
  exact member rfl

private theorem transferPuncture {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (change : X ≃ₜ Y) (x : X) (connected : IsPreconnected ({change x}ᶜ : Set Y)) :
    IsPreconnected ({x}ᶜ : Set X) := by
  rw [← change.isPreconnected_image,change.image_compl,image_singleton]
  exact connected

theorem problem_5_2_4_c : ¬ Homeomorphic (Icc (0 : ℝ) 1) (UnitSphere 1) := by
  rintro ⟨change⟩
  let midpoint : Icc (0 : ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  have cuts := middleCuts (S := Icc (0 : ℝ) 1) (b := midpoint) (a := ⟨0,le_rfl,zero_le_one⟩)
    (c := ⟨1,zero_le_one,le_rfl⟩) (by change (0:ℝ) < 1/2; norm_num)
    (by change (1:ℝ)/2 < 1; norm_num)
  apply cuts
  apply transferPuncture change
  let chart := puncturedSphereChart (change midpoint)
  exact isPreconnected_iff_preconnectedSpace.2
    (chart.symm.surjective.denseRange.preconnectedSpace chart.symm.continuous)
abbrev ClosedSegmentNotCircle := problem_5_2_4_c

theorem example_5_2_10_a :
    ¬ Homeomorphic (Icc (0 : ℝ) 1) ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) := by
  rintro ⟨change⟩
  letI := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
  have connected : IsPreconnected (Icc (0 : ℝ) 1 ∪ Icc 2 3) := isPreconnected_iff_preconnectedSpace.2
    (change.surjective.denseRange.preconnectedSpace change.continuous)
  have middle := connected.ordConnected.out
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 ∪ Icc 2 3 by norm_num)
    (show (3:ℝ) ∈ Icc (0:ℝ) 1 ∪ Icc 2 3 by norm_num)
    (show (3:ℝ)/2 ∈ Icc (0:ℝ) 3 by norm_num)
  norm_num at middle
abbrev SegmentNotPairOfSegments := example_5_2_10_a

theorem example_5_2_10_b :
    ¬ Homeomorphic ↥(Ioo (0 : ℝ) 1 ∪ Ioo 2 3) ↥(Ioo (0 : ℝ) 1 ∪ Ico 2 3) := by
  rintro ⟨change⟩
  let target := Ioo (0 : ℝ) 1 ∪ Ico 2 3
  obtain ⟨x,equal⟩ := change.surjective ⟨2,by norm_num⟩
  let source := Ioo (0 : ℝ) 1 ∪ Ioo 2 3
  have openSource : IsOpen source := isOpen_Ioo.union isOpen_Ioo
  obtain ⟨a,b,inside,subset⟩ := mem_nhds_iff_exists_Ioo_subset.1 (openSource.mem_nhds x.property)
  let map : Ioo a b → ℝ := fun z => (change ⟨z,subset z.property⟩).val
  have regular : Continuous map := by unfold map; fun_prop
  have distinct : Function.Injective map := by
    intro u v same
    apply Set.inclusion_injective subset
    apply change.injective
    exact Subtype.ext same
  let coordinate := convexChart (convex_Ioo a b) isOpen_Ioo ⟨x.val,inside⟩
  let curve := map ∘ coordinate
  obtain ⟨t,hit⟩ := coordinate.surjective ⟨x.val,inside⟩
  have value : curve t = 2 := by
    rw [show curve = map ∘ coordinate from rfl,Function.comp_apply,hit]
    exact congrArg Subtype.val equal
  have continuousCurve := regular.comp coordinate.continuous
  have lower : ∃ s, curve s < 2 := by
    rw [← value]
    rcases continuousCurve.strictMono_of_inj (distinct.comp coordinate.injective) with inc | dec
    · exact ⟨t-1,inc (by linarith)⟩
    · exact ⟨t+1,dec (by linarith)⟩
  obtain ⟨s,below⟩ := lower
  have rangeInside : range curve ⊆ target := by rintro _ ⟨r,rfl⟩; exact (change _).property
  have first := rangeInside (mem_range_self s)
  have small : curve s < 1 := first.elim (fun h => h.2) (fun h => (below.not_ge h.1).elim)
  have gap := rangeInside ((isPreconnected_range continuousCurve).ordConnected.out
    (mem_range_self s) (mem_range_self t) (show 1 ∈ Icc (curve s) (curve t) from
      ⟨small.le,by rw [value]; norm_num⟩))
  norm_num [target] at gap
abbrev TwoOpenPiecesCannotAcquireEndpoint := example_5_2_10_b

theorem problem_5_2_7_b {S T : Set ℝ} (first : IsPreconnected S) (second : IsPreconnected T) :
    IsPreconnected (S ∩ T) :=
  isPreconnected_iff_ordConnected.2 ⟨fun _ left _ right =>
    subset_inter (first.ordConnected.out left.1 right.1)
      (second.ordConnected.out left.2 right.2)⟩
abbrev IntersectionsOnLineStayConnected := @problem_5_2_7_b

private def wall (x : ℝ) : Set (ℝ × ℝ) := {x} ×ˢ univ
private def bridge (height : Set ℝ) : Set (ℝ × ℝ) := (univ ×ˢ height) ∪ wall 0 ∪ wall 1
private theorem bridgeConnected {height : Set ℝ} (connected : IsPreconnected height)
    {y : ℝ} (inside : y ∈ height) : IsPreconnected (bridge height) := by
  have strip : IsPreconnected ((univ : Set ℝ) ×ˢ height) := isPreconnected_univ.prod connected
  have vertical (x : ℝ) : IsPreconnected (wall x) := isPreconnected_singleton.prod isPreconnected_univ
  have onStrip (x : ℝ) : (x,y) ∈ (univ : Set ℝ) ×ˢ height := ⟨trivial,inside⟩
  have onWall (x : ℝ) : (x,y) ∈ wall x := ⟨rfl,trivial⟩
  exact (strip.union (0,y) (onStrip 0) (onWall 0) (vertical 0)).union
    (1,y) (Or.inl (onStrip 1)) (onWall 1) (vertical 1)

private theorem splitWalls {S : Set (ℝ × ℝ)} (left : (0,0) ∈ S) (right : (1,0) ∈ S)
    (gap : ∀ z ∈ S, z.1 ≠ 1/2) : ¬ IsPreconnected S := by
  intro connected
  obtain ⟨z,member,equal⟩ := (connected.image Prod.fst continuous_fst.continuousOn).ordConnected.out
    (mem_image_of_mem _ left) (mem_image_of_mem _ right)
    (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by norm_num)
  exact gap z member equal

theorem problem_5_2_7_a : ∃ S T : Set (ℝ × ℝ), IsPreconnected S ∧ IsPreconnected T ∧
    ¬ IsPreconnected (S ∩ T) := by
  refine ⟨bridge {0},bridge {1},bridgeConnected isPreconnected_singleton (y := 0) rfl,
    bridgeConnected isPreconnected_singleton (y := 1) rfl,splitWalls
      (by simp [bridge,wall]) (by simp [bridge,wall]) ?_⟩
  rintro ⟨x,y⟩ member (equal : x = 1/2)
  norm_num [bridge,wall,equal] at member
  exact zero_ne_one (member.1.symm.trans member.2)
abbrev IntersectTwoBridgedWalls := problem_5_2_7_a

theorem problem_5_2_203 : ∃ sets : ℕ → Set (ℝ × ℝ), Antitone sets ∧
    (∀ n, IsPreconnected (sets n)) ∧ ¬ IsPreconnected (⋂ n, sets n) := by
  refine ⟨fun n => bridge (Ici n),?_,fun n => bridgeConnected isPreconnected_Ici
    (y := n) (mem_Ici.mpr le_rfl),splitWalls (by simp [bridge,wall]) (by simp [bridge,wall]) ?_⟩
  · intro n m ordered
    exact union_subset_union (union_subset_union
      (prod_mono Subset.rfl (Ici_subset_Ici.2 (Nat.cast_le.2 ordered))) Subset.rfl) Subset.rfl
  · rintro ⟨x,y⟩ all (equal : x = 1/2)
    obtain ⟨n,above⟩ := exists_nat_gt y
    have member := mem_iInter.1 all n
    norm_num [bridge,wall,equal] at member
    exact above.not_ge member
abbrev AscendingBridgeLeavesDisconnectedIntersection := problem_5_2_203

theorem problem_5_2_201 {S : Set Plane} (convex : Convex ℝ S) : IsPreconnected S :=
  convex.isPreconnected
abbrev PlanarConvexSetsConnected := @problem_5_2_201

theorem problem_5_2_204 {S : Set Plane} (countable : S.Countable) : IsPreconnected Sᶜ :=
  (countable.isConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane,finrank_euclideanSpace_fin]))).2
abbrev CountablyPuncturedPlaneConnected := @problem_5_2_204

theorem p094_l19 (point : Plane) : IsPreconnected ({point}ᶜ : Set Plane) :=
  problem_5_2_204 (countable_singleton _)
abbrev PuncturedPlaneConnected := p094_l19

theorem problem_5_2_8 : ¬ Homeomorphic ℝ Plane := by
  rintro ⟨change⟩
  have connected := transferPuncture change 0 (p094_l19 _)
  have impossible := connected.ordConnected.out
    (show (-1:ℝ) ∈ ({0}ᶜ : Set ℝ) by simp) (show (1:ℝ) ∈ ({0}ᶜ : Set ℝ) by simp)
    (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  exact impossible rfl
abbrev LineNotPlane := problem_5_2_8

theorem p095_l08 : ∃ L : Set (ℝ × ℝ), Homeomorphic ℝ L ∧ ¬ IsPreconnected Lᶜ := by
  let horizontal (x : ℝ) : ℝ × ℝ := (x,0)
  have embeds : IsEmbedding horizontal := isEmbedding_prodMkLeft _
  refine ⟨range horizontal,⟨embeds.toHomeomorph⟩,fun connected => ?_⟩
  have outside {y : ℝ} (different : y ≠ 0) : (0,y) ∈ (range horizontal)ᶜ := by
    rintro ⟨x,equal⟩
    exact different (congrArg Prod.snd equal).symm
  have middle := (connected.image Prod.snd continuous_snd.continuousOn).ordConnected.out
    (mem_image_of_mem _ (outside (show (-1:ℝ) ≠ 0 by norm_num)))
    (mem_image_of_mem _ (outside one_ne_zero)) (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)
  obtain ⟨⟨x,y⟩,absent,zero⟩ := middle
  exact absent ⟨x,Prod.ext rfl zero.symm⟩
abbrev RemovingAnEmbeddedLineDisconnectsThePlane := p095_l08

open scoped ENNReal
open lp
theorem problem_5_2_207 (X : Type*) [MetricSpace X] :
    PreconnectedSpace ℓ^∞(X, ℝ) ∧ ∃ map : X → ℓ^∞(X, ℝ), Isometry map := by
  refine ⟨inferInstance,?_⟩
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨fun _ => 0, Isometry.of_dist_eq fun x _ => isEmptyElim x⟩
  | inr inhabited =>
    let base := inhabited.some
    let map (x : X) : ℓ^∞(X, ℝ) :=
      ⟨fun y => dist x y - dist base y, by
        apply memℓp_infty
        exact ⟨dist x base,by rintro _ ⟨y,rfl⟩; exact abs_dist_sub_le _ _ _⟩⟩
    refine ⟨map,Isometry.of_dist_eq fun x y => ?_⟩
    rw [dist_eq_norm]
    apply le_antisymm
    · apply lp.norm_le_of_forall_le dist_nonneg
      intro z
      change |(dist x z - dist base z) - (dist y z - dist base z)| ≤ _
      rw [sub_sub_sub_cancel_right]; exact abs_dist_sub_le _ _ _
    · have lower := lp.norm_apply_le_norm ENNReal.top_ne_zero (map x - map y) y
      change |(dist x y - dist base y) - (dist y y - dist base y)| ≤ _ at lower
      simpa [sub_sub_sub_cancel_right,abs_of_nonneg dist_nonneg] using lower
abbrev IsometricEmbeddingInConnectedFunctionSpace := problem_5_2_207

end Wilansky.TopologyForAnalysis.Chapter05
