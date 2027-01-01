import Kinsey.TopologyOfSurfaces.Chapter08.SubdivisionMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Set Chapter07 Frame
open scoped Classical
noncomputable section

abbrev Label := Fin 7
abbrev Mask := Finset Label

def figure_8_3 : List Mask :=
  [{0},{1},{2},{3},{4},{5},{6},{0,1},{0,2},{0,3},{0,4},{0,5},
    {1,2},{2,3},{3,4},{4,5},{5,6},{0,1,2},{0,2,3},{0,3,4}]
abbrev SevenVertexStrata := figure_8_3

def incident (s : Mask) : List Mask := figure_8_3.filter fun t => decide (s ⊆ t)

theorem p181_l09 {X : Type} (K : Supports Label X)
    (h : ∀ x, ∃ t ∈ figure_8_3, K.face x = ↑t) (s : Mask) :
    (⋂ i ∈ (s : Set Label), Star K i) =
      {x | ∃ t ∈ incident s, K.face x = ↑t} := by
  ext x
  simp only [mem_iInter,Star,definition_8_7,mem_setOf_eq,incident,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro hx
    obtain ⟨t,ht,he⟩ := h x
    rw [he] at hx
    exact ⟨t,⟨ht,fun _ hv => hx _ hv⟩,he⟩
  · rintro ⟨t,⟨_,ht⟩,he⟩ i hi
    rw [he]; exact ht hi
abbrev ReadStarIntersectionsByMasks := @p181_l09

theorem exercise_8_5_1_0 : incident {0} =
    [{0},{0,1},{0,2},{0,3},{0,4},{0,5},{0,1,2},{0,2,3},{0,3,4}] := by decide
abbrev CentralStar := exercise_8_5_1_0
theorem exercise_8_5_1_1 : incident {1} = [{1},{0,1},{1,2},{0,1,2}] := by decide
abbrev FirstStar := exercise_8_5_1_1
theorem exercise_8_5_1_2 : incident {2} =
    [{2},{0,2},{1,2},{2,3},{0,1,2},{0,2,3}] := by decide
abbrev SecondStar := exercise_8_5_1_2
theorem exercise_8_5_1_3 : incident {3} =
    [{3},{0,3},{2,3},{3,4},{0,2,3},{0,3,4}] := by decide
abbrev ThirdStar := exercise_8_5_1_3
theorem exercise_8_5_1_4 : incident {4} =
    [{4},{0,4},{3,4},{4,5},{0,3,4}] := by decide
abbrev FourthStar := exercise_8_5_1_4
theorem exercise_8_5_1_5 : incident {5} = [{5},{0,5},{4,5},{5,6}] := by decide
abbrev FifthStar := exercise_8_5_1_5
theorem exercise_8_5_1_6 : incident {6} = [{6},{5,6}] := by decide
abbrev TerminalStar := exercise_8_5_1_6
theorem exercise_8_5_2 : incident {1,2,3} = [] := by decide
abbrev EmptyTripleIntersection := exercise_8_5_2
theorem exercise_8_5_3 : incident {4,5} = [{4,5}] := by decide
abbrev OneOpenEdge := exercise_8_5_3
theorem exercise_8_5_4 {X : Type} (K : Supports Label X) : (⋃ i, Star K i) = univ :=
  starsCover _
abbrev SevenStarsCover := @exercise_8_5_4

/-- If `f` varies by at most `δ` on a simplex and differs from the affine
map `g` by at most `ε` at its vertices, it stays within `δ + ε` of `g`. -/
theorem p181_l24 {V X A : Type} [Fintype V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f g : X → A) (v : V → X) (t : X → V → ℝ) {δ ε : ℝ}
    (nonneg : ∀ x i, 0 ≤ t x i) (total : ∀ x, ∑ i, t x i = 1)
    (affine : ∀ x, g x = ∑ i, t x i • g (v i))
    (small : ∀ x i, ‖f x - f (v i)‖ ≤ δ) (close : ∀ i, ‖f (v i) - g (v i)‖ ≤ ε) (x : X) :
    ‖f x - g x‖ ≤ δ + ε := by
  have h := (convex_closedBall (f x) (δ+ε)).sum_mem (t := Finset.univ)
    (fun i _ => nonneg x i) (total x) (z := fun i => g (v i)) fun i _ => by
      rw [mem_closedBall_iff_norm']
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f (v i)) _).trans
        (add_le_add (small x i) (close i))
  rw [← affine,mem_closedBall_iff_norm'] at h
  exact h
abbrev CloseAtVerticesOfSmallSimplex := @p181_l24

theorem p181_l24_local :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ f 0 = g 0 ∧ f 1 = g 1 ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ g '' (Icc 0 1) = {0} ∧ f (1/2) = 1 := by
  refine ⟨fun t => 4*t*(1-t),fun _ => 0,by fun_prop,continuous_const,by norm_num,
    by norm_num,?_,?_,by norm_num⟩
  · rintro t ⟨a,b⟩
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr b),by nlinarith [sq_nonneg (2*t-1)]⟩
  · ext y
    simp [eq_comm]
abbrev AgreementOnEndsInsufficient := p181_l24_local

theorem figure_8_4 :
    ∃ f : ℝ → ℝ, Continuous f ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      f '' Icc 0 1 ≠ ({0} : Set ℝ) ∧ f '' Icc 0 1 ≠ {1} ∧ f '' Icc 0 1 ≠ Icc 0 1 := by
  refine ⟨fun t => t/2,by fun_prop,?_,?_,?_,?_⟩
  · rintro t ⟨a,b⟩
    constructor <;> linarith
  · intro e
    have h := mem_image_of_mem (fun t : ℝ => t/2) (right_mem_Icc.mpr zero_le_one)
    rw [e] at h
    norm_num at h
  · intro e
    have h := mem_image_of_mem (fun t : ℝ => t/2) (left_mem_Icc.mpr zero_le_one)
    rw [e] at h
    norm_num at h
  · intro e
    obtain ⟨t,⟨_,b⟩,h⟩ := (show (1 : ℝ) ∈ (fun t : ℝ => t/2) '' Icc 0 1 by
      rw [e]; exact right_mem_Icc.mpr zero_le_one)
    linarith
abbrev ContinuousImageNeedNotBeACell := figure_8_4

abbrev Rim := {a : Fin 3 → ℝ // (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ ∃ i, a i = 0}

def triangleRim : Frame Rim where
  V := Fin 3
  w := Subtype.val
  inj := Subtype.val_injective
  cont i := (continuous_apply i).comp continuous_subtype_val
  nn x := x.property.1
  total x := x.property.2.1
  used i := by
    refine ⟨⟨fun j => if j = i then 1 else 0,by intro j; by_cases h : j = i <;> simp [h],
      by simp,?_⟩,by simp⟩
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,if_neg hj⟩
  fill := by
    intro x a h e sub
    obtain ⟨i,hi⟩ := x.property.2.2
    exact ⟨⟨a,h,e,i,le_antisymm (le_of_not_gt fun hp => (sub i hp).ne hi.symm) (h i)⟩,rfl⟩

lemma oldAtNew {X : Type} [TopologicalSpace X] {K : Frame X} (s : K.Tile) :
    K.active (K.sd.support.vertex s) = s.val := by
  let y := K.sd.support.vertex s
  have hy : K.sd.active y = {s} := (K.sd.singleton s).choose_spec
  have activeAtVertex : s ∈ K.sd.active y := by
    rw [hy]
    exact Finset.mem_singleton_self s
  refine Finset.Subset.antisymm ?_ (oldFace (K := K) (x := y) (s := s) activeAtVertex)
  intro j hj
  obtain ⟨r,hr,he,hc⟩ := reaches ((K.mem_active _ _).mp hj)
  have hr' : r ∈ K.sd.active y := (in_sd _ _).mpr ((gap_pos _ _).mpr (by rwa [he]))
  have e := Finset.mem_singleton.mp (hy ▸ hr')
  exact e ▸ (hr j).mpr le_rfl

def midTile (i j : Fin 3) (h : i ≠ j) : triangleRim.Tile := by
  let endpoints : Finset (Fin 3) := {i,j}
  refine ⟨endpoints,?_⟩
  let a := fun v => if v ∈ endpoints then (1/2 : ℝ) else 0
  have hn : ∃ v : Fin 3, v ≠ i ∧ v ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨v,hv,hw⟩ := hn
  let x : Rim := ⟨a,by intro k; unfold a; split <;> norm_num,
    by unfold a; rw [mass]; norm_num [endpoints,h],v,by simp [a,endpoints,hv,hw]⟩
  have positiveAt (k : Fin 3) : 0 < a k ↔ k ∈ endpoints := by
    by_cases hk : k ∈ endpoints <;> norm_num [a,hk]
  exact ⟨x,Finset.ext fun k => (triangleRim.mem_active x k).trans (positiveAt k)⟩

private lemma weightAtNew {X : Type} [TopologicalSpace X] {K : Frame X}
    (s : K.Tile) (k : K.V) :
    K.w (K.sd.support.vertex s) k = if k ∈ s.val then 1 / (s.val.card : ℝ) else 0 := by
  let x := K.sd.support.vertex s
  have he : K.sd.active x = {s} := (K.sd.singleton s).choose_spec
  change K.w x k = _
  rw [← recover x k,Finset.sum_eq_single_of_mem s (Finset.mem_univ _) _]
  · have atVertex : K.weights x s = 1 := (K.sd.delta he s).trans (if_pos rfl)
    rw [share,atVertex]
  · intro r _ hr
    have offVertex : K.weights x r = 0 := (K.sd.delta he r).trans (if_neg hr)
    simp [share,offVertex]

theorem figure_8_6 (i j : Fin 3) (h : i ≠ j) (k : Fin 3) :
    (triangleRim.sd.support.vertex (midTile i j h)).val k =
      if k = i ∨ k = j then 1/2 else 0 := by
  let s := midTile i j h
  have size : s.val.card = 2 := by
    change ({i,j} : Finset (Fin 3)).card = 2
    simp [h]
  have member : k ∈ s.val ↔ k = i ∨ k = j := by
    change k ∈ ({i,j} : Finset (Fin 3)) ↔ _
    simp
  refine (weightAtNew (K := triangleRim) s k).trans ?_
  split
  next onEdge => rw [if_pos (member.mp onEdge),size] <;> norm_num
  next offEdge => rw [if_neg (mt member.mpr offEdge)]
abbrev HexagonBendsAtAllMidpoints := figure_8_6

theorem p183_l03 (i : Fin 3) :
    Star triangleRim.support i =
      ⋃ s : triangleRim.Tile, ⋃ (_ : i ∈ s.val), Star triangleRim.sd.support s := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨s,hs,he,hc⟩ := reaches ((triangleRim.mem_active x i).mp hx)
    exact ⟨s,(hs i).mpr le_rfl,(in_sd s x).mpr ((gap_pos _ _).mpr (by rwa [he]))⟩
  · rintro ⟨s,hs,hx⟩
    exact oldFace (K := triangleRim) (x := x) (s := s) hx hs
abbrev OriginalStarReachesBeyondFirstHalf := p183_l03

theorem p183_l06 :
    ¬ ∃ g, Approximates triangleRim.support triangleRim.sd.support id g := by
  rintro ⟨g,p⟩
  have forced (s : triangleRim.Tile) (hs : (0 : Fin 3) ∈ s.val) : g (0 : Fin 3) = s := by
    have h : g (0 : Fin 3) ∈ triangleRim.sd.support.face (triangleRim.sd.support.vertex s) :=
      p.2.2 (0 : Fin 3) ⟨_,show (0 : Fin 3) ∈ triangleRim.active (triangleRim.sd.support.vertex s) by
        rwa [oldAtNew],rfl⟩
    rwa [triangleRim.sd.support.point,mem_singleton_iff] at h
  have edgeMember : (0 : Fin 3) ∈ ({0,1} : Finset (Fin 3)) := by decide
  have e := (forced (triangleRim.seed (0 : Fin 3)) (Finset.mem_singleton_self (0 : Fin 3))).symm.trans
    (forced (midTile 0 1 (by decide)) edgeMember)
  have sameVertices := congrArg Subtype.val e
  exact (by decide : ({0} : Finset (Fin 3)) ≠ {0,1}) sameVertices
abbrev NoCoarseHexagonApproximation := p183_l06

theorem p183_l03_not_simplicial :
    Continuous (id : Rim → Rim) ∧
    ¬ ∃ g, p157_l14 triangleRim.support triangleRim.sd.support id g := by
  refine ⟨continuous_id,?_⟩
  rintro ⟨g,h⟩
  apply p183_l06
  refine ⟨g,p184_l22 continuous_id ?_⟩
  rintro v _ ⟨x,hx,rfl⟩
  change g v ∈ triangleRim.sd.support.face (id x)
  rw [(p157_l15 _ _ h).1]
  exact mem_image_of_mem g hx
abbrev BendingIsNotSimplicial := p183_l03_not_simplicial

theorem exercise_8_6 :
    Approximates triangleRim.sd.support triangleRim.sd.support id id ∧
    p157_l14 triangleRim.sd.support triangleRim.sd.support id id := by
  exact ⟨p184_l22 continuous_id (by intro i; simp),continuous_id,fun x => by simp⟩
abbrev MidpointSubdivisionGivesExactMap := exercise_8_6

theorem figure_8_11 :
    ({0,1} ∪ {1,2} : Finset (Fin 4)) = {0,1,2} ∧
    ({0,1} ∪ {2,3} : Finset (Fin 4)) = Finset.univ := by decide
abbrev TwoPossibleEdgeCarriers := figure_8_11

theorem figure_8_12 :
    ({0,1,2} ∪ {0,1,3} : Finset (Fin 4)) = Finset.univ ∧
    ({0,1,2} ∩ {0,1,3} : Finset (Fin 4)) = {0,1} := by decide
abbrev TriangleImagesShareAnEdge := figure_8_12

end
end Kinsey.TopologyOfSurfaces.Chapter08
