import Lebl.BasicAnalysis1.Chapter07.Topology
import Lebl.BasicAnalysis1.Chapter01.Intervals
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Chapter01
open scoped Topology
variable {X : Type*} [MetricSpace X] {S : Set X}

theorem definition_7_2_13 (S : Set X) : IsConnected S ↔ S.Nonempty ∧
    ∀ V : Set S, IsClopen V → V = ∅ ∨ V = univ := by
  rw [isConnected_iff_connectedSpace,connectedSpace_iff_clopen]
  simp [Set.nonempty_coe_sort, Set.Nonempty]
abbrev ConnectedByClopens := @definition_7_2_13 -- 268:9-14 A nonempty subspace is connected when its only clopens are trivial.

def p268_l11 (S : Set X) := S.Nonempty ∧ ¬IsConnected S
abbrev DisconnectedSet := @p268_l11 -- 268:11-14 A disconnected set must be nonempty as well as not connected.

theorem p268_l12 (X : Type*) [MetricSpace X] :
    ¬IsConnected (∅ : Set X) ∧ ¬p268_l11 (∅ : Set X) :=
  ⟨fun h => not_nonempty_empty h.1,fun h => not_nonempty_empty h.1⟩
abbrev EmptyNeitherConnectedNorDisconnected := p268_l12 -- 268:9-14 Both classifications exclude the empty space.

theorem p268_l44 : (∀ U : Set Empty, U = ∅) ∧
    (S.Nonempty → ((∅ : Set S) ≠ univ ∧ IsClopen (∅ : Set S) ∧ IsClopen (univ : Set S))) ∧
    (p268_l11 S ↔ S.Nonempty ∧ ∃ V : Set S, IsClopen V ∧ V ≠ ∅ ∧ V ≠ univ) := by
  refine ⟨fun U => by ext x; exact Empty.elim x,fun h => ?_,?_⟩
  · letI := h.to_subtype
    exact ⟨empty_ne_univ,isClopen_empty,isClopen_univ⟩
  · simp only [p268_l11,definition_7_2_13]
    by_cases e : S.Nonempty <;> simp [e,not_or]
abbrev ClopenCounts := @p268_l44 -- 268:44-47 Empty spaces have one clopen, connected spaces two, disconnected spaces a further one.

theorem p268_l45 : ¬Nat.Prime 1 ∧ ¬∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a*b = 1 := by
  refine ⟨by norm_num,?_⟩
  rintro ⟨a,b,h,k,e⟩
  nlinarith
abbrev OneNeitherPrimeNorComposite := p268_l45 -- 268:45-46 One has neither primality nor a factorization into larger positive integers.

theorem proposition_7_2_14 (h : S.Nonempty) : p268_l11 S ↔
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∩ V ∩ S = ∅ ∧
      (U ∩ S).Nonempty ∧ (V ∩ S).Nonempty ∧ S = (U ∩ S) ∪ (V ∩ S) := by
  simp only [p268_l11,IsConnected,h,true_and,IsPreconnected]
  push Not
  constructor
  · rintro ⟨u,v,a,b,c,i,j,k⟩
    exact ⟨u,v,a,b,by rw [inter_comm]; exact k,
      by rwa [inter_comm],by rwa [inter_comm],by grind⟩
  · rintro ⟨u,v,a,b,c,i,j,k⟩
    exact ⟨u,v,a,b,by grind,by rwa [inter_comm],by rwa [inter_comm],
      by rw [inter_comm,c]⟩
abbrev OpenSeparation := @proposition_7_2_14 -- 268:15-38 Ambient opens need only be disjoint on the subset they separate.

theorem p268_l15 [Nonempty X] : p268_l11 (univ : Set X) ↔
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∩ V = ∅ ∧
      U.Nonempty ∧ V.Nonempty ∧ univ = U ∪ V := by
  simpa only [inter_univ] using
    (proposition_7_2_14 (univ_nonempty (α := X)))
abbrev DisjointOpenPartition := @p268_l15 -- 268:15-17 For the whole space the two separating open sets must be disjoint.

theorem p268_l30 : ∃ U V S : Set ℝ, IsOpen U ∧ IsOpen V ∧ (U ∩ V).Nonempty ∧
    U ∩ V ∩ S = ∅ ∧ (U ∩ S).Nonempty ∧ (V ∩ S).Nonempty ∧ S = (U ∩ S) ∪ (V ∩ S) := by
  refine ⟨Iio 1,Ioi 0,{0,1},isOpen_Iio,isOpen_Ioi,⟨1/2,by norm_num⟩,?_,
    ⟨0,by simp⟩,⟨1,by simp⟩,?_⟩ <;> ext x <;> simp <;> grind
abbrev OverlapBeyondTheSeparatedSet := p268_l30 -- 268:26-30 Two open rays overlap away from the pair they separate.

theorem example_7_2_15 {s : Set ℝ} {x y z : ℝ} (a : x ∈ s) (b : y ∈ s)
    (l : x < z) (u : z < y) (k : z ∉ s) : p268_l11 s := by
  refine (proposition_7_2_14 ⟨x,a⟩).2 ⟨Iio z,Ioi z,isOpen_Iio,isOpen_Ioi,
    ?_,⟨x,l,a⟩,⟨y,u,b⟩,?_⟩ <;> ext w <;> simp <;> grind
abbrev MissingIntermediatePoint := @example_7_2_15 -- 268:39-43 A missing intermediate real gives a separation by rays.

theorem proposition_7_2_16 {s : Set ℝ} (h : s.Nonempty) :
    IsConnected s ↔ BookInterval s ∨ ∃ x, s = {x} := by
  rw [proposition_1_4_1,IsConnected,isPreconnected_iff_ordConnected,and_iff_right h]
  constructor
  · intro c
    rcases s.subsingleton_or_nontrivial with t|t
    · exact .inr ⟨h.choose,(subsingleton_iff_singleton h.choose_spec).1 t⟩
    · exact .inl ⟨t,fun _ a _ b _ l u => c.out a b ⟨l.le,u.le⟩⟩
  · rintro (⟨_,m⟩|⟨x,rfl⟩)
    · constructor; intro a ha b hb x hx
      rcases hx.1.eq_or_lt with rfl|l
      · exact ha
      rcases hx.2.eq_or_lt with rfl|u
      · exact hb
      exact m a ha b hb x l u
    · exact ordConnected_singleton
abbrev RealConnectedSets := @proposition_7_2_16 -- 269:3-33 Nonempty connected real sets are exactly book intervals and singletons.

theorem p269_l17 {x y : ℝ} (xy : x < y) {U V : Set ℝ} (u : IsOpen U) (v : IsOpen V)
    (a : x ∈ U) (b : y ∈ V) (cover : Icc x y ⊆ U ∪ V) :
    let z := sInf (V ∩ Icc x y)
    z ∈ U ∧ ∀ δ > 0, ball z δ ⊆ U → ∃ w ∈ U ∩ V ∩ Icc x y, z ≤ w ∧ w < z+δ := by
  intro z
  have ne : (V ∩ Icc x y).Nonempty := ⟨y,b,xy.le,le_rfl⟩
  have lo : x ≤ z := le_csInf ne (fun _ h => h.2.1)
  have bound : BddBelow (V ∩ Icc x y) := ⟨x,fun _ h => h.2.1⟩
  have hi : z ≤ y := csInf_le bound ⟨b,xy.le,le_rfl⟩
  refine ⟨?_,fun δ p k => ?_⟩
  · rcases lo.eq_or_lt with e|e
    · exact e ▸ a
    rcases cover ⟨lo,hi⟩ with i|i
    · exact i
    obtain ⟨r,p,k⟩ := Metric.isOpen_iff.mp v z i
    obtain ⟨w,l,h⟩ := exists_between (max_lt e (show z-r < z by linarith))
    have t := max_lt_iff.mp l
    have m : w ∈ V := k (by rw [(example_7_2_2 ..).1]; exact ⟨t.2,by linarith⟩)
    exact (h.not_ge (csInf_le bound ⟨m,t.1.le,h.le.trans hi⟩)).elim
  · obtain ⟨w,i,h⟩ := exists_lt_of_csInf_lt ne (show z < z+δ by linarith)
    have m : z ≤ w := csInf_le bound i
    exact ⟨w,⟨⟨k (by rw [(example_7_2_2 ..).1]; exact ⟨by linarith,h⟩),i.1⟩,i.2⟩,m,h⟩
abbrev IntervalOverlapNearInfimum := @p269_l17 -- 269:10-33 The first contact level with the second open set lies in the first, with overlap arbitrarily close on its right.

theorem discreteUnit (d : DiscreteDistances X) (x : X) : ball x 1 = {x} := by
  ext y; by_cases e : y = x
  · simp [e]
  · simp [mem_ball,e,d y x e]

theorem discreteTop (d : DiscreteDistances X) : DiscreteTopology X :=
  discreteTopology_iff_isOpen_singleton.mpr fun x => by rw [← discreteUnit d]; exact isOpen_ball

theorem example_7_2_17 (d : DiscreteDistances X) (a b : X) (k : a ≠ b)
    (u : ∀ x : X, x = a ∨ x = b) :
    ball a 2 = {a,b} ∧ ball a 1 = {a} ∧ ball b 1 = {b} ∧ p268_l11 (ball a 2) := by
  letI := discreteTop d
  have e : ball a 2 = ({a,b} : Set X) := by
    ext x
    rcases u x with h|h <;> rw [h] <;> simp [mem_ball,d b a k.symm] <;> norm_num
  rw [e]
  exact ⟨rfl,discreteUnit d _,discreteUnit d _,⟨a,by simp⟩,fun h =>
    k (h.2.subsingleton (by simp) (by simp))⟩
abbrev DisconnectedTwoPointBall := @example_7_2_17 -- 269:34-37 A radius-two ball in the discrete pair splits into two singleton balls.

theorem exercise_7_2_4 [Nonempty X] [DiscreteTopology X] :
    ConnectedSpace X ↔ ∃ x : X, ∀ y, y = x := by
  rw [connectedSpace_iff_univ]
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨fun h => ⟨x,fun _ => h.2.subsingleton trivial trivial⟩,
    fun ⟨y,k⟩ => ⟨univ_nonempty,(subsingleton_of_forall_eq y (fun z _ => k z)).isPreconnected⟩⟩
abbrev ConnectedDiscreteSpaces := @exercise_7_2_4 -- 272:12-13 A nonempty discrete space is connected exactly when it has one member.

theorem exercise_7_2_5 (x y : ℚ) (h : x ≠ y) :
    ∃ U V : Set ℚ, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅ ∧ U ∪ V = univ := by
  wlog l : x < y generalizing x y
  · obtain ⟨U,V,u,v,a,b,i,j⟩ := this y x h.symm (h.lt_or_gt.resolve_left l)
    exact ⟨V,U,v,u,b,a,(inter_comm ..).trans i,(union_comm ..).trans j⟩
  obtain ⟨z,k,a,b⟩ := exists_irrational_btwn (Rat.cast_lt.mpr l)
  let f : ℚ → ℝ := Rat.cast
  refine ⟨f ⁻¹' Iio z,f ⁻¹' Ioi z,isOpen_Iio.preimage Rat.continuous_coe_real,
    isOpen_Ioi.preimage Rat.continuous_coe_real,a,b,?_,?_⟩
  · exact eq_empty_iff_forall_notMem.mpr fun q i => lt_asymm (show f q < z from i.1) (show z < f q from i.2)
  · exact eq_univ_of_forall fun q => lt_or_gt_of_ne (show f q ≠ z from fun e => k ⟨q,e⟩)
abbrev RationalOpenPartition := exercise_7_2_5 -- 272:14-16 Separate two given rationals by a disjoint open cover of the rationals.

theorem exercise_7_2_10 (s : ℕ → Set X) (h : ∀ i, IsConnected (s i))
    (x : X) (k : ∀ i, x ∈ s i) : IsConnected (⋃ i, s i) :=
  ⟨⟨x,mem_iUnion.mpr ⟨0,k 0⟩⟩,isPreconnected_iUnion ⟨x,mem_iInter.mpr k⟩ (fun i => (h i).2)⟩
abbrev CommonPointConnectedUnion := @exercise_7_2_10 -- 272:27-29 Connected countable union with a common point.

theorem exercise_7_2_11_a (h : IsConnected S) : IsConnected (closure S) := h.closure
abbrev ConnectedClosure := @exercise_7_2_11_a -- 272:30-31 Closure preserves connectedness.

theorem exercise_7_2_11_b : ∃ s : Set (ℝ × ℝ), IsConnected s ∧ p268_l11 (interior s) := by
  let s := (Iic (0:ℝ) ×ˢ Iic (0:ℝ)) ∪ (Ici (0:ℝ) ×ˢ Ici (0:ℝ))
  have neg : ((-1,-1) : ℝ × ℝ) ∈ interior s :=
    interior_maximal (show Iio 0 ×ˢ Iio 0 ⊆ s from fun _ h => .inl ⟨mem_Iic.mpr (mem_Iio.mp h.1).le,mem_Iic.mpr (mem_Iio.mp h.2).le⟩)
      (isOpen_Iio.prod isOpen_Iio) (by norm_num)
  have pos : ((1,1) : ℝ × ℝ) ∈ interior s :=
    interior_maximal (show Ioi 0 ×ˢ Ioi 0 ⊆ s from fun _ h => .inr ⟨mem_Ici.mpr (mem_Ioi.mp h.1).le,mem_Ici.mpr (mem_Ioi.mp h.2).le⟩)
      (isOpen_Ioi.prod isOpen_Ioi) (by norm_num)
  have miss : ((0,0) : ℝ × ℝ) ∉ interior s := by
    intro h
    obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have v := k (show ((-r/2,r/2) : ℝ × ℝ) ∈ ball (0,0) r by
      change max (dist (-r/2) 0) (dist (r/2) 0) < r
      simp [Real.dist_eq,max_lt_iff,abs_of_pos p]; linarith)
    simp [s] at v; grind
  refine ⟨s,IsConnected.union ⟨(0,0),by simp⟩
    (isConnected_Iic.prod isConnected_Iic) (isConnected_Ici.prod isConnected_Ici),
    ⟨_,neg⟩,fun h => ?_⟩
  let f : ℝ × ℝ → ℝ := fun z => z.1+z.2
  have c := (h.image f (continuous_fst.add continuous_snd).continuousOn).2
  obtain ⟨⟨a,b⟩,i,e⟩ := (isPreconnected_iff_ordConnected.mp c).out
    (mem_image_of_mem f neg) (mem_image_of_mem f pos) (show (0:ℝ) ∈ Icc _ _ by norm_num [f])
  have m := interior_subset i
  simp [s] at m
  change a+b = 0 at e
  apply miss
  convert i using 1
  ext <;> simp <;> grind
abbrev TouchingQuadrants := exercise_7_2_11_b -- 272:32-33 Opposite closed quadrants meet, but the interior has a disconnected sum-coordinate image.

end Lebl.BasicAnalysis1.Chapter07
