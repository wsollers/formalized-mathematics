import Kinsey.TopologyOfSurfaces.Chapter11.LakeFills

/-! Peaks, pits and passes of an island, with or without lakes. Heights only
need a continuous derivative near the land. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology Gradient Manifold
noncomputable section

/-- A height which is smooth near a compact set may be changed away from that
set so as to be smooth everywhere. -/
lemma smooth_everywhere {K : Set (Space 0)} (hK : IsCompact K) {h : Space 0 → ℝ}
    (smooth : ∀ x ∈ K, ContDiffAt ℝ 1 h x) :
    ∃ g, ContDiff ℝ 1 g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] h := by
  let U := {x | ContDiffAt ℝ 1 h x}
  have hU : K ⊆ interior U := fun x hx =>
    mem_interior_iff_mem_nhds.mpr ((smooth x hx).eventually (by simp))
  obtain ⟨χ,one,zero,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := 1)
    (modelWithCornersSelf ℝ (Space 0)) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.mpr hU)
  have hχ : ContDiff ℝ 1 χ := χ.contMDiff.contDiff
  refine ⟨fun x => χ x * h x,contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ interior U
    · exact hχ.contDiffAt.mul (interior_subset hx)
    · have k : ∀ᶠ y in 𝓝 x, χ y = 0 := Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) one
      refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [k] with y hy
      rw [hy,zero_mul]
  · have k : ∀ᶠ y in 𝓝 x, χ y = 1 := Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) zero
    filter_upwards [k] with y hy
    rw [hy,one_mul]

section Same
variable {g h : Space 0 → ℝ} {x : Space 0}

lemma slope_same (e : g =ᶠ[𝓝 x] h) : ∇ g x = ∇ h x := by
  rw [gradient,gradient,e.fderiv_eq]

lemma pass_same (e : g =ᶠ[𝓝 x] h) (k : Pass h x) : Pass g x := by
  obtain ⟨φ,s0,rfl,form⟩ := k
  refine ⟨φ,s0,rfl,?_⟩
  filter_upwards [form,(φ.continuousAt s0).eventually e] with z hz k
  rw [k,hz,e.self_of_nhds]

/-- An isolated critical point is not both a peak and a pit. -/
lemma not_both (al : ∀ᶠ y in 𝓝 x, ∇ h y = 0 → y = x) (k : IsLocalMax h x)
    (l : IsLocalMin h x) : False := by
  have a : ∀ᶠ y in 𝓝 x, y = x := by
    filter_upwards [strict_least l al,k] with y p q
    by_contra ne
    exact absurd (p ne) q.not_gt
  have b : ∀ᶠ y in 𝓝[≠] x, y = x := a.filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,ne⟩ := (b.and self_mem_nhdsWithin).exists
  exact ne hy

lemma alone_near {U : Space 0 → Space 0} {R : ℝ} (hR : 0 < R) (al : Alone U x R) :
    ∀ᶠ y in 𝓝 x, U y = 0 → y = x := by
  filter_upwards [closedBall_mem_nhds x hR] with y hy k using al y hy k

end Same

/-- The velocity of a steady flow whose lines are the level curves of `h`. -/
def flow (h : Space 0 → ℝ) (x : Space 0) : Space 0 :=
  !₂[fderiv ℝ h x (EuclideanSpace.single 1 1),-fderiv ℝ h x (EuclideanSpace.single 0 1)]

lemma flow_eq (h : Space 0 → ℝ) (x : Space 0) : flow h x = quarter (∇ h x) := by
  rw [flow,slope_pairs,slope_pairs,quarter,EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp

lemma flow_zero {h : Space 0 → ℝ} {x : Space 0} : flow h x = 0 ↔ ∇ h x = 0 := by
  rw [flow_eq,quarter_zero]

variable {D : Set (Space 0)} {h : Space 0 → ℝ}

lemma flow_winds (d : Ball 0 ≃ₜ D) (u : Rim 0 ≃ₜ Rim 0) {g : Space 0 → ℝ} (hg : ContDiff ℝ 1 g)
    (same : ∀ y ∈ frontier D, g =ᶠ[𝓝 y] h) (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0) :
    rimWinding (flow h) d u = rimWinding (∇ g) d u := by
  have f (x) : (rimChart d u x).val ∈ frontier D := by
    rw [disc_boundary d]; exact ⟨u x,rfl⟩
  have c : Continuous fun x => (rimChart d u x).val :=
    ((chart_cont d).comp skin_cont).comp u.continuous
  refine Eq.trans (congrArg spin (funext fun x => ?_))
    (spin_quarter ((slope_cont hg).comp c) fun x => ?_)
  · rw [flow_eq]
    exact congrArg quarter (slope_same (same _ (f x))).symm
  · exact (slope_same (same _ (f x))).trans_ne (reg _ (f x))

/-- The flow along a regular level coast makes one turn in the direction in
which the coast is traversed: `1` counterclockwise, `-1` clockwise. -/
theorem exercise_11_15 (d : Ball 0 ≃ₜ D) (u : Rim 0 ≃ₜ Rim 0) {c : ℝ}
    -- C¹ and nonzero on the coast: added because of Errata Kinsey-047.
    (smooth : ∀ y ∈ frontier D, ContDiffAt ℝ 1 h y) (level : ∀ y ∈ frontier D, h y = c)
    (reg : ∀ y ∈ frontier D, ∇ h y ≠ 0) :
    (∀ y ∈ frontier D, flow h y ≠ 0) ∧ rimWinding (flow h) d u = orientation d u := by
  obtain ⟨g,hg,same⟩ := smooth_everywhere
    ((disc_compact d).of_isClosed_subset isClosed_frontier
      (disc_compact d).isClosed.frontier_subset) smooth
  refine ⟨fun y hy => flow_zero.not.mpr (reg y hy),?_⟩
  rw [flow_winds d u hg same reg]
  exact wind_level d u hg (fun y hy => (same y hy).self_of_nhds.trans (level y hy))
    fun y hy => (slope_same (same y hy)).trans_ne (reg y hy)
abbrev CoastWindsOnce := @exercise_11_15

/-- The flow has index one at an isolated peak or pit and minus one at an
isolated pass, read on any disc around the point without other critical
points. -/
theorem p238_l07 {x : Space 0} (d : Ball 0 ≃ₜ D) (u : Rim 0 ≃ₜ Rim 0) (near : D ∈ 𝓝 x)
    -- C¹: added because of Errata Kinsey-047.
    (smooth : ∀ y ∈ D, ContDiffAt ℝ 1 h y) (only : ∀ y ∈ D, ∇ h y = 0 → y = x) :
    (IsLocalMax h x ∨ IsLocalMin h x →
      IndexDisc (flow h) x D ∧ rimWinding (flow h) d u = orientation d u) ∧
    (∇ h x = 0 → Pass h x →
      IndexDisc (flow h) x D ∧ rimWinding (flow h) d u = -orientation d u) := by
  obtain ⟨g,hg,same⟩ := smooth_everywhere (disc_compact d) smooth
  have sc := slope_cont hg
  have xD := mem_of_mem_nhds near
  have sl (y) (hy : y ∈ D) := slope_same (same y hy)
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp near
  have al : Alone (∇ g) x R := fun y hy k => only y (sub hy) ((sl y (sub hy)).symm.trans k)
  have cl := (disc_compact d).isClosed.frontier_subset
  have fin (z : ∇ h x = 0) : IndexDisc (flow h) x D ∧
      rimWinding (flow h) d u = index (∇ g) x * orientation d u := by
    have disc : IndexDisc (∇ g) x D := ⟨sc.continuousOn,near,fun y hy => by
      rw [sl y hy]
      exact ⟨only y hy,fun e => by rw [e]; exact z⟩⟩
    refine ⟨⟨(quarter_cont.comp sc).continuousOn.congr fun y hy => ?_,near,fun y hy => ?_⟩,?_⟩
    · rw [flow_eq,← sl y hy]; rfl
    · rw [flow_zero]
      exact ⟨only y hy,fun e => by rw [e]; exact z⟩
    · rw [flow_winds d u hg (fun y hy => same y (cl hy)) fun y hy k => ?_]
      · exact disc.winding sc (fun _ _ => rfl) d u
      · obtain rfl := only y (cl hy) k
        exact hy.2 (mem_interior_iff_mem_nhds.mpr near)
  constructor
  · intro k
    have z : ∇ h x = 0 := by
      rcases k with k | k
      · exact slope_zero.mpr k.fderiv_eq_zero
      · exact slope_least k
    refine ⟨(fin z).1,(fin z).2.trans ?_⟩
    have one : index (∇ g) x = 1 := by
      rcases k with k | k
      · exact most_index hg ((same x xD).isLocalMax_iff.mpr k) hR al
      · exact least_index hg ((same x xD).isLocalMin_iff.mpr k) hR al
    rw [one,one_mul]
  · intro z k
    refine ⟨(fin z).1,(fin z).2.trans ?_⟩
    rw [pass_index hg (pass_same (same x xD) k) hR al,neg_one_mul]
abbrev PeaksPitsAndPassesHaveIndex := @p238_l07

def peaks (h : Space 0 → ℝ) (A : Set (Space 0)) : Set (Space 0) := {x ∈ A | IsLocalMax h x}
def pits (h : Space 0 → ℝ) (A : Set (Space 0)) : Set (Space 0) := {x ∈ A | IsLocalMin h x}
def passes (h : Space 0 → ℝ) (A : Set (Space 0)) : Set (Space 0) :=
  {x ∈ A | ∇ h x = 0 ∧ Pass h x}

/-- On an island with lakes whose isolated critical points are all peaks, pits
or passes, peaks plus pits minus passes plus lakes is one. The coast and every
shore are regular level curves, each at its own level. -/
theorem exercise_11_17 {ι : Type} [Finite ι] {L : ι → Set (Space 0)} (d : Ball 0 ≃ₜ D)
    (e : ∀ i, Ball 0 ≃ₜ L i) (inside : ∀ i, L i ⊆ interior D)
    (apart : Pairwise fun i j => Disjoint (L i) (L j))
    -- C¹, and nonzero on the coast and the shores: added because of Errata Kinsey-047.
    (smooth : ∀ x ∈ land D L, ContDiffAt ℝ 1 h x) {c : ℝ} {b : ι → ℝ}
    (coast : ∀ y ∈ frontier D, h y = c ∧ ∇ h y ≠ 0)
    (shore : ∀ i, ∀ y ∈ frontier (L i), h y = b i ∧ ∇ h y ≠ 0)
    (isolated : IsolatedZeros ((land D L).restrict (∇ h)))
    (kinds : ∀ x ∈ land D L, ∇ h x = 0 → IsLocalMax h x ∨ IsLocalMin h x ∨ Pass h x) :
    (peaks h (land D L)).Finite ∧ (pits h (land D L)).Finite ∧ (passes h (land D L)).Finite ∧
      ((peaks h (land D L)).ncard : ℤ) + (pits h (land D L)).ncard
        - (passes h (land D L)).ncard + Nat.card ι = 1 := by
  classical
  have clD : IsClosed D := (disc_compact d).isClosed
  have cl (i) : IsClosed (L i) := (disc_compact (e i)).isClosed
  have kA : IsCompact (land D L) :=
    (disc_compact d).diff (isOpen_iUnion fun i => isOpen_interior)
  obtain ⟨g,hg,same⟩ := smooth_everywhere kA smooth
  have sl (y) (hy : y ∈ land D L) := slope_same (same y hy)
  have fD {y} (hy : y ∈ frontier D) : y ∈ land D L := by
    rw [clD.frontier_eq] at hy
    refine ⟨hy.1,fun m => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp m
    exact hy.2 (inside i (interior_subset hi))
  have fL {i y} (hy : y ∈ frontier (L i)) : y ∈ land D L := by
    rw [(cl i).frontier_eq] at hy
    refine ⟨interior_subset (inside i hy.1),fun m => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp m
    by_cases ij : i = j
    · subst ij; exact hy.2 hj
    · exact disjoint_left.mp (apart ij) hy.1 (interior_subset hj)
  haveI : CompactSpace (land D L) := isCompact_iff_compactSpace.mp kA
  have iso : IsolatedZeros ((land D L).restrict (∇ g)) := by
    rwa [show (land D L).restrict (∇ g) = (land D L).restrict (∇ h) from
      funext fun y => sl y y.2]
  have fin := (p237_l02 (⟨(land D L).restrict (∇ g),
    (slope_cont hg).continuousOn.restrict⟩ : C(land D L,Space 0)) iso).image Subtype.val
  let S := fin.toFinset
  have hS (x : Space 0) : x ∈ S ↔ x ∈ land D L ∧ ∇ g x = 0 := by
    rw [Finite.mem_toFinset]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    · rintro ⟨xA,k⟩
      exact ⟨⟨x,xA⟩,k,rfl⟩
  obtain ⟨near,total⟩ := land_sum d e inside apart hg b
    (c := c) (fun y hy => ⟨(same y (fD hy)).self_of_nhds.trans (coast y hy).1,
      (sl y (fD hy)).trans_ne (coast y hy).2⟩)
    (fun i y hy => ⟨(same y (fL hy)).self_of_nhds.trans (shore i y hy).1,
      (sl y (fL hy)).trans_ne (shore i y hy).2⟩) hS
  have each : ∀ x ∈ S, index (∇ g) x =
      (if IsLocalMax h x then 1 else 0) + (if IsLocalMin h x then 1 else 0)
        - (if Pass h x then 1 else 0) := fun x hx => by
    obtain ⟨xA,z⟩ := (hS x).mp hx
    obtain ⟨ρ,hρ,al⟩ := lonely (w := ∇ g) (fun _ _ => rfl) hS (near x hx)
    have s := same x xA
    have top (k : IsLocalMax h x) := most_index hg (s.isLocalMax_iff.mpr k) hρ al
    have low (k : IsLocalMin h x) := least_index hg (s.isLocalMin_iff.mpr k) hρ al
    have mid (k : Pass h x) := pass_index hg (pass_same s k) hρ al
    rcases kinds x xA ((sl x xA).symm.trans z) with k | k | k
    · have a : ¬ IsLocalMin h x := fun l => not_both (alone_near hρ al)
        (s.isLocalMax_iff.mpr k) (s.isLocalMin_iff.mpr l)
      have b : ¬ Pass h x := fun l => by have := (top k).symm.trans (mid l); omega
      rw [top k,if_pos k,if_neg a,if_neg b]; rfl
    · have a : ¬ IsLocalMax h x := fun l => not_both (alone_near hρ al)
        (s.isLocalMax_iff.mpr l) (s.isLocalMin_iff.mpr k)
      have b : ¬ Pass h x := fun l => by have := (low k).symm.trans (mid l); omega
      rw [low k,if_pos k,if_neg a,if_neg b]; rfl
    · have a : ¬ IsLocalMax h x := fun l => by have := (top l).symm.trans (mid k); omega
      have b : ¬ IsLocalMin h x := fun l => by have := (low l).symm.trans (mid k); omega
      rw [mid k,if_pos k,if_neg a,if_neg b]; rfl
  have one : peaks h (land D L) = ↑(S.filter fun x => IsLocalMax h x) := by
    ext x
    rw [Finset.mem_coe,Finset.mem_filter,hS]
    exact ⟨fun k => ⟨⟨k.1,(sl x k.1).trans (slope_zero.mpr k.2.fderiv_eq_zero)⟩,k.2⟩,
      fun k => ⟨k.1.1,k.2⟩⟩
  have two : pits h (land D L) = ↑(S.filter fun x => IsLocalMin h x) := by
    ext x
    rw [Finset.mem_coe,Finset.mem_filter,hS]
    exact ⟨fun k => ⟨⟨k.1,(sl x k.1).trans (slope_least k.2)⟩,k.2⟩,fun k => ⟨k.1.1,k.2⟩⟩
  have three : passes h (land D L) = ↑(S.filter fun x => Pass h x) := by
    ext x
    rw [Finset.mem_coe,Finset.mem_filter,hS]
    exact ⟨fun k => ⟨⟨k.1,(sl x k.1).trans k.2.1⟩,k.2.2⟩,
      fun k => ⟨k.1.1,(sl x k.1.1).symm.trans k.1.2,k.2⟩⟩
  rw [one,two,three]
  refine ⟨Finset.finite_toSet _,Finset.finite_toSet _,Finset.finite_toSet _,?_⟩
  rw [ncard_coe_finset,ncard_coe_finset,ncard_coe_finset]
  rw [Finset.sum_congr rfl each,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_boole,Finset.sum_boole,Finset.sum_boole] at total
  exact total
abbrev IslandWithLakesCount := @exercise_11_17

/-- On an island whose isolated critical points are all peaks, pits or passes,
peaks plus pits minus passes is one. -/
theorem p238_l12 (d : Ball 0 ≃ₜ D)
    -- C¹, and nonzero on the coast: added because of Errata Kinsey-047.
    (smooth : ∀ x ∈ D, ContDiffAt ℝ 1 h x) {c : ℝ}
    (coast : ∀ y ∈ frontier D, h y = c ∧ ∇ h y ≠ 0)
    (isolated : IsolatedZeros (D.restrict (∇ h)))
    (kinds : ∀ x ∈ D, ∇ h x = 0 → IsLocalMax h x ∨ IsLocalMin h x ∨ Pass h x) :
    (peaks h D).Finite ∧ (pits h D).Finite ∧ (passes h D).Finite ∧
      ((peaks h D).ncard : ℤ) + (pits h D).ncard - (passes h D).ncard = 1 := by
  have a : land D (fun i : Empty => (i.elim : Set (Space 0))) = D := by
    rw [land,iUnion_of_empty,sdiff_empty]
  have k := exercise_11_17 (L := fun i : Empty => (i.elim : Set (Space 0))) (h := h) (c := c)
    (b := fun i => i.elim) d (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (by rwa [a]) coast (fun i => i.elim) (by rwa [a]) (by rwa [a])
  rw [a,Nat.card_of_isEmpty,Nat.cast_zero,add_zero] at k
  exact k
abbrev IslandCount := @p238_l12

end
end Kinsey.TopologyOfSurfaces.Chapter11
