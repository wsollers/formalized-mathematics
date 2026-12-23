import Kinsey.TopologyOfSurfaces.Chapter10.Crossings
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Set Metric Bornology Filter
noncomputable section

def separates (C A B : Set ℂ) :=
  Cᶜ = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ ¬ IsBounded A ∧ IsBounded B ∧
    (∀ x ∈ A, connectedComponentIn Cᶜ x = A) ∧ ∀ x ∈ B, connectedComponentIn Cᶜ x = B

theorem p215_l14 (C A B : Set ℂ) (split : Cᶜ = A ∪ B) (d : Disjoint A B)
    (a : IsOpen A) (b : IsOpen B) (ha : IsConnected A) (hb : IsConnected B)
    (ua : ¬ IsBounded A) (ub : IsBounded B) : separates C A B := by
  refine ⟨split,d,ha.1,hb.1,ua,ub,?_,?_⟩
  · intro x hx
    have sub : A ⊆ Cᶜ := by rw [split]; exact subset_union_left
    exact Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union a b d
        ((connectedComponentIn_subset _ _).trans split.le)
        ⟨x,mem_connectedComponentIn (sub hx),hx⟩)
      (ha.2.subset_connectedComponentIn hx sub)
  · intro x hx
    have sub : B ⊆ Cᶜ := by rw [split]; exact subset_union_right
    exact Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_right_of_subset_union a b d
        ((connectedComponentIn_subset _ _).trans split.le)
        ⟨x,mem_connectedComponentIn (sub hx),hx⟩)
      (hb.2.subset_connectedComponentIn hx sub)
abbrev TwoConnectedOpenPiecesAreComponents := p215_l14

theorem p217_l05 {C : Set ℂ} (e : ℂ ≃ₜ ℂ) (he : e '' sphere 0 1 = C) :
    ∃ A B, separates C A B ∧ Nonempty (↥(B ∪ C) ≃ₜ Disc) ∧
      Nonempty (↥(A ∪ C) ≃ₜ ↥((ball (0:ℂ) 1)ᶜ)) := by
  subst C
  let D := ball (0:ℂ) 1
  let E := {z : ℂ | 1 < ‖z‖}
  let S := sphere (0:ℂ) 1
  have ds : D ∪ S = closedBall 0 1 := by
    ext z; simp [D,S,mem_closedBall,mem_ball,mem_sphere,le_iff_lt_or_eq]
  have es : E ∪ S = Dᶜ := by
    ext z; simp [D,E,S,mem_ball,mem_sphere,le_iff_lt_or_eq]
    <;> grind
  have hb := (isCompact_closedBall (0:ℂ) 1).image e.continuous
  have inc : e '' D ⊆ e '' closedBall 0 1 := image_mono ball_subset_closedBall
  have unbounded : ¬ IsBounded (e '' E) := by
    intro h
    have all : (e '' E) ∪ (e '' closedBall 0 1) = univ := by
      rw [← image_union,show E ∪ closedBall 0 1 = univ by
        ext z; simp [E,mem_closedBall]; grind, Set.image_univ_of_surjective e.surjective]
    obtain ⟨R,hR,hr⟩ := (h.union hb.isBounded).subset_ball_lt 0 0
    rw [all] at hr
    have h' := hr (mem_univ (R:ℂ))
    simpa [mem_ball,Complex.norm_real,Real.norm_of_nonneg hR.le] using h'
  obtain ⟨part,ci,_,co,_⟩ := p008_l18
  refine ⟨e '' E,e '' D,p215_l14 _ _ _ ?_ ?_ (e.isOpenMap _ (isOpen_lt continuous_const
    continuous_norm)) (e.isOpenMap _ isOpen_ball) (co.image _ e.continuous.continuousOn)
    (ci.image _ e.continuous.continuousOn) unbounded (hb.isBounded.subset inc),?_,?_⟩
  · rw [← e.image_compl,part,image_union,union_comm]
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have hxy : y = x := e.injective eq
    subst y
    exact (show 1 < ‖x‖ from hx).not_ge (by simpa [mem_closedBall] using
      (show x ∈ closedBall (0:ℂ) 1 from ball_subset_closedBall hy))
  · change Nonempty (↥(e '' D ∪ e '' S) ≃ₜ _)
    rw [← image_union,ds]
    exact ⟨(e.image _).symm⟩
  · change Nonempty (↥(e '' E ∪ e '' S) ≃ₜ _)
    rw [← image_union,es]
    exact ⟨(e.image _).symm⟩
abbrev AmbientStraighteningGivesBothClosedRegions := @p217_l05

theorem theorem_10_14_convex {K : Set ℂ} (h : Convex ℝ K)
    (hi : (interior K).Nonempty) (hb : IsBounded K) :
    ∃ A B, separates (frontier K) A B := by
  obtain ⟨e,_,_,he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h hi hb
  have hf : e.symm '' sphere 0 1 = frontier K := by
    rw [← he,e.symm.image_eq_preimage_symm,Homeomorph.symm_symm,
      preimage_image_eq _ e.injective]
  obtain ⟨A,B,h',_⟩ := p217_l05 e.symm hf
  exact ⟨A,B,h'⟩
abbrev JordanForBoundedConvexOutlines := @theorem_10_14_convex

theorem theorem_10_15_counterexample :
    ¬ ∃ A B : Set ℝ, IsConnected A ∧ IsConnected B ∧ (sphere (0:ℝ) 1)ᶜ = A ∪ B := by
  rintro ⟨A,B,ha,hb,e⟩
  have three : (-2:ℝ) ∈ A ∪ B ∧ (0:ℝ) ∈ A ∪ B ∧ (2:ℝ) ∈ A ∪ B := by
    rw [← e]; norm_num [mem_sphere]
  have gap {S : Set ℝ} (h : IsConnected S) (sub : S ⊆ A ∪ B) :
      (-2 ∈ S → 0 ∉ S) ∧ (0 ∈ S → 2 ∉ S) ∧ (-2 ∈ S → 2 ∉ S) := by
    rw [← e] at sub
    have m : (-1:ℝ) ∉ S := fun hx => sub hx (by norm_num [mem_sphere])
    have p : (1:ℝ) ∉ S := fun hx => sub hx (by norm_num [mem_sphere])
    exact ⟨fun a b => m (h.2.Icc_subset a b (by norm_num)),
      fun a b => p (h.2.Icc_subset a b (by norm_num)),
      fun a b => m (h.2.Icc_subset a b (by norm_num))⟩
  have l := gap ha subset_union_left
  have r := gap hb subset_union_right
  simp only [mem_union] at three
  tauto
abbrev ZeroSphereHasThreeComplementaryIntervals := theorem_10_15_counterexample

theorem p217_l22 {X Y : Type} [TopologicalSpace X] [UniformSpace Y]
    {f : ℕ → X → Y} {g : X → Y} (h : TendstoUniformly f g atTop)
    (c : ∀ n, Continuous (f n)) : Continuous g :=
  h.continuous (Eventually.of_forall c).frequently
abbrev UniformLimitOfContinuousStages := @p217_l22

theorem p217_l20_counterexample :
    ∃ f : ℕ → unitInterval → ℝ, (∀ n, Continuous (f n) ∧ Function.Injective (f n)) ∧
      TendstoUniformly f (fun _ => 0) atTop ∧
      ¬ Function.Injective (fun _ : unitInterval => (0:ℝ)) := by
  let f (n : ℕ) (t : unitInterval) := t.val / ((n:ℝ)+1)
  refine ⟨f,fun n => ⟨by unfold f; fun_prop,fun x y e => Subtype.ext ?_⟩,?_,
    fun h => zero_ne_one (h (show (0:ℝ) = 0 from rfl) : (0:unitInterval) = 1)⟩
  · exact (div_left_inj' (by positivity : (n:ℝ)+1 ≠ 0)).mp e
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds he)] with n hn
    intro t
    have h : 0 ≤ f n t := div_nonneg t.property.1 (by positivity)
    rw [dist_zero_left,Real.norm_of_nonneg h]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right t.property.2 (by positivity)) hn
abbrev ShrinkingEmbeddingsCanLoseInjectivity := p217_l20_counterexample

theorem p217_l25 {X : Type} [TopologicalSpace X] (A : Set X) (e : X ≃ₜ X) :
    Nonempty (↥(Aᶜ) ≃ₜ ↥((e '' A)ᶜ)) := by
  rw [← e.image_compl]
  exact ⟨e.image _⟩
abbrev AmbientHomeomorphismCarriesExteriors := @p217_l25

end
end Kinsey.TopologyOfSurfaces.Chapter10
