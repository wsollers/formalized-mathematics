import Kinsey.TopologyOfSurfaces.Chapter01.Globe
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01
open Set Metric Complex

/-- Enclosure is relative to the ambient space; use compact closure instead of
the numerical radius of a component. -/
def Encloses {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ¬ IsPreconnected sᶜ ∧ ∃ x ∈ sᶜ, IsCompact (closure (connectedComponentIn sᶜ x))

theorem p011_l21 :
    Encloses shell ∧ ¬ Encloses (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) := by
  have hx : ((0 : ℂ), (0 : ℝ)) ∈ shellᶜ := by norm_num [shell]
  refine ⟨⟨figure_1_6.1, _, hx, ?_⟩, fun h => h.1 figure_1_6.2.1⟩
  apply Bornology.IsBounded.isCompact_closure
  apply (isBounded_iff_subset_closedBall 0).mpr
  refine ⟨1, ?_⟩
  intro y hy
  let r (p : ℂ × ℝ) := normSq p.1 + p.2 ^ 2
  have hc : Continuous r := (continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2)
  have h : r y < 1 := by
    by_contra! hn
    obtain ⟨z, hz, he⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hx) hy hc.continuousOn (show 1 ∈ Icc (r (0, 0)) (r y) from
        ⟨by norm_num [r], hn⟩)
    exact connectedComponentIn_subset _ _ hz he
  change normSq y.1 + y.2 ^ 2 < 1 at h
  rw [normSq_eq_norm_sq] at h
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  exact ⟨by nlinarith [sq_nonneg y.2], by constructor <;> nlinarith [sq_nonneg ‖y.1‖]⟩

abbrev EnclosedCavity := p011_l21

theorem p007_l18 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) (x : X) (hx : x ∈ sᶜ)
    (h : IsCompact (closure (connectedComponentIn sᶜ x))) :
    IsCompact (closure (connectedComponentIn (e '' s)ᶜ (e x))) ∧
    ∀ t : Set Y, IsPreconnected t → e x ∈ t → Disjoint t (e '' s) →
      t ⊆ e '' connectedComponentIn sᶜ x := by
  have he := e.image_connectedComponentIn hx
  rw [e.image_compl] at he
  constructor
  · rw [← he, ← e.image_closure]
    exact e.isCompact_image.mpr h
  · intro t ht hm hd
    rw [he]
    exact ht.subset_connectedComponentIn hm (fun _ hy hz => disjoint_left.mp hd hy hz)

abbrev NoEscapeThroughIntactWall := @p007_l18

open Classical in
def p012_l06 (X : Type*) [TopologicalSpace X] : ℕ := if ConnectedSpace X then 0 else 1

abbrev DisconnectionFlag := p012_l06

open Classical in
def p012_l07 {X : Type*} [TopologicalSpace X] (s : Set X) : ℕ := if Encloses s then 1 else 0

abbrev CavityFlag := @p012_l07

private theorem encloses_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A ≃ₜ B) (t : Set A) (h : Encloses t) : Encloses (f '' t) := by
  obtain ⟨hn, x, hx, hc⟩ := h
  refine ⟨?_, f x, ?_, (p007_l18 f t x hx hc).1⟩
  · rw [← f.image_compl, f.isPreconnected_image]
    exact hn
  · rw [← f.image_compl]
    exact mem_image_of_mem _ hx

theorem p012_l06_invariant {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : p012_l06 X = p012_l06 Y ∧ p012_l07 s = p012_l07 (e '' s) := by
  classical
  have iff' : Encloses s ↔ Encloses (e '' s) := by
    refine ⟨encloses_image e s, fun h => ?_⟩
    simpa only [e.image_symm, e.preimage_image] using encloses_image e.symm _ h
  simp [p012_l06, p012_l07, e.connectedSpace_iff, iff']

abbrev FlagTransport := @p012_l06_invariant

private theorem outward {v : Disc → ℂ} (hc : Continuous v) (hn : ∀ x, v x ≠ 0) :
    ∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = (r : ℂ) * z := by
  obtain ⟨L, hL⟩ := disk_log v hc hn
  let angle (z : Circle) := (L (rim z)).im
  have ha : Continuous angle := continuous_im.comp (L.continuous.comp rim_continuous)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (isCompact_range ha).exists_isLeast (range_nonempty _)
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (isCompact_range ha).exists_isGreatest (range_nonempty _)
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := angle x) (b := angle y)
    continuous_id (ha.comp Circle.exp.continuous)
    (hx (mem_range_self _)) (hy (mem_range_self _))
  let z := Circle.exp t
  let w := L (rim z)
  have him : t = w.im := ht
  refine ⟨z, Real.exp w.re, Real.exp_pos _, ?_⟩
  rw [← hL, ofReal_exp]
  change exp w = exp (↑w.re) * (↑(Circle.exp t) : ℂ)
  rw [Circle.coe_exp, him, ← exp_add, re_add_im]

theorem p012_l22 (v : Disc → ℂ) (hc : Continuous v) :
    (∃ x, v x = 0) ∨
      ((∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = (r : ℂ) * z) ∧
       (∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = -((r : ℂ) * z))) := by
  by_cases h : ∃ x, v x = 0
  · exact Or.inl h
  have hn (x) : v x ≠ 0 := fun hx => h ⟨x, hx⟩
  obtain ⟨z, r, hr, he⟩ := outward (v := fun x => -v x) hc.neg
    (fun x => neg_ne_zero.mpr (hn x))
  exact Or.inr ⟨outward hc hn, z, r, hr, neg_eq_iff_eq_neg.mp he⟩

abbrev DiskFieldAlternatives := p012_l22

end Kinsey.TopologyOfSurfaces.Chapter01
