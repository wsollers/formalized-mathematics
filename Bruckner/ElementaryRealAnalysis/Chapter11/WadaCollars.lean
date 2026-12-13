import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! §11.10, PDF pp. 705 and 707. Collars around the finite-stage lakes. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11.Wada

open Set Metric

def Disk (S : Set (Rn 2)) : Prop := ∃ e : Rn 2 ≃ₜ Rn 2, S = e '' ball 0 1

variable {S D : Set (Rn 2)}

theorem Disk.openSet (h : Disk S) : IsOpen S := by
  rcases h with ⟨e, rfl⟩
  exact e.isOpenMap _ isOpen_ball

theorem Disk.connected (h : Disk S) : IsConnected S := by
  rcases h with ⟨e, rfl⟩
  exact (isConnected_ball (x := (0 : Rn 2)) zero_lt_one).image e e.continuous.continuousOn

theorem Disk.bank (h : Disk S) : IsPreconnected (frontier S) := by
  rcases h with ⟨e, rfl⟩
  rw [← e.image_frontier, frontier_ball _ one_ne_zero]
  have hrank : 1 < Module.rank ℝ (Rn 2) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num [Rn, p666_l15, finrank_euclideanSpace_fin]
  exact (isPreconnected_sphere hrank 0 1).image e e.continuous.continuousOn

theorem Disk.compact (h : Disk S) : IsCompact (closure S) := by
  rcases h with ⟨e, rfl⟩
  rw [← e.image_closure, closure_ball _ one_ne_zero]
  exact (isCompact_closedBall (0 : Rn 2) 1).image e.continuous

/-- Enlarge the unit disk in the original coordinates, where a uniform
thickening of its compact closure still lies in the prescribed open set. -/
theorem Disk.collar (h : Disk S) (ho : IsOpen D) (hs : closure S ⊆ D) :
    ∃ V : Set (Rn 2), Disk V ∧ closure S ⊆ V ∧ closure V ⊆ D ∧ (V \ closure S).Nonempty := by
  rcases h with ⟨e, rfl⟩
  rw [← e.image_closure, closure_ball _ one_ne_zero] at hs ⊢
  obtain ⟨δ, hδ, hD⟩ := (isCompact_closedBall (0 : Rn 2) 1).exists_cthickening_subset_open
    (ho.preimage e.continuous) (image_subset_iff.mp hs)
  rw [cthickening_closedBall hδ.le zero_le_one] at hD
  have hr : 1 < δ + 1 := lt_add_of_pos_left _ hδ
  have hr₀ : 0 < δ + 1 := zero_lt_one.trans hr
  refine ⟨e '' ball 0 (δ + 1), ?_, image_mono (closedBall_subset_ball hr), ?_, ?_⟩
  · refine ⟨(Homeomorph.smulOfNeZero (δ + 1) hr₀.ne').trans e, ?_⟩
    change e '' ball 0 (δ + 1) = (e ∘ ((δ + 1) • ·)) '' ball (0 : Rn 2) 1
    rw [image_comp, Set.image_smul, smul_unitBall_of_pos hr₀]
  · rw [← e.image_closure, closure_ball _ hr₀.ne']
    exact image_subset_iff.mpr hD
  · rw [← image_sdiff e.injective, image_nonempty]
    obtain ⟨t, ht, ht'⟩ := exists_between hr
    obtain ⟨z, hz⟩ := exists_norm_eq (Rn 2) (zero_le_one.trans ht.le)
    refine ⟨z, ?_⟩
    rw [mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, hz]
    exact ⟨ht', ht.not_ge⟩

/-- For each pair of exterior points choose a collar missing both. Cutting
out the larger open disk retains its entire connected bank. -/
theorem Disk.remove (h : Disk S) (ho : IsOpen D) (hc : IsPreconnected D)
    (hs : closure S ⊆ D) : IsPreconnected (D \ closure S) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have avoid : closure S ⊆ D \ {x, y} := by
    intro z hz
    refine ⟨hs hz, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hx.2 hz
    · exact hy.2 hz
  obtain ⟨V, hV, hin, hout, _⟩ :=
    h.collar (ho.sdiff ((finite_singleton y).insert x).isClosed) avoid
  have hsub : V ⊆ D \ {x, y} := subset_closure.trans hout
  refine ⟨D \ V, sdiff_subset_sdiff_right hin,
    ⟨hx.1, fun h => (hsub h).2 (by simp)⟩, ⟨hy.1, fun h => (hsub h).2 (by simp)⟩, ?_⟩
  apply ConnectedAux.cut hc hV.openSet
  have hb : frontier V ⊆ D := fun _ hz => (hout (frontier_subset_closure hz)).1
  rw [inter_eq_self_of_subset_right hb]
  exact hV.bank

end Bruckner.ElementaryRealAnalysis.Chapter11.Wada
