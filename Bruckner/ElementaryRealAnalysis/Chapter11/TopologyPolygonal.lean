import Bruckner.ElementaryRealAnalysis.Chapter11.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Logic.Relation

/-! §11.3, Exercise 7 and Note 266. A chain is allowed zero segments at
coincident endpoints. No nonemptiness assumption is made on the open set. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Relation

variable {n : ℕ}

def exercise_11_3_7 (D : Set (Rn n)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ReflTransGen (fun u v => segment ℝ u v ⊆ D) x y

abbrev PolygonallyConnected (D : Set (Rn n)) := exercise_11_3_7 D

private theorem chainSubset {D : Set (Rn n)} {x y : Rn n} (hx : x ∈ D)
    (h : ReflTransGen (fun u v => segment ℝ u v ⊆ D) x y) :
    ∃ K, K ⊆ D ∧ x ∈ K ∧ y ∈ K ∧ IsPreconnected K := by
  induction h with
  | refl =>
    exact ⟨{x}, singleton_subset_iff.mpr hx, rfl, rfl, isPreconnected_singleton⟩
  | @tail u v _ huv ih =>
    obtain ⟨K, hK, hxK, huK, hc⟩ := ih
    exact ⟨K ∪ segment ℝ u v, union_subset hK huv, Or.inl hxK, Or.inr (right_mem_segment _ _ _),
      hc.union u huK (left_mem_segment ℝ u v) (convex_segment (𝕜 := ℝ) u v).isPreconnected⟩

private theorem polygonallyPreconnected {D : Set (Rn n)} (h : PolygonallyConnected D) :
    IsPreconnected D :=
  isPreconnected_of_forall_pair fun x hx y hy => chainSubset hx (h x hx y hy)

/-- The ordinary condition used in §11.10 agrees with the chain condition
on open sets: the points reachable from one point form a relatively clopen set. -/
theorem note_266 {D : Set (Rn n)} (hD : IsOpen D) :
    PolygonallyConnected D ↔ IsPreconnected D := by
  refine ⟨polygonallyPreconnected, ?_⟩
  intro hc x hx
  let A := {z ∈ D | ReflTransGen (fun u v => segment ℝ u v ⊆ D) x z}
  have ho : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨hz, hzx⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hD z hz
    exact ⟨r, hr, fun w hw => ⟨hsub hw, hzx.tail
      (((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hsub)⟩⟩
  have hrel : closure A ∩ D ⊆ A := by
    rintro z ⟨hz, hzD⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hD z hzD
    obtain ⟨w, hw, _, hwx⟩ := mem_closure_iff_nhds.mp hz _ (Metric.ball_mem_nhds z hr)
    exact ⟨hzD, hwx.tail
      (((convex_ball z r).segment_subset hw (Metric.mem_ball_self hr)).trans hsub)⟩
  have hreach : D ⊆ A :=
    hc.subset_of_closure_inter_subset ho ⟨x, hx, hx, .refl⟩ hrel
  exact fun _ hy => (hreach hy).2

abbrev PolygonalIffOrdinaryOnOpenSets := @note_266

theorem exercise_11_3_7_a :
    IsOpen (Metric.ball (0 : Rn 2) 1) ∧ PolygonallyConnected (Metric.ball (0 : Rn 2) 1) :=
  ⟨Metric.isOpen_ball, fun _ hx _ hy =>
    ReflTransGen.single ((convex_ball _ _).segment_subset hx hy)⟩

abbrev OpenUnitDiskIsPolygonallyConnected := exercise_11_3_7_a

private theorem separatesByHeight {D : Set (Rn 2)}
    (hn : ∀ z ∈ D, z 1 ≠ 0) (hp : ∃ z ∈ D, 0 < z 1) (hm : ∃ z ∈ D, z 1 < 0) :
    ¬ PolygonallyConnected D := by
  intro h
  obtain ⟨z, hz, hneg⟩ := hm
  have hcont : Continuous (fun z : Rn 2 => z 1) := PiLp.continuous_apply 2 _ _
  exact hneg.not_ge ((polygonallyPreconnected h).lt_of_ne hcont.continuousOn hn hp hz).le

theorem exercise_11_3_7_b :
    IsOpen {z : Rn 2 | 0 < z 0 * z 1} ∧
      ¬ PolygonallyConnected {z : Rn 2 | 0 < z 0 * z 1} := by
  have h₀ : Continuous (fun z : Rn 2 => z 0) := PiLp.continuous_apply 2 _ _
  have h₁ : Continuous (fun z : Rn 2 => z 1) := PiLp.continuous_apply 2 _ _
  refine ⟨isOpen_lt continuous_const (h₀.mul h₁), separatesByHeight ?_ ?_ ?_⟩
  · intro z hz he
    change 0 < z 0 * z 1 at hz
    simp [he] at hz
  · refine ⟨!₂[1, 1], ?_⟩
    change (0 : ℝ) < 1 * 1 ∧ 0 < (1 : ℝ)
    norm_num
  · refine ⟨!₂[-1, -1], ?_⟩
    change (0 : ℝ) < -1 * -1 ∧ (-1 : ℝ) < 0
    norm_num

abbrev OppositeOpenQuadrantsDisconnected := exercise_11_3_7_b

theorem exercise_11_3_7_c :
    IsOpen {z : Rn 2 | z 0 ^ 2 < |z 1|} ∧
      ¬ PolygonallyConnected {z : Rn 2 | z 0 ^ 2 < |z 1|} := by
  have h₀ : Continuous (fun z : Rn 2 => z 0) := PiLp.continuous_apply 2 _ _
  have h₁ : Continuous (fun z : Rn 2 => z 1) := PiLp.continuous_apply 2 _ _
  refine ⟨isOpen_lt (h₀.pow 2) h₁.abs, separatesByHeight ?_ ?_ ?_⟩
  · intro z hz he
    change z 0 ^ 2 < |z 1| at hz
    rw [he, abs_zero] at hz
    exact (sq_nonneg _).not_gt hz
  · refine ⟨!₂[0, 1], ?_⟩
    change (0 : ℝ) ^ 2 < |1| ∧ 0 < (1 : ℝ)
    norm_num
  · refine ⟨!₂[0, -1], ?_⟩
    change (0 : ℝ) ^ 2 < |-1| ∧ (-1 : ℝ) < 0
    norm_num

abbrev OppositeParabolicRegionsDisconnected := exercise_11_3_7_c

end Bruckner.ElementaryRealAnalysis.Chapter11
