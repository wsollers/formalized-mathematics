import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Bruckner.ElementaryRealAnalysis.Chapter11.TopologyPolygonal
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! §11.10. Comparison with the polygonal-arc definition of Exercise 11.3.7. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Metric Relation

abbrev p706_l17 := @exercise_11_3_7

abbrev PolygonalPathCriterion := @p706_l17

theorem exercise_11_10_1 {n : ℕ} {D : Set (Rn n)} (hd : IsOpen D) :
    (¬ ∃ U V, SeparateInEuclideanSpace D U V) ↔ PolygonallyConnected D :=
  (definition_11_50 D).symm.trans (note_266 hd).symm

abbrev OpenSetSeparationIffPolygonalConnectedness := @exercise_11_10_1

theorem p706_l20 (x : Rn 2) {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    ¬ IsOpen (closedBall x r) ∧
    ¬ IsOpen (range (fun t => (!₂[t, f t] : Rn 2))) ∧ ¬ IsOpen ParabolicBand := by
  let v := fun t : ℝ => (!₂[0, t] : Rn 2)
  have cv : Continuous v := ConnectedAux.pair.comp (continuous_const.prodMk continuous_id)
  refine ⟨?_, ?_, ?_⟩
  · intro ho
    obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := x)).mpr hr
    have hi : p ∈ interior (closedBall x r) := by
      rw [ho.interior_eq]
      exact sphere_subset_closedBall hp
    rw [interior_closedBall'] at hi
    exact (mem_ball.mp hi).ne (mem_sphere.mp hp)
  · intro ho
    have he : v ⁻¹' range (fun t => (!₂[t, f t] : Rn 2)) = {f 0} := by
      ext t
      constructor
      · rintro ⟨u, hu⟩
        have hu₀ : u = 0 := congrArg (fun p : Rn 2 => p 0) hu
        subst u
        exact (show f 0 = t from congrArg (fun p : Rn 2 => p 1) hu).symm
      · intro ht
        rw [show t = f 0 from ht]
        exact ⟨0, rfl⟩
    exact not_isOpen_singleton (f 0) (he ▸ ho.preimage cv)
  · intro ho
    have he : v ⁻¹' ParabolicBand = {0} := by
      ext t
      change ((0 : ℝ) ^ 2 ≤ t ∧ t ≤ 2 * (0 : ℝ) ^ 2) ↔ t = 0
      norm_num only [zero_pow, zero_mul]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
    exact not_isOpen_singleton (0 : ℝ) (he ▸ ho.preimage cv)

abbrev DiskGraphAndParabolicBandAreNotOpen := @p706_l20

theorem p706_l23 (x : Rn 2) (r : ℝ) : PolygonallyConnected (closedBall x r) :=
  fun _ hx _ hy => ReflTransGen.single ((convex_closedBall x r).segment_subset hx hy)

abbrev DisksArePolygonallyConnected := p706_l23

/-- The quarter point on a prospective first segment already violates the
upper parabola unless both coordinates at the other end are zero. -/
private theorem firstSegment {p : Rn 2} (h : segment ℝ (0 : Rn 2) p ⊆ ParabolicBand) :
    p = 0 := by
  have he := h (right_mem_segment ℝ 0 p)
  have hq := h (show (1 / 4 : ℝ) • p ∈ segment ℝ (0 : Rn 2) p from
    ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by simp⟩)
  have h₁ : p 0 ^ 2 ≤ p 1 := he.1
  have h₂ : 1 / 4 * p 1 ≤ 2 * (1 / 4 * p 0) ^ 2 := hq.2
  have hx : p 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (p 0)])
  have hy : p 1 = 0 := by rw [hx] at h₁ h₂; linarith
  calc
    p = !₂[p 0, p 1] := (ConnectedAux.eta p).symm
    _ = 0 := by rw [hx, hy]; exact ConnectedAux.eta (0 : Rn 2)

theorem p706_l24 :
    (∀ p : Rn 2, ReflTransGen (fun u v => segment ℝ u v ⊆ ParabolicBand) 0 p → p = 0) ∧
    ¬ PolygonallyConnected ParabolicBand := by
  have fixed : ∀ p : Rn 2, ReflTransGen (fun u v => segment ℝ u v ⊆ ParabolicBand) 0 p →
      p = 0 := by
    intro p h
    induction h with
    | refl => rfl
    | @tail u v _ huv ih =>
      subst u
      exact firstSegment huv
  refine ⟨fixed, ?_⟩
  intro h
  have h₀ : (0 : Rn 2) ∈ ParabolicBand := by
    change (0 : ℝ) ^ 2 ≤ 0 ∧ (0 : ℝ) ≤ 2 * 0 ^ 2
    norm_num
  have h₁ : (!₂[1, 1] : Rn 2) ∈ ParabolicBand := by
    change (1 : ℝ) ^ 2 ≤ 1 ∧ (1 : ℝ) ≤ 2 * 1 ^ 2
    norm_num
  exact one_ne_zero (α := ℝ) (congrArg (fun p : Rn 2 => p 0) (fixed _ (h _ h₀ _ h₁)))

abbrev NoPolygonalDepartureFromTheParabolicCusp := p706_l24

theorem p706_l23_graphs :
    (∃ f : ℝ → ℝ, Continuous f ∧ PolygonallyConnected (range fun x => (!₂[x, f x] : Rn 2))) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ ¬ PolygonallyConnected (range fun x => (!₂[x, f x] : Rn 2))) := by
  refine ⟨⟨fun _ => 0, continuous_const, ?_⟩, fun x => x ^ 2, continuous_id.pow 2, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    apply ReflTransGen.single
    rintro _ ⟨a, b, _, _, _, rfl⟩
    refine ⟨a * x + b * y, ?_⟩
    apply (CartesianCoordinateEquivalence 2).injective
    funext i
    fin_cases i
    · rfl
    · change (0 : ℝ) = a * 0 + b * 0
      ring
  · let G := range fun x : ℝ => (!₂[x, x ^ 2] : Rn 2)
    have sub : G ⊆ ParabolicBand := by
      rintro _ ⟨x, rfl⟩
      change x ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ 2 * x ^ 2
      exact ⟨le_rfl, by linarith [sq_nonneg x]⟩
    have h₀ : (0 : Rn 2) ∈ G := by
      refine ⟨0, ?_⟩
      change (!₂[0, (0 : ℝ) ^ 2] : Rn 2) = 0
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact ConnectedAux.eta (0 : Rn 2)
    have h₁ : (!₂[1, 1] : Rn 2) ∈ G := by
      refine ⟨1, ?_⟩
      change (!₂[1, (1 : ℝ) ^ 2] : Rn 2) = !₂[1, 1]
      rw [one_pow]
    intro h
    have path : ReflTransGen (fun u v => segment ℝ u v ⊆ ParabolicBand) 0 (!₂[1, 1] : Rn 2) :=
      ReflTransGen.mono (r := fun u v => segment ℝ u v ⊆ G)
        (fun _ _ hs => hs.trans sub) _ _ (h _ h₀ _ h₁)
    exact one_ne_zero (α := ℝ) (congrArg (fun p : Rn 2 => p 0) (p706_l24.1 _ path))

abbrev PolygonalAndNonpolygonalContinuousGraphs := p706_l23_graphs

end Bruckner.ElementaryRealAnalysis.Chapter11
