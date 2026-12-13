import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic

/-! §11.10, Exercise 7. Hubbard's island and expanding canals (Figure 6 of
the cited article), not his separate assertion about pendulum basins.
At a finite stage a pond with its non-looping canals has one connected bank.
The approximation hypothesis allows different ponds to take turns. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Metric

private theorem landAfterDigging {D : Set (Rn 2)} (hc : IsPreconnected D)
    (U : Fin 3 → Set (Rn 2)) (ho : ∀ i, IsOpen (U i)) (hin : ∀ i, closure (U i) ⊆ D)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hb : ∀ i, IsPreconnected (frontier (U i))) :
    IsPreconnected (D \ ⋃ i, U i) := by
  have aux (J : Set (Fin 3)) (hj : J.Finite) : IsPreconnected (D \ ⋃ i ∈ J, U i) := by
    induction J, hj using Set.Finite.induction_on with
    | empty => simpa using hc
    | @insert i J hi _ ih =>
      have hsub : frontier (U i) ⊆ D \ ⋃ j ∈ J, U j := by
        intro x hx
        refine ⟨hin i (frontier_subset_closure hx), ?_⟩
        rintro h
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
        have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        exact Set.disjoint_left.mp ((hd i j hne).closure_left (ho j))
          (frontier_subset_closure hx) hxj
      have bank : IsPreconnected ((D \ ⋃ j ∈ J, U j) ∩ frontier (U i)) := by
        rw [inter_eq_self_of_subset_right hsub]
        exact hb i
      have he : (D \ ⋃ j ∈ insert i J, U j) = (D \ ⋃ j ∈ J, U j) \ U i := by
        rw [biUnion_insert]
        ext x
        simp only [mem_sdiff, mem_union, not_or]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
      rw [he]
      exact ConnectedAux.cut ih (ho i) bank
  simpa using aux univ (finite_univ : (Set.univ : Set (Fin 3)).Finite)

theorem exercise_11_10_7 (D : Set (Rn 2)) (hk : IsCompact D) (hc : IsPreconnected D)
    (U : ℕ → Fin 3 → Set (Rn 2))
    (ho : ∀ k i, IsOpen (U k i)) (hin : ∀ k i, U k i ⊆ D)
    (hd : ∀ k i j, i ≠ j → Disjoint (U k i) (U k j))
    (hb : ∀ k i, IsPreconnected (frontier (U k i)))
    (hg : ∀ i, Monotone (fun k => U k i))
    (hnear : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x ∈ D \ (⋃ j, U k j),
      ∃ y ∈ U k i, dist x y < ε) :
    let K := fun k => D \ ⋃ i, U k i
    Antitone K ∧ (∀ k, IsCompact (K k) ∧ IsPreconnected (K k)) ∧
    (∀ i, frontier (⋃ k, U k i) = ⋂ k, K k) ∧ IsPreconnected (⋂ k, K k) := by
  intro K
  have decrease : Antitone K := by
    intro k l h x hx
    refine ⟨hx.1, ?_⟩
    intro hxk
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxk
    exact hx.2 (mem_iUnion.mpr ⟨i, hg i h hi⟩)
  have compact (k : ℕ) : IsCompact (K k) :=
    hk.of_isClosed_subset (hk.isClosed.sdiff (isOpen_iUnion (ho k))) sdiff_subset
  have connected (k : ℕ) : IsPreconnected (K k) :=
    landAfterDigging hc (U k) (ho k) (fun i => closure_minimal (hin k i) hk.isClosed) (hd k) (hb k)
  refine ⟨decrease, fun k => ⟨compact k, connected k⟩, ?_,
    exercise_11_10_6 decrease compact connected⟩
  intro i
  rw [(isOpen_iUnion (fun k => ho k i)).frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hout⟩
    apply mem_iInter.mpr
    intro k
    refine ⟨closure_minimal (iUnion_subset fun l => hin l i) hk.isClosed hx, ?_⟩
    intro hxk
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxk
    by_cases he : i = j
    · subst j
      exact hout (mem_iUnion.mpr ⟨k, hxj⟩)
    have dis : Disjoint (⋃ l, U l i) (U k j) := by
      apply Set.disjoint_left.mpr
      intro z hz hzj
      obtain ⟨l, hzl⟩ := mem_iUnion.mp hz
      exact Set.disjoint_left.mp (hd (max l k) i j he)
        (hg i (le_max_left l k) hzl) (hg j (le_max_right l k) hzj)
    exact Set.disjoint_left.mp (dis.closure_left (ho k j)) hx hxj
  · intro hx
    constructor
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨k, h⟩ := hnear i ε hε
      obtain ⟨y, hy, hxy⟩ := h x (mem_iInter.mp hx k)
      exact ⟨y, mem_iUnion.mpr ⟨k, hy⟩, hxy⟩
    · intro hi
      obtain ⟨k, hkx⟩ := mem_iUnion.mp hi
      exact (mem_iInter.mp hx k).2 (mem_iUnion.mpr ⟨i, hkx⟩)

abbrev HubbardDryLandIsTheConnectedCommonBoundary := exercise_11_10_7

/-- For a round island with the ponds strictly inside it the shore survives
every finite stage. Thus the conclusion about connectedness holds, but the
claim that the boundary has no arcs does not describe this construction. -/
theorem p705_l14_corrected (U : ℕ → Fin 3 → Set (Rn 2))
    (ho : ∀ k i, IsOpen (U k i)) (hin : ∀ k i, U k i ⊆ ball 0 1)
    (hd : ∀ k i j, i ≠ j → Disjoint (U k i) (U k j))
    (hb : ∀ k i, IsPreconnected (frontier (U k i)))
    (hg : ∀ i, Monotone (fun k => U k i))
    (hnear : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x ∈ closedBall (0 : Rn 2) 1 \ (⋃ j, U k j),
      ∃ y ∈ U k i, dist x y < ε) :
    ∃ B : Set (Rn 2), (∀ i, frontier (⋃ k, U k i) = B) ∧ IsPreconnected B ∧
      sphere 0 1 ⊆ B ∧
      ∃ g : ℝ → Rn 2, Continuous g ∧ Function.Injective g ∧ MapsTo g (Icc 0 1) B := by
  let B := ⋂ k, closedBall (0 : Rn 2) 1 \ (⋃ i, U k i)
  obtain ⟨_, _, he, hc⟩ := exercise_11_10_7 (closedBall 0 1) (isCompact_closedBall _ _)
    (exercise_11_10_2_i _ _) U ho (fun k i => (hin k i).trans ball_subset_closedBall)
    hd hb hg hnear
  have shore : sphere 0 1 ⊆ B := by
    intro p hp
    apply mem_iInter.mpr
    intro k
    refine ⟨sphere_subset_closedBall hp, ?_⟩
    intro hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact (mem_ball.mp (hin k i hi)).ne (mem_sphere.mp hp)
  refine ⟨B, he, hc, shore, fun t => !₂[t, Real.sqrt (1 - t ^ 2)],
    by simpa only [Function.comp_def, Pi.sub_apply, Pi.pow_apply, id_eq] using ConnectedAux.pair.comp
         (continuous_id.prodMk ((continuous_const (y := (1 : ℝ))).sub (continuous_id.pow 2)).sqrt),
    fun _ _ h => congrArg (fun p : Rn 2 => p 0) h, ?_⟩
  intro t ht
  apply shore
  rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change t ^ 2 + Real.sqrt (1 - t ^ 2) ^ 2 = (1 : ℝ) ^ 2
  rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
  ring

abbrev RoundIslandBoundaryIsConnectedAndContainsAShoreArc := p705_l14_corrected

end Bruckner.ElementaryRealAnalysis.Chapter11
