import Zorich.MathematicalAnalysis1.Chapter07.Limits

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Filter Set Topology Bornology Metric
variable {m n : ℕ} {a : Point m} {A : Point n} {E : Set (Point m)}
  {f : Point m → Point n}

-- 438:39-41 notation Puncture | Delete the center from an open neighborhood.
abbrev p438_l41 (a : Point m) (U : Set (Point m)) := U \ {a}

-- 438:42-42 notation RelativeNeighborhoods | Intersect the domain with each open neighborhood.
theorem p438_l42 (E : Set (Point m)) (a : Point m) :
    (𝓝[E] a).HasBasis (definition_7_1_4 a) (fun U => E ∩ U) := by
  simpa only [show definition_7_1_4 a = (fun U => IsOpen U ∧ a ∈ U) from rfl, and_comm, inter_comm] using nhdsWithin_basis_open a E

-- 438:43-43 notation DeletedRelativeNeighborhoods | Intersect with the deleted open neighborhood for the punctured relative filter.
theorem p438_l43 (E : Set (Point m)) (a : Point m) :
    (𝓝[E \ {a}] a).HasBasis (definition_7_1_4 a) (fun U => E ∩ p438_l41 a U) := by
  have eq : (fun U => E ∩ p438_l41 a U) = (fun U => (E \ {a}) ∩ U) := by
    funext U
    ext
    simp [p438_l41,and_assoc,and_left_comm,and_comm]
  rw [eq]
  exact p438_l42 _ _

-- 438:44-44 notation DeletedBase | The ambient approach filter uses deleted neighborhoods.
theorem p438_l44 (a : Point m) :
    (𝓝[≠] a).HasBasis (definition_7_1_4 a) (p438_l41 a) := by
  simpa [show p438_l41 a = (fun U => U ∩ {a}ᶜ) from rfl,Set.sdiff_eq] using p438_l43 univ a

-- 438:45-46 notation InfinityBase | Complements of positive open balls at any fixed center generate approach to infinity.
theorem p438_l45 (a : Point m) :
    (cobounded (Point m)).HasBasis (fun r : ℝ => 0 < r) (fun r => (ball a r)ᶜ) := by
  refine hasBasis_iff.mpr fun S => ?_
  rw [(hasBasis_cobounded_compl_ball a).mem_iff]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨max r 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      (compl_subset_compl.mpr (ball_subset_ball (le_max_left r 1))).trans h⟩
  exact fun ⟨r,_,h⟩ => ⟨r,trivial,h⟩

-- 438:47-48 notation ProperRelativeApproach | The punctured base is proper exactly at a limit point of the domain.
theorem p438_l47 : (𝓝[E \ {a}] a).NeBot ↔ AccPt a (𝓟 E) :=
  accPt_principal_iff_nhdsWithin.symm

-- 438:49-50 notation RelativeInfinity | Removing balls from E gives a proper base precisely when E is unbounded.
theorem p438_l49 (E : Set (Point m)) (a : Point m) :
    (cobounded (Point m) ⊓ 𝓟 E).HasBasis (fun r : ℝ => 0 < r) (fun r => E \ ball a r) ∧
    ((cobounded (Point m) ⊓ 𝓟 E).NeBot ↔ ¬ IsBounded E) := by
  refine ⟨by simpa only [sdiff_eq, inter_comm] using (p438_l45 a).inf_principal E,?_⟩
  rw [inf_principal_neBot_iff,isBounded_def]
  constructor
  · intro h k
    obtain ⟨x,hx,hy⟩ := h _ k
    exact hx hy
  intro h U k
  by_contra d
  exact h (mem_of_superset k fun x hx he => d ⟨x,hx,he⟩)

-- 439:4-21 formula RelativeVectorLimit | At an accumulation point, test each target tolerance on a deleted relative neighborhood.
theorem p439_l04 (_ : AccPt a (𝓟 E)) : Tendsto f (𝓝[E \ {a}] a) (𝓝 A) ↔
    ∀ ε > 0, ∃ U, definition_7_1_4 a U ∧ ∀ x ∈ E ∩ p438_l41 a U, dist (f x) A < ε := by
  simp only [Metric.tendsto_nhds,(p438_l43 E a).eventually_iff]

-- 439:22-40 formula DeletedEpsilonDelta | Source and target use their respective dimensions; the source excludes zero distance.
theorem p439_l22 (_ : AccPt a (𝓟 E)) : Tendsto f (𝓝[E \ {a}] a) (𝓝 A) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < dist x a → dist x a < δ → dist (f x) A < ε := by
  simp only [Metric.tendsto_nhdsWithin_nhds,Set.mem_sdiff,mem_singleton_iff,dist_pos,and_imp]

-- 439:41-56 formula LimitOutsideBalls | Each tolerance can exclude a different open ball, including its exterior boundary in the test.
theorem p439_l41 : Tendsto f (cobounded (Point m)) (𝓝 A) ↔
    ∀ ε > 0, ∃ c : Point m, ∃ r > 0, ∀ x ∉ ball c r, dist (f x) A < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · exact fun h ε e => ⟨0,(p438_l45 0).eventually_iff.mp (h ε e)⟩
  intro h ε e
  obtain ⟨c,r,p,u⟩ := h ε e
  exact (p438_l45 c).eventually_iff.mpr ⟨r,p,u⟩

-- 439:57-59 definition EscapeToInfinity | Escaping to infinity means the image of a base member avoids any prescribed target ball.
theorem p439_l57 {X : Type*} (B : FilterBasis X) (g : X → Point n) :
    Tendsto g B.filter (cobounded (Point n)) ↔
    ∀ c : Point n, ∀ r > 0, ∃ U ∈ B, g '' U ⊆ (ball c r)ᶜ := by
  simp_rw [Set.image_subset_iff]
  exact ⟨fun h c => (B.hasBasis.tendsto_iff (p438_l45 c)).mp h,
    fun h => (B.hasBasis.tendsto_iff (p438_l45 0)).mpr (h 0)⟩

-- 439:60-65 example ProjectionLimit | Each coordinate tends to the corresponding coordinate at any finite point.
theorem example_7_2_1 (i : Fin m) (a : Point m) :
    Tendsto (fun x : Point m => x i) (𝓝[≠] a) (𝓝 (a i)) :=
  (p437_l29.mp (show Tendsto id (𝓝[≠] a) (𝓝 a) from
    tendsto_id.mono_left nhdsWithin_le_nhds)) i

private lemma axisEscape (i : Fin m) :
    Tendsto (fun t : ℝ => EuclideanSpace.single i t) atTop (cobounded (Point m)) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop_mono _ tendsto_id
  intro t
  simpa [Real.norm_eq_abs] using le_abs_self t

-- 439:66-67 example ProjectionAtInfinity | In dimension above one, the projection has neither a finite limit nor magnitude escape: use its own and a different axis.
theorem example_7_2_1_infinity (hm : 1 < m) (i : Fin m) :
    (¬∃ a, Tendsto (fun x : Point m => x i) (cobounded (Point m)) (𝓝 a)) ∧
    ¬ Tendsto (fun x : Point m => x i) (cobounded (Point m)) (cobounded ℝ) := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨j,hj⟩ := exists_ne i
  constructor
  · rintro ⟨a,h⟩
    apply not_tendsto_nhds_of_tendsto_atTop (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id) a
    change Tendsto (fun x : ℝ => x) atTop (𝓝 a)
    simpa [Function.comp_def,id_def] using h.comp (axisEscape i)
  intro h
  have t := tendsto_norm_atTop_iff_cobounded.mpr (h.comp (axisEscape j))
  obtain ⟨x,hx⟩ := (t.eventually (eventually_gt_atTop 0)).exists
  simpa [Function.comp_def,hj,hj.symm] using hx

-- 439:68-76 example SumOfSquaresEscape | The sum of coordinate squares tends to positive infinity and hence escapes all balls.
theorem example_7_2_1_squares (m : ℕ) :
    Tendsto (fun x : Point m => ∑ i, (x i)^2) (cobounded (Point m)) atTop ∧
    Tendsto (fun x : Point m => ∑ i, (x i)^2) (cobounded (Point m)) (cobounded ℝ) := by
  have h : Tendsto (fun x : Point m => ∑ i, (x i)^2) (cobounded (Point m)) atTop := by
    simp_rw [← EuclideanSpace.real_norm_sq_eq]
    exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop
  exact ⟨h,tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono
    (fun x => by rw [Real.norm_eq_abs]; exact le_abs_self _) h)⟩

abbrev Puncture := @p438_l41
abbrev RelativeNeighborhoods := @p438_l42
abbrev DeletedRelativeNeighborhoods := @p438_l43
abbrev DeletedBase := @p438_l44
abbrev InfinityBase := @p438_l45
abbrev ProperRelativeApproach := @p438_l47
abbrev RelativeInfinity := @p438_l49
abbrev RelativeVectorLimit := @p439_l04
abbrev DeletedEpsilonDelta := @p439_l22
abbrev LimitOutsideBalls := @p439_l41
abbrev EscapeToInfinity := @p439_l57
abbrev ProjectionLimit := @example_7_2_1
abbrev ProjectionAtInfinity := @example_7_2_1_infinity
abbrev SumOfSquaresEscape := @example_7_2_1_squares

end
end Zorich.MathematicalAnalysis1.Chapter07
