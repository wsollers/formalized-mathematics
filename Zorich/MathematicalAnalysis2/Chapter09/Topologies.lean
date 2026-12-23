import Zorich.MathematicalAnalysis2.Chapter09.Balls
import Zorich.MathematicalAnalysis2.Chapter09.Coordinates
import Mathlib.Topology.Bases

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace

variable {X : Type*} {n : ℕ}

-- PDF 26:27–42. Use families of sets to allow arbitrary index sets.
structure definition_9_2_1 (τ : Set (Set X)) : Prop where
  empty : ∅ ∈ τ
  whole : univ ∈ τ
  unions : ∀ A ⊆ τ, ⋃₀ A ∈ τ
  intersections : ∀ A ⊆ τ, A.Finite → ⋂₀ A ∈ τ

@[implicit_reducible]
def definition_9_2_1.toTopology {τ : Set (Set X)} (axioms : definition_9_2_1 τ) :
    TopologicalSpace X where
  IsOpen G := G ∈ τ
  isOpen_univ := axioms.whole
  isOpen_inter G H first second := by
    have sub : ({G,H} : Set (Set X)) ⊆ τ := by
      rintro _ (rfl | member)
      · exact first
      · rwa [mem_singleton_iff.mp member]
    simpa using axioms.intersections {G,H} sub ((finite_singleton _).insert _)
  isOpen_sUnion A family := axioms.unions A (fun _ member => family _ member)

theorem definition_9_2_1.ofTopology [TopologicalSpace X] :
    definition_9_2_1 {G : Set X | IsOpen G} :=
  ⟨isOpen_empty, isOpen_univ, fun _ sub => isOpen_sUnion fun _ member => sub member,
    fun _ sub finite => finite.isOpen_sInter fun _ member => sub member⟩

-- PDF 26:43–46 and 27:3–6. Apply both clauses of §9.1 Proposition 1.
def metricOpens (d : X → X → ℝ) : Set (Set X) :=
  {G | ∀ x ∈ G, ∃ r > 0, {y | d y x < r} ⊆ G}

theorem p026_l43 {d : X → X → ℝ} (metric : definition_9_1_1 d) :
    definition_9_2_1 (metricOpens d) := by
  letI := metric.toMetricSpace
  have opens : metricOpens d = {G : Set X | IsOpen G} := by
    ext G
    exact (definition_9_1_3 G).symm
  rw [opens]
  refine ⟨(p022_l28 (X := X)).2, (p022_l28 (X := X)).1, ?_, ?_⟩
  · intro A sub
    rw [sUnion_eq_iUnion]
    exact proposition_9_1_1_a (G := fun i : A => i.val) fun i => sub i.property
  · intro A sub finite
    haveI := finite.to_subtype
    rw [sInter_eq_iInter]
    exact proposition_9_1_1_b (G := fun i : A => i.val) fun i => sub i.property

-- PDF 27:8–15. A maximum square occurs in the sum, and bounding all
-- n squares by it gives the other inequality.
theorem p027_l13 (hn : 1 < n) (x y : Fin n → ℝ) :
    dist x y ≤ p019_l33 2 x y ∧ p019_l33 2 x y ≤ √(n : ℝ) * dist x y := by
  obtain ⟨⟨i, attained⟩, bound⟩ := p020_l18 (by omega) x y
  have lower : dist x y ^ 2 ≤ ∑ j, |x j - y j| ^ 2 := by
    rw [← attained]
    exact Finset.single_le_sum (fun j _ => sq_nonneg |x j - y j|) (Finset.mem_univ i)
  have upper : ∑ j, |x j - y j| ^ 2 ≤ (n : ℝ) * dist x y ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, dist x y ^ 2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (abs_nonneg _) (bound ⟨j,rfl⟩) _
      _ = _ := by simp
  rw [p019_l26]
  have small := Real.sqrt_le_sqrt lower
  have large := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_sq dist_nonneg] at small
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg] at large
  exact ⟨small,large⟩

-- PDF 27:16–19. In one direction retain the radius. In the other
-- divide it by √n so that the larger distance still stays below r.
theorem p027_l16 (hn : 1 < n) (a : Fin n → ℝ) {r : ℝ} (positive : 0 < r) :
    {x | p019_l33 2 x a < r} ⊆ ball a r ∧
    0 < r / √(n : ℝ) ∧ ball a (r / √(n : ℝ)) ⊆ {x | p019_l33 2 x a < r} := by
  have factor : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast show 0 < n by omega)
  refine ⟨fun x near => (p027_l13 hn x a).1.trans_lt near, div_pos positive factor, ?_⟩
  intro x near
  apply (p027_l13 hn x a).2.trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ factor).mp near

theorem example_9_2_1 (hn : 1 < n) :
    metricOpens (dist : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) = metricOpens (p019_l33 2) := by
  ext G
  constructor
  · intro opened a member
    obtain ⟨r, positive, inside⟩ := opened a member
    exact ⟨r, positive, (p027_l16 hn a positive).1.trans inside⟩
  · intro opened a member
    obtain ⟨r, positive, inside⟩ := opened a member
    obtain ⟨_, smaller, sub⟩ := p027_l16 hn a positive
    exact ⟨_, smaller, sub.trans inside⟩

-- PDF 27:5–7. Test the two distances on the opposite vertices of
-- the unit cube. Their values there are 1 and √n.
theorem p027_l05 (hn : 1 < n) :
    (dist : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) ≠ p019_l33 2 ∧
    metricOpens (dist : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) = metricOpens (p019_l33 2) := by
  refine ⟨?_, example_9_2_1 hn⟩
  intro same
  let x : Fin n → ℝ := fun _ => 1
  let y : Fin n → ℝ := fun _ => 0
  obtain ⟨⟨i, attained⟩, _⟩ := p020_l18 (by omega) x y
  have diagonal : (1 : ℝ) = √(n : ℝ) := by
    rw [same, p019_l26] at attained
    simpa [x, y] using attained
  have greater : (1 : ℝ) < √(n : ℝ) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
      (show (1 : ℝ) < (n : ℝ) by exact_mod_cast hn)
  exact greater.ne diagonal

-- PDF 27:22–27. A metric on two points separates them by a ball,
-- whereas the indiscrete topology cannot separate them.
theorem p027_l22 :
    ∃ τ : Set (Set Bool), definition_9_2_1 τ ∧ ∀ d, definition_9_1_1 d → metricOpens d ≠ τ := by
  let τ := {G : Set Bool | @IsOpen Bool ⊤ G}
  refine ⟨τ, @definition_9_2_1.ofTopology Bool ⊤, ?_⟩
  intro d metric equality
  letI := metric.toMetricSpace
  have positive : 0 < dist true false := dist_pos.mpr (by decide)
  let G := ball false (dist true false)
  have opened : G ∈ metricOpens d := (definition_9_1_3 G).mp (p022_l29 _ _)
  rw [equality] at opened
  rcases (TopologicalSpace.isOpen_top_iff G).mp opened with empty | whole
  · exact (show G.Nonempty from ⟨false, mem_ball_self positive⟩).ne_empty empty
  · have inside : true ∈ G := whole.symm ▸ mem_univ _
    exact lt_irrefl _ (mem_ball.mp inside)

-- PDF 27:28–30. Open sets are exactly the members of the specified
-- family. A closed set is the complement of an open set.
theorem definition_9_2_2 {τ : Set (Set X)} (axioms : definition_9_2_1 τ) (G : Set X) :
    letI := axioms.toTopology
    (IsOpen G ↔ G ∈ τ) ∧ (IsClosed G ↔ ∃ U ∈ τ, G = Uᶜ) := by
  letI := axioms.toTopology
  refine ⟨Iff.rfl, fun closed => ⟨_, closed.isOpen_compl, (compl_compl G).symm⟩, ?_⟩
  rintro ⟨U, opened, rfl⟩
  exact (show IsOpen U from opened).isClosed_compl

-- PDF 27:35–37. A cover by basis members is exactly a choice of
-- one contained basis member about every point.
theorem definition_9_2_3 [TopologicalSpace X] (B : Set (Set X)) :
    IsTopologicalBasis B ↔ (∀ U ∈ B, IsOpen U) ∧ ∀ G : Set X, IsOpen G → ∃ A ⊆ B, G = ⋃₀ A := by
  constructor
  · exact fun basis => ⟨fun _ member => basis.isOpen member, fun _ => basis.open_eq_sUnion⟩
  · rintro ⟨opened, covers⟩
    refine isTopologicalBasis_of_isOpen_of_nhds opened ?_
    intro x G member openG
    obtain ⟨A, sub, rfl⟩ := covers G openG
    obtain ⟨U, included, inside⟩ := mem_sUnion.mp member
    exact ⟨U, sub included, inside, subset_sUnion_of_mem included⟩

section Balls

variable (X : Type*) [MetricSpace X]

def positiveBalls : Set (Set X) := {U | ∃ a : X, ∃ r > 0, U = ball a r}

def rationalBalls : Set (Set X) :=
  {U | ∃ a : X, ∃ r : ℚ, 0 < r ∧ U = ball a (r : ℝ)}

-- PDF 27:38–40. Every point of G has a ball contained in G.
theorem example_9_2_2 : IsTopologicalBasis (positiveBalls X) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨a, r, _, rfl⟩
    exact p022_l29 a r
  · intro x G inside opened
    obtain ⟨r, positive, sub⟩ := (definition_9_1_3 G).mp opened x inside
    exact ⟨_, ⟨x,r,positive,rfl⟩, mem_ball_self positive, sub⟩

-- PDF 27:40–41. Shrink the positive radius to a positive rational.
theorem p027_l40 : IsTopologicalBasis (rationalBalls X) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨a, r, _, rfl⟩
    exact p022_l29 a r
  · intro x G inside opened
    obtain ⟨r, positive, sub⟩ := (definition_9_1_3 G).mp opened x inside
    obtain ⟨q, lower, upper⟩ := exists_rat_btwn positive
    exact ⟨_, ⟨x,q, by exact_mod_cast lower,rfl⟩, mem_ball_self lower,
      (ball_subset_ball upper.le).trans sub⟩

end Balls

-- PDF 27:42. From the base alone recover every open set by unions.
theorem p027_l42 [TopologicalSpace X] {B : Set (Set X)} (basis : IsTopologicalBasis B) :
    {G : Set X | IsOpen G} = {G | ∃ A ⊆ B, G = ⋃₀ A} := by
  ext G
  exact basis.open_iff_eq_sUnion

-- PDF 27:43–44. Adjoin one open ray to the ball base on the real
-- line. Distinct endpoints yield distinct bases, as balls are bounded.
theorem p027_l43 :
    ∃ bases : ℝ → Set (Set ℝ), Function.Injective bases ∧ ∀ r, IsTopologicalBasis (bases r) := by
  refine ⟨fun r => insert (Ioi r) (positiveBalls ℝ), ?_, ?_⟩
  · intro r s same
    dsimp only at same
    have member : Ioi r ∈ insert (Ioi s) (positiveBalls ℝ) := by
      rw [← same]
      exact mem_insert _ _
    rcases member with equality | ⟨a,t,_,equality⟩
    · exact Ioi_injective equality
    · let x := max r (a+t) + 1
      have large : x ∈ Ioi r := (le_max_left r (a+t)).trans_lt (lt_add_one _)
      rw [equality, mem_ball, Real.dist_eq] at large
      have bound : a+t < x := (le_max_right r (a+t)).trans_lt (lt_add_one _)
      linarith [le_abs_self (x-a)]
  · intro r
    refine (example_9_2_2 ℝ).of_isOpen_of_subset ?_ (subset_insert _ _)
    rintro U (rfl | member)
    · exact isOpen_Ioi
    · exact (example_9_2_2 ℝ).isOpen member

abbrev TopologyAxioms := @definition_9_2_1
abbrev MetricTopology := @p026_l43
abbrev MaximumAndEuclideanBounds := @p027_l13
abbrev ConcentricBallInclusions := @p027_l16
abbrev SameCoordinateTopology := @example_9_2_1
abbrev DistinctMetricsSameOpens := @p027_l05
abbrev NonmetrizableTopology := @p027_l22
abbrev OpenAndClosedSets := @definition_9_2_2
abbrev BaseByUnions := @definition_9_2_3
abbrev PositiveBallBase := @example_9_2_2
abbrev RationalRadiusBase := @p027_l40
abbrev RecoverOpenSets := @p027_l42
abbrev DistinctBases := @p027_l43

end
end Zorich.MathematicalAnalysis2.Chapter09
