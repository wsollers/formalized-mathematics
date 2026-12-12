import Abbott.UnderstandingAnalysis.Chapter04.Applications
import Abbott.UnderstandingAnalysis.Chapter04.Oscillation
import Abbott.UnderstandingAnalysis.Chapter03.Category
import Mathlib.Topology.Order.LeftRightLim

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Chapter03 Function
variable {f : ℝ → ℝ} {A : Set ℝ} {x α β : ℝ}

theorem theorem_P152L009 : discontinuities dirichlet = univ ∧ discontinuities (mix id (fun _ => 0)) = {0}ᶜ ∧
    discontinuities thomae = RationalPoints := by
  refine ⟨eq_univ_of_forall theorem_P124L025,?_,?_⟩
  · ext x; exact not_congr (theorem_P125L022 x)
  · ext x; exact (not_congr (theorem_P126L036 x)).trans not_not
abbrev ThreeDiscontinuitySets := @theorem_P152L009

theorem definition_4_6_1 : (MonotoneOn f A ∨ AntitoneOn f A) ↔
    (∀ x ∈ A, ∀ y ∈ A, x < y → f x ≤ f y) ∨ (∀ x ∈ A, ∀ y ∈ A, x < y → f y ≤ f x) := by
  constructor
  · exact fun h => h.imp (fun m _ a _ b e => m a b e.le) (fun m _ a _ b e => m a b e.le)
  · exact fun h => h.imp (fun m x a y b e => e.eq_or_lt.elim (fun t => by rw [t]) (m _ a _ b))
      (fun m x a y b e => e.eq_or_lt.elim (fun t => by rw [t]) (m _ a _ b))
abbrev Monotonicity := @definition_4_6_1

theorem definition_4_6_2 (L : ℝ) : Tendsto f (𝓝[A ∩ Ioi x] x) (𝓝 L) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃y⦄, y ∈ A ∩ Ioi x → |y-x| < δ → |f y-L| < ε :=
  exercise_4_2_10_a _ _ _ _
abbrev RightLimit := @definition_4_6_2

theorem exercise_4_6_3 (L : ℝ) : Tendsto f (𝓝[A ∩ Iio x] x) (𝓝 L) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃y⦄, y ∈ A ∩ Iio x → |y-x| < δ → |f y-L| < ε :=
  exercise_4_2_10_a _ _ _ _
abbrev LeftLimit := @exercise_4_6_3

theorem theorem_4_6_3 (L : ℝ) : Tendsto f (𝓝[A \ {x}] x) (𝓝 L) ↔
    Tendsto f (𝓝[A ∩ Iio x] x) (𝓝 L) ∧ Tendsto f (𝓝[A ∩ Ioi x] x) (𝓝 L) := by
  rw [← tendsto_sup,← nhdsWithin_union,← inter_union_distrib_left,show Iio x ∪ Ioi x = {x}ᶜ by ext y; exact (show y ≠ x ↔ y < x ∨ x < y from ne_iff_lt_or_gt).symm]
  rfl
abbrev OneSidedCriterion := @theorem_4_6_3

theorem exercise_4_6_4 (L : ℝ) (hl : Tendsto f (𝓝[A ∩ Iio x] x) (𝓝 L)) (hr : Tendsto f (𝓝[A ∩ Ioi x] x) (𝓝 L)) :
    Tendsto f (𝓝[A \ {x}] x) (𝓝 L) := (theorem_4_6_3 _).mpr ⟨hl,hr⟩
abbrev OneSidedProof := @exercise_4_6_4

def jump (f : ℝ → ℝ) (x : ℝ) := ∃ a b, Tendsto f (𝓝[<] x) (𝓝 a) ∧ Tendsto f (𝓝[>] x) (𝓝 b) ∧ a ≠ b
def removable (f : ℝ → ℝ) (x : ℝ) := ∃ a, Tendsto f (𝓝[≠] x) (𝓝 a) ∧ a ≠ f x
def essential (f : ℝ → ℝ) (x : ℝ) := (¬ ∃ a, Tendsto f (𝓝[≠] x) (𝓝 a)) ∧ ¬ jump f x

theorem theorem_P153L019 : x ∈ discontinuities f ↔ removable f x ∨ jump f x ∨ essential f x := by
  change ¬ ContinuousAt f x ↔ _
  rw [continuousAt_iff_punctured_nhds]
  constructor
  · intro h
    by_cases hj : jump f x
    · exact Or.inr (Or.inl hj)
    by_cases ht : ∃ a, Tendsto f (𝓝[≠] x) (𝓝 a)
    · obtain ⟨a,ha⟩ := ht; exact Or.inl ⟨a,ha,fun e => h (e ▸ ha)⟩
    exact Or.inr (Or.inr ⟨ht,hj⟩)
  · rintro (⟨a,ha,e⟩|⟨a,b,ha,hb,e⟩|⟨h,_⟩) k
    · exact e (tendsto_nhds_unique ha k)
    · rw [← nhdsLT_sup_nhdsGT,tendsto_sup] at k
      exact e ((tendsto_nhds_unique ha k.1).trans (tendsto_nhds_unique k.2 hb))
    · exact h ⟨_,k⟩
abbrev DiscontinuityTypes := @theorem_P153L019

theorem exercise_4_6_5 (h : Monotone f ∨ Antitone f) : x ∈ discontinuities f ↔ jump f x := by
  refine ⟨fun hx => ?_,fun hj => theorem_P153L019.mpr (Or.inr (Or.inl hj))⟩
  rcases h with h|h <;> exact ⟨_,_,h.tendsto_leftLim x,h.tendsto_rightLim x,
    fun he => hx (h.continuousAt_iff_leftLim_eq_rightLim.mpr he)⟩
abbrev MonotoneJumps := @exercise_4_6_5

theorem exercise_4_6_6 (h : Monotone f ∨ Antitone f) : (discontinuities f).Countable ∧
    ∃ S : Set ℚ, Nonempty (discontinuities f ≃ S) := by
  have hc : (discontinuities f).Countable :=
    h.elim Monotone.countable_not_continuousAt Antitone.countable_not_continuousAt
  haveI := hc.to_subtype
  obtain ⟨u,hu⟩ := exists_injective_nat (discontinuities f)
  have hin : Injective (fun x => (u x : ℚ)) := Nat.cast_injective.comp hu
  exact ⟨hc,_,⟨Equiv.ofInjective _ hin⟩⟩
abbrev RationalBijection := @exercise_4_6_6

theorem definition_4_6_4 : FSigma A ↔ ∃ g : ℕ → Set ℝ, (∀ n, IsClosed (g n)) ∧ A = ⋃ n, g n :=
  (Chapter03.definition_3_5_1 A).1
abbrev CountableClosedUnion := @definition_4_6_4

def alphaContinuous (f : ℝ → ℝ) (α x : ℝ) :=
  ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, dist (f y) (f z) < α
def bad (f : ℝ → ℝ) (α : ℝ) := {x | ¬ alphaContinuous f α x}

theorem definition_4_6_5 : alphaContinuous f α x ↔ ∃ δ > 0, ∀ y ∈ Ioo (x-δ) (x+δ),
    ∀ z ∈ Ioo (x-δ) (x+δ), |f y-f z| < α := by
  simp only [← Real.ball_eq_Ioo,← Real.dist_eq]
  constructor
  · rintro ⟨U,hu,hx,h⟩
    obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp hu x hx
    exact ⟨d,hd,fun y hy z hz => h y (hs hy) z (hs hz)⟩
  · rintro ⟨d,hd,h⟩; exact ⟨_,isOpen_ball,mem_ball_self hd,h⟩
abbrev LocalOscillation := @definition_4_6_5

theorem exercise_4_6_8 (f : ℝ → ℝ) (α : ℝ) : IsClosed (bad f α) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hu,hx,h⟩ := not_not.mp (show ¬ ¬ alphaContinuous f α x from hx)
  exact mem_of_superset (hu.mem_nhds hx) (fun y hy hn => hn ⟨U,hu,hy,h⟩)
abbrev ClosedOscillationSet := @exercise_4_6_8

theorem exercise_4_6_9 (h : α < β) : bad f β ⊆ bad f α := by
  rintro x hx ⟨U,hu,hx',ht⟩
  exact hx ⟨U,hu,hx',fun y hy z hz => (ht y hy z hz).trans h⟩
abbrev OscillationInclusion := @exercise_4_6_9

theorem exercise_4_6_10 (h : 0 < α) : bad f α ⊆ discontinuities f := by
  intro x hx hc
  obtain ⟨δ,hd,ht⟩ := Metric.continuousAt_iff.mp hc (α/2) (by positivity)
  apply hx
  refine ⟨ball x δ,isOpen_ball,mem_ball_self hd,fun y hy z hz => ?_⟩
  linarith [dist_triangle_right (f y) (f z) (f x),ht (mem_ball.mp hy),ht (mem_ball.mp hz)]
abbrev ContinuousSmallOscillation := @exercise_4_6_10

theorem exercise_4_6_11 (f : ℝ → ℝ) : discontinuities f = ⋃ n : ℕ, bad f (1/(n+1:ℝ)) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => exercise_4_6_10 (by positivity))
  by_contra h
  apply hx
  refine Metric.continuousAt_iff.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he)).exists
  obtain ⟨U,hu,hx,ht⟩ := not_not.mp (show ¬ ¬ alphaContinuous f (1/(n+1:ℝ)) x from
    fun k => h (mem_iUnion.mpr ⟨n,k⟩))
  obtain ⟨δ,hd,hs⟩ := Metric.isOpen_iff.mp hu x hx
  exact ⟨δ,hd,fun y hy => (ht y (hs hy) x hx).trans hn⟩
abbrev OscillationUnion := @exercise_4_6_11

theorem theorem_4_6_6 (f : ℝ → ℝ) : FSigma (discontinuities f) :=
  definition_4_6_4.mpr ⟨_,fun _ => exercise_4_6_8 _ _,exercise_4_6_11 f⟩
abbrev DiscontinuitiesAreFSigma := @theorem_4_6_6

theorem exercise_4_6_7_a : FSigma (univ : Set ℝ) ∧ FSigma ({0}ᶜ : Set ℝ) ∧ FSigma RationalPoints := by
  rw [← theorem_P152L009.1,← theorem_P152L009.2.1,← theorem_P152L009.2.2]
  exact ⟨theorem_4_6_6 _,theorem_4_6_6 _,theorem_4_6_6 _⟩
abbrev ThreeFSigmaSets := @exercise_4_6_7_a

theorem theorem_P155L019 : ¬ ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ x ∈ RationalPoints := by
  rintro ⟨g,hg⟩
  apply Chapter03.exercise_3_5_6.1
  have e : discontinuities g = {x | Irrational x} := by ext x; exact not_congr (hg x)
  rw [← e]; exact theorem_4_6_6 _
abbrev NoReverseThomae := @theorem_P155L019

end Abbott.UnderstandingAnalysis.Chapter04
