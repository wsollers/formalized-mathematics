import Mathlib.Topology.Separation.Lemmas
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Contour
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Stability

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 AppendixB Set Metric Filter
open scoped Topology
variable {n : ℕ} {V : Set (Space n)} {f : Space n × ℂ → ℂ} {r : ℝ}

def fiber (f : Space n × ℂ → ℂ) (x : Space n) (z : ℂ) := f (x,z)

def moment (f : Space n × ℂ → ℂ) (r : ℝ) (m : ℕ) (x : Space n) :=
  contour r (fun z => z^m * (deriv (fiber f x) z / fiber f x z))

lemma fiberDerivative {x : Space n} {z : ℂ} (d : DifferentiableAt ℂ f (x,z)) :
    HasDerivAt (fiber f x) (fderiv ℂ f (x,z) (0,1)) z :=
  d.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk (hasDerivAt_id' z))

lemma fiberDomain {x : Space n} (d : ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ f (x,z)) :
    ∃ W, IsOpen W ∧ closedBall (0 : ℂ) r ⊆ W ∧ DifferentiableOn ℂ (fiber f x) W := by
  refine ⟨{z | AnalyticAt ℂ f (x,z)}, ?_, fun _ hz => d _ hz,
    fun _ (hz : AnalyticAt ℂ f _) => (fiberDerivative hz.differentiableAt).differentiableAt.differentiableWithinAt⟩
  exact isOpen_iff_mem_nhds.mpr fun z (hz : AnalyticAt ℂ f (x,z)) =>
    (continuousAt_const.prodMk_nhds continuousAt_id) hz.eventually_analyticAt

/-- Differentiate the contour in the base variables. On a neighborhood
of each point of the circle the vertical derivative is a fixed evaluation
of the total differential and the denominator is nonzero. -/
lemma momentDifferentiable (m : ℕ) (pos : 0 < r) {x : Space n}
    (d : ∀ z ∈ sphere (0 : ℂ) r, AnalyticAt ℂ f (x,z))
    (nonzero : ∀ z ∈ sphere (0 : ℂ) r, f (x,z) ≠ 0) :
    DifferentiableAt ℂ (moment f r m) x := by
  apply contour_diff (G := fun y => y.2^m * (deriv (fiber f y.1) y.2 / f y)) pos
  intro t ht
  filter_upwards [(d t ht).eventually_analyticAt,
    (d t ht).continuousAt.eventually_ne (nonzero t ht)] with w hol nz
  have vert : DifferentiableAt ℂ (fun y => deriv (fiber f y.1) y.2) w := by
    apply (hol.fderiv.differentiableAt.clm_apply
      (differentiableAt_const (c := ((0,1) : Space n × ℂ)))).congr_of_eventuallyEq
    exact hol.eventually_analyticAt.mono fun y hy => (fiberDerivative hy.differentiableAt).deriv
  simp only [div_eq_mul_inv]
  exact (differentiableAt_snd.pow m).mul (vert.mul (hol.differentiableAt.inv nz))

/-- Pages 170–171. Use the argument principle on each fiber. The
normalized integral is continuous and takes only natural number values,
so it equals the initial count throughout the connected base. -/
theorem p170_l34 (pos : 0 < r) (base : IsPreconnected V)
    (d : ∀ x ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ f (x,z))
    (nonzero : ∀ x ∈ V, ∀ z ∈ sphere (0 : ℂ) r, f (x,z) ≠ 0)
    {x₀ : Space n} (start : x₀ ∈ V) {k : ℕ} (central : CountIn (fiber f x₀) (ball 0 r) k) :
    ∀ x ∈ V, CountIn (fiber f x) (ball 0 r) k ∧
      contour r (fun z => deriv (fiber f x) z / fiber f x z) = k := by
  have counts (x) (hx : x ∈ V) :
      ∃ N : ℕ, CountIn (fiber f x) (ball 0 r) N ∧ moment f r 0 x = N := by
    obtain ⟨W, o, sub, diff⟩ := fiberDomain (d x hx)
    obtain ⟨S, zeros, finite, total⟩ := circle_moment pos o sub diff
      (nonzero x hx) (differentiableOn_const (c := (1 : ℂ)))
    refine ⟨_, ⟨S, zeros, finite, rfl⟩, ?_⟩
    simpa [moment, contour, period] using total
  have c : ContinuousOn (moment f r 0) V := fun x hx =>
    (momentDifferentiable 0 pos (fun z hz => d x hx z (sphere_subset_closedBall hz))
      (nonzero x hx)).continuousAt.continuousWithinAt
  have integers : MapsTo (moment f r 0) V (range fun n : ℕ => (n : ℂ)) := by
    intro x hx
    obtain ⟨N, _, val⟩ := counts x hx
    exact ⟨N, val.symm⟩
  obtain ⟨M, first, val⟩ := counts x₀ start
  have init : moment f r 0 x₀ = k := val.trans (congrArg Nat.cast (first.unique central))
  intro x hx
  have eq : moment f r 0 x = moment f r 0 x₀ :=
    (countable_range (fun n : ℕ => (n : ℂ))).isTotallyDisconnected _ integers.image_subset
      (base.image _ c) (mem_image_of_mem _ hx) (mem_image_of_mem _ start)
  obtain ⟨N, count, value⟩ := counts x hx
  have same : N = k := Nat.cast_injective (R := ℂ) (value.symm.trans (eq.trans init))
  exact ⟨same ▸ count, by simpa [moment] using eq.trans init⟩

abbrev ConstantFiberZeroCount := @p170_l34

lemma centralOrder {k : ℕ} (pos : 0 < r) (zero : f (0,0) = 0)
    (only : ∀ z ∈ ball (0 : ℂ) r, f (0,z) = 0 → z = 0)
    (order : analyticOrderAt (fiber f 0) 0 = k) :
    CountIn (fiber f 0) (ball 0 r) k := by
  refine ⟨{0}, ?_, ?_, ?_⟩
  · intro z
    rw [Finset.mem_singleton]
    exact ⟨fun eq => eq.symm ▸ (show (0 : ℂ) ∈ ball 0 r ∧ fiber f 0 0 = 0 from
      ⟨mem_ball_self pos, zero⟩), fun h => only z h.1 h.2⟩
  · simp [order]
  simp [analyticOrderNatAt, order]

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
