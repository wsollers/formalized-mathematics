import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Connected.Clopen

/-! Problem 13.15.5 (PDF 947, printed 925). Following Note 381 (PDF 962,
printed 940), apply Baire on the closed remainder after removing intervals
with a uniform bound on the orders of the nonzero derivatives. All derivatives,
including those at the two endpoints, are taken within the closed interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric TopologicalSpace
open scoped ContDiff Topology

namespace PolynomialRigidity

local notation "J" => Icc (0 : ℝ) 1

private abbrev jet (f : ℝ → ℝ) (k : ℕ) := iteratedDerivWithin k f J

private def TailZero (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∀ k, n ≤ k → jet f k x = 0

private def Regular (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ n, ∀ᶠ y in 𝓝 x, y ∈ J → TailZero f n y

private def remainder (f : ℝ → ℝ) := J \ {x | Regular f x}

variable {f : ℝ → ℝ} {x : ℝ} {S : Set ℝ} {n : ℕ}

private theorem closed_remainder (f : ℝ → ℝ) : IsClosed (remainder f) := by
  refine isClosed_Icc.sdiff (isOpen_iff_eventually.mpr ?_)
  rintro x ⟨k, hk⟩
  exact hk.eventually_nhds.mono fun y hy => ⟨k, hy⟩

private theorem jet_diff (hf : ContDiffOn ℝ ∞ f J) (k : ℕ) :
    DifferentiableOn ℝ (jet f k) J :=
  ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv uniqueDiffOn_Icc_zero_one).mp
    (contDiffOn_infty.mp hf (k + 1))).2 k (Nat.lt_succ_self k)

private theorem closed_level (hf : ContDiffOn ℝ ∞ f J) (hS : S ⊆ J) (k : ℕ) (c : ℝ) :
    IsClosed {z : S | jet f k z = c} := by
  have hc : Continuous (fun z : S => jet f k z) :=
    ((jet_diff hf k).continuousOn.mono hS).restrict
  exact isClosed_eq hc continuous_const

private theorem descend {P : ℕ → Prop} {m : ℕ} (hm : ∀ j, m ≤ j → P j)
    (step : ∀ k, n ≤ k → (∀ j, k + 1 ≤ j → P j) → P k) :
    ∀ k, n ≤ k → P k := by
  suffices aux : ∀ d k : ℕ, n ≤ k → m ≤ k + d → P k from
    fun k hk => aux m k hk (Nat.le_add_left m k)
  intro d
  induction d with
  | zero => exact fun k _ hk => hm k hk
  | succ d ih =>
    intro k hk hmk
    exact step k hk fun j hj => ih j (by omega) (by omega)

/- In a regular neighborhood, if every derivative above order k vanishes at
the center then they vanish throughout a smaller interval. Descend from the
local bound using the mean value theorem; the kth derivative is constant. -/
private theorem leading_constant (hf : ContDiffOn ℝ ∞ f J) (hx : x ∈ J)
    (hr : Regular f x) (ht : TailZero f (n + 1) x) :
    ∃ r > 0, ∀ y ∈ J ∩ ball x r, jet f n y = jet f n x ∧ TailZero f (n + 1) y := by
  obtain ⟨m, hm⟩ := hr
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hm
  let T := J ∩ ball x r
  have hc : Convex ℝ T := (convex_Icc 0 1).inter (convex_ball x r)
  have hxT : x ∈ T := ⟨hx, mem_ball_self hr⟩
  have hconst (k : ℕ) (hz : ∀ z ∈ T, jet f (k + 1) z = 0) (y : ℝ) (hy : y ∈ T) :
      jet f k y = jet f k x := by
    have hd : ∀ z ∈ T, HasDerivWithinAt (jet f k) (jet f (k + 1) z) T z := by
      intro z hzT
      simp only [jet, iteratedDerivWithin_succ]
      exact ((jet_diff hf k z hzT.1).hasDerivWithinAt).mono inter_subset_left
    have hb := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun z hzT => norm_le_zero_iff.mpr (hz z hzT)) hxT hy
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
    exact hb
  have hall : ∀ k, n + 1 ≤ k → ∀ z ∈ T, jet f k z = 0 := by
    refine descend (P := fun j => ∀ z ∈ T, jet f j z = 0) (m := m) (n := n + 1)
      (fun j hj z hz => hbound z hz.2 hz.1 j hj) ?_
    intro k hk ih z hz
    exact (hconst k (ih (k + 1) le_rfl) z hz).trans (ht k hk)
  exact ⟨r, hr, fun y hy =>
    ⟨hconst n (hall (n + 1) le_rfl) y hy, fun j hj => hall j hj y hy⟩⟩

/- A fixed nonzero leading derivative defines a closed level set, open at
every regular point. Thus it cannot occur anywhere on a connected interval
if its order is too high at one point and at all exceptional points. -/
private theorem propagate (hf : ContDiffOn ℝ ∞ f J) (hS : S ⊆ J) (hc : Convex ℝ S)
    (hbase : ∃ x ∈ S, TailZero f n x)
    (he : ∀ z ∈ S, ¬ Regular f z → TailZero f n z) :
    ∀ y ∈ S, TailZero f n y := by
  obtain ⟨x, hx, htx⟩ := hbase
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  intro y hy
  by_cases hreg : Regular f y
  · obtain ⟨m, hm⟩ := hreg
    refine descend (P := fun j => jet f j y = 0) (n := n) (m := m)
      (hm.self_of_nhds (hS hy)) ?_
    intro k hk ht
    by_contra hne
    let A : Set S := {z | jet f k z = jet f k y ∧ TailZero f (k + 1) z}
    have hclosed : IsClosed A := by
      simp only [A, TailZero, setOf_and, setOf_forall]
      exact (closed_level hf hS k (jet f k y)).inter
        (isClosed_iInter fun j => isClosed_iInter fun _ => closed_level hf hS j 0)
    have hopen : IsOpen A := by
      refine Metric.isOpen_iff.mpr ?_
      intro z hz
      have hzreg : Regular f z := by
        by_contra hbad
        exact hne (hz.1.symm.trans (he z z.property hbad k hk))
      obtain ⟨r, hr, hl⟩ := leading_constant hf (hS z.property) hzreg hz.2
      refine ⟨r, hr, ?_⟩
      intro w hw
      have hw' := hl w ⟨hS w.property, hw⟩
      exact ⟨hw'.1.trans hz.1, hw'.2⟩
    have hu : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨y, hy⟩, rfl, ht⟩
    have hxA : (⟨x, hx⟩ : S) ∈ A := by rw [hu]; exact mem_univ _
    exact hne (hxA.1.symm.trans (htx k hk))
  · exact he y hy hreg

private theorem uniform_bound (hf : ContDiffOn ℝ ∞ f J) (hS : S ⊆ J) (hc : Convex ℝ S)
    (hr : ∀ y ∈ S, Regular f y) : ∃ n, ∀ y ∈ S, TailZero f n y := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact ⟨0, by simp [h]⟩
  obtain ⟨n, hn⟩ := hr x hx
  exact ⟨n, propagate hf hS hc ⟨x, hx, hn.self_of_nhds (hS hx)⟩
    (fun y hy hbad => (hbad (hr y hy)).elim)⟩

private theorem next_zero (hS : S ⊆ J) (ha : AccPt x (𝓟 S))
    (hz : ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → jet f n y = 0) :
    jet f (n + 1) x = 0 := by
  rw [jet, iteratedDerivWithin_succ]
  apply derivWithin_zero_of_frequently_const (c := 0)
  rw [frequently_nhdsWithin_iff]
  exact ((accPt_iff_frequently.mp ha).and_eventually hz).mono fun y hy =>
    ⟨hy.2 hy.1.2 hy.1.1, hS hy.1.2, hy.1.1⟩

/- An isolated exception would have a uniform bound on each side. One
further differentiation gives a common bound including the center itself. -/
private theorem remainder_accumulates (hf : ContDiffOn ℝ ∞ f J) (hx : x ∈ remainder f) :
    AccPt x (𝓟 (remainder f)) := by
  by_contra hn
  have hev : ∀ᶠ y in 𝓝 x, ¬ (y ≠ x ∧ y ∈ remainder f) :=
    not_frequently.mp (mt accPt_iff_frequently.mpr hn)
  obtain ⟨r, hr, hib⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let T := J ∩ ball x r
  have hc : Convex ℝ T := (convex_Icc 0 1).inter (convex_ball x r)
  have hgood (y : ℝ) (hy : y ∈ T) (hne : y ≠ x) : Regular f y := by
    by_contra hbad
    exact hib y hy.2 ⟨hne, hy.1, hbad⟩
  obtain ⟨a, ha⟩ := uniform_bound hf (S := T ∩ Iio x) (fun _ hy => hy.1.1)
    (hc.inter (convex_Iio x)) (fun y hy => hgood y hy.1 (ne_of_lt hy.2))
  obtain ⟨b, hb⟩ := uniform_bound hf (S := T ∩ Ioi x) (fun _ hy => hy.1.1)
    (hc.inter (convex_Ioi x)) (fun y hy => hgood y hy.1 (ne_of_gt hy.2))
  have hpun (y : ℝ) (hy : y ∈ T) (hne : y ≠ x) : TailZero f (max a b) y := by
    intro j hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ha y ⟨hy, h⟩ j ((le_max_left a b).trans hj)
    · exact hb y ⟨hy, h⟩ j ((le_max_right a b).trans hj)
  refine hx.2 ⟨max a b + 1, Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, ?_⟩⟩
  intro y hy hyJ k hk
  by_cases heq : y = x
  · subst y
    cases k with
    | zero => omega
    | succ k =>
      refine next_zero (Subset.refl J) (uniqueDiffOn_Icc_zero_one x hx.1).accPt ?_
      exact Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun z hz hzJ hne =>
        hpun z ⟨hzJ, hz⟩ hne k (by omega)⟩
  · exact hpun y ⟨hyJ, hy⟩ heq k (by omega)

/- Note 381 refers to the Baire argument of Note 379. The closed cover
here is by derivative zero sets, relative to the remainder, not to J. -/
private theorem zero_trace (hf : ContDiffOn ℝ ∞ f J)
    (hz : ∀ y ∈ J, ∃ k : ℕ, 0 < k ∧ jet f k y = 0) (hne : (remainder f).Nonempty) :
    ∃ k, ∃ x ∈ remainder f, ∃ r > 0, ∀ y ∈ remainder f ∩ ball x r, jet f k y = 0 := by
  let H := remainder f
  letI : Nonempty H := hne.to_subtype
  letI : IsCompletelyPseudoMetrizableSpace H := (closed_remainder f).isCompletelyPseudoMetrizableSpace
  let Z : ℕ → Set H := fun k => {z | jet f k z = 0}
  have hclosed (k : ℕ) : IsClosed (Z k) :=
    closed_level hf (S := H) (fun _ hy => hy.1) k 0
  have hcover : ⋃ k, Z k = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨k, _, hk⟩ := hz z z.property.1
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨k, z, hzi⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzi)
  exact ⟨k, z, z.property, r, hr, fun y hy => hball (show (⟨y, hy.1⟩ : H) ∈ ball z r from hy.2)⟩

private theorem all_regular (hf : ContDiffOn ℝ ∞ f J)
    (hz : ∀ y ∈ J, ∃ k : ℕ, 0 < k ∧ jet f k y = 0) : ∀ y ∈ J, Regular f y := by
  intro z hzJ
  by_contra hbad
  obtain ⟨n, x, hx, r, hr, htrace⟩ := zero_trace hf hz ⟨z, hzJ, hbad⟩
  have hall : ∀ k, n ≤ k → ∀ y ∈ remainder f ∩ ball x r, jet f k y = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact htrace
    | succ k _ ih =>
      intro y hy
      refine next_zero (S := remainder f) (fun _ hw => hw.1)
        (remainder_accumulates hf hy.1) ?_
      filter_upwards [isOpen_ball.mem_nhds hy.2] with w hw
      exact fun hw' _ => ih w ⟨hw', hw⟩
  have he : ∀ y ∈ J ∩ ball x r, ¬ Regular f y → TailZero f n y :=
    fun y hy h k hk => hall k hk y ⟨⟨hy.1, h⟩, hy.2⟩
  have hxT : x ∈ J ∩ ball x r := ⟨hx.1, mem_ball_self hr⟩
  have ht := propagate hf (S := J ∩ ball x r) inter_subset_left
    ((convex_Icc 0 1).inter (convex_ball x r)) ⟨x, hxT, he x hxT hx.2⟩ he
  exact hx.2 ⟨n, Metric.eventually_nhds_iff_ball.mpr
    ⟨r, hr, fun y hy hyJ => ht y ⟨hyJ, hy⟩⟩⟩

end PolynomialRigidity

open PolynomialRigidity

/-- Problem 13.15.5. The positive derivative order may depend on the point. -/
theorem exercise_13_15_5 {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (hz : ∀ x ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, 0 < n ∧ iteratedDerivWithin n f (Icc 0 1) x = 0) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f x = p.eval x := by
  obtain ⟨n, hn⟩ := uniform_bound hf (Subset.refl _) (convex_Icc 0 1) (all_regular hf hz)
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.X ^ k * Polynomial.C (jet f k 0)
  refine ⟨p, ?_⟩
  intro x hx
  have hzero : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) f (Icc 0 1) y‖ ≤ 0 :=
    fun y hy => norm_le_zero_iff.mpr (hn y hy (n + 1) (Nat.le_succ _))
  have hb := taylor_mean_remainder_bound (f := f) (n := n) zero_le_one
    (by simpa only [Nat.cast_add, Nat.cast_one] using contDiffOn_infty.mp hf (n + 1)) hx hzero
  rw [zero_mul, zero_div, norm_le_zero_iff, sub_eq_zero] at hb
  rw [hb, taylor_within_apply]
  simp only [p, jet, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, sub_zero, smul_eq_mul]

abbrev PointwiseVanishingDerivativeForcesPolynomial := @exercise_13_15_5

end Bruckner.ElementaryRealAnalysis.Chapter13
