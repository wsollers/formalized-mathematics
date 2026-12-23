import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SymmetricInduction
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Contour

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Metric
open scoped Topology
variable {k n : ℕ} {c : MultiIndex k → ℂ} {f : Space k → ℂ}

def elementary (z : Space k) : Space k := fun i => p173_l10 z (i.val+1)

namespace SymmetricSeries
open MvPolynomial

def orbit (c : MultiIndex k → ℂ) (α : MultiIndex k) : MvPolynomial (Fin k) ℂ :=
  ∑ e : Equiv.Perm (Fin k), C (c α) * ∏ i, X (e i) ^ α i

lemma orbitSymmetric (c : MultiIndex k → ℂ) (α : MultiIndex k) : (orbit c α).IsSymmetric := by
  intro σ
  unfold orbit
  simp only [map_sum, map_mul, rename_C, map_prod, map_pow, rename_X]
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun e : Equiv.Perm (Fin k) =>
    C (c α) * ∏ i, X (e i) ^ α i

lemma reducedTerm (c : MultiIndex k → ℂ) (α : MultiIndex k) :
    ∃ q : MvPolynomial (Fin k) ℂ, ∀ z : Space k, aeval (elementary z) q =
      ∑ e : Equiv.Perm (Fin k), p019_l30 c 0 (z ∘ e) α := by
  obtain ⟨q, lift⟩ := exercise_6_2_2 (orbitSymmetric c α)
  refine ⟨q, fun z => ?_⟩
  have eq : (aeval z).comp (aeval (fun i : Fin k => esymm (Fin k) ℂ (i.val+1))) =
      aeval (elementary z) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, aeval_esymm_eq_multiset_esymm]
    rfl
  rw [← eq, AlgHom.comp_apply, lift]
  simp [orbit, p019_l30, p018_l35]

lemma evalDifferentiable (P : MvPolynomial (Fin k) ℂ) :
    Differentiable ℂ (fun z : Space k => aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p i hp => simpa using! hp.mul (differentiable_apply i)


end SymmetricSeries
namespace SymmetricSeries
open Polynomial

/-- The indices of the elementary functions run from one to k. The
coefficient order is the reverse, with alternating signs. -/
def coefficients (s : Space k) : Space k := fun i => (-1 : ℂ)^(k-i.val) * s i.rev

lemma elementaryVieta {P : ℂ[X]} (monic : P.Monic) (degree : P.natDegree = k)
    {z : Space k} (roots : Finset.univ.val.map z = P.roots) (i : Fin k) :
    elementary z i = (-1 : ℂ)^(i.val+1) * P.coeff i.rev.val := by
  have v := p171_l40 monic (i := i.rev.val) (by rw [degree]; exact i.rev.isLt.le)
  have rev : k - i.rev.val = i.val+1 := by rw [Fin.val_rev]; omega
  rw [degree, rev, ← roots] at v
  rw [v, ← mul_assoc, ← mul_pow]
  simp [elementary, p173_l10]

lemma smallRoots {r : ℝ} (pos : 0 < r) :
    ∀ᶠ s : Space k in 𝓝 0, ∃ z : Space k, z ∈ ball 0 r ∧ elementary z = s := by
  have toZero : Tendsto (@coefficients k) (𝓝 0) (𝓝 0) := by
    have c : Continuous (@coefficients k) := by
      apply continuous_pi
      intro i
      exact continuous_const.mul (continuous_apply _)
    simpa [show coefficients (0 : Space k) = 0 by ext; simp [coefficients]]
      using c.tendsto 0
  filter_upwards [toZero.eventually (p170_l18 (universal_distinguished k) pos)] with s small
  let P := universal (coefficients s)
  obtain ⟨monic, degree⟩ := (universal_distinguished k).2.2.1 (coefficients s) trivial
  have card : P.roots.card = k := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact degree
  obtain ⟨z, roots⟩ : ∃ z : Space k, Finset.univ.val.map z = P.roots := by
    have enumerate (t : Multiset ℂ) (n : ℕ) (h : t.card = n) :
        ∃ z : Space n, Finset.univ.val.map z = t := by
      have size : t.toList.length = n := by simpa using h
      clear h
      subst n
      exact ⟨t.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
    exact enumerate _ _ card
  refine ⟨z, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, pi_norm_lt_iff pos]
    intro i
    have member : z i ∈ P.roots := by rw [← roots]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    simpa [mem_ball] using small _ member
  ext i
  rw [elementaryVieta monic degree roots, universal_coeff, coefficients, Fin.rev_rev,
    show k - i.rev.val = i.val+1 by rw [Fin.val_rev]; omega, ← mul_assoc, ← mul_pow]
  simp
end SymmetricSeries

open SymmetricSeries

set_option maxHeartbeats 600000 in
/-- Average each monomial over the permutations. The argument from
Exercise 6.2.2 gives a polynomial in the elementary coordinates for
each such sum. A single smaller polydisc controls all of them. -/
theorem exercise_6_2_3 (series : Expands 0 c f)
    (symm : ∀ᶠ z in 𝓝 (0 : Space k), ∀ e : Equiv.Perm (Fin k), f (z ∘ e) = f z) :
    ∃ (g : Space k → ℂ) (b : MultiIndex k → ℂ), Expands 0 b g ∧
      ∀ᶠ z in 𝓝 (0 : Space k), f z = g (elementary z) := by
  classical
  obtain ⟨r, pos, small⟩ := Metric.mem_nhds_iff.mp (series.and symm)
  let w : Space k := fun _ => ↑(r / 2)
  have rwNorm (i) : ‖w i‖ = r/2 := by simp [w, abs_of_pos pos]
  have inside : w ∈ ball (0 : Space k) r := by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff pos]
    exact fun i => (rwNorm i).trans_lt (half_lt_self pos)
  let groupSize := Fintype.card (Equiv.Perm (Fin k))
  choose q transform using reducedTerm c
  let term := fun α (s : Space k) => MvPolynomial.aeval s (q α)
  let G := fun s => ∑' α, term α s
  let g := fun s => (groupSize : ℂ)⁻¹ * G s
  have bound (α) (z : Space k) (hz : z ∈ ball 0 (r/2)) :
      ‖term α (elementary z)‖ ≤ (groupSize : ℝ) * ‖p019_l30 c 0 w α‖ := by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos pos)] at hz
    unfold term
    rw [transform]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin k), ‖p019_l30 c 0 w α‖ := by
        apply Finset.sum_le_sum
        intro e _
        simp only [p019_l30, sub_zero, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (dominates _ _ (fun i => (hz (e i)).le.trans_eq (rwNorm i).symm) α) (norm_nonneg _)
      _ = _ := by simp [groupSize, nsmul_eq_mul]
  obtain ⟨δ, good, sub⟩ := Metric.mem_nhds_iff.mp (smallRoots (k := k) (half_pos pos))
  have major := (show HasSum (p019_l30 c 0 w) (f w) from (small inside).1).summable.norm
  have conv := tendstoUniformlyOn_tsum (f := term) (s := ball 0 δ)
    (major.mul_left (groupSize : ℝ)) (by
      intro α s hs
      obtain ⟨z, hz, rfl⟩ := sub hs
      exact bound α z hz)
  have hol : DifferentiableOn ℂ G (ball 0 δ) := by
    apply joint isOpen_ball
    apply holo_limit isOpen_ball conv.tendstoLocallyUniformlyOn
    intro S
    apply of_joint isOpen_ball
    exact (Differentiable.fun_sum fun α _ => evalDifferentiable (q α)).differentiableOn
  have d : ∀ᶠ s in 𝓝 0, DifferentiableAt ℂ g s := by
    filter_upwards [ball_mem_nhds (0 : Space k) good] with s hs
    exact (hol.differentiableAt (isOpen_ball.mem_nhds hs)).const_mul _
  refine ⟨g, _, expands_taylor d, ?_⟩
  filter_upwards [ball_mem_nhds (0 : Space k) pos] with z hz
  have each (e : Equiv.Perm (Fin k)) (_ : e ∈ Finset.univ) :
      HasSum (p019_l30 c 0 (z ∘ e)) (f z) := by
    rw [← (small hz).2 e]
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff pos] at hz
    exact (small (show z ∘ e ∈ ball 0 r by
      rw [mem_ball, dist_zero_right, pi_norm_lt_iff pos]
      exact fun i => hz (e i))).1
  have sum : HasSum (fun α => term α (elementary z)) ((groupSize : ℂ) * f z) := by
    simpa only [term, transform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, groupSize]
      using hasSum_sum (f := fun e : Equiv.Perm (Fin k) => p019_l30 c 0 (z ∘ e)) (a := fun _ => f z) each
  have nz : (groupSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (show g (elementary z) = f z by unfold g G; rw [sum.tsum_eq, inv_mul_cancel_left₀ nz _]).symm

abbrev SymmetricSeriesInElementaryCoordinates := @exercise_6_2_3

/-- Although the root labels may jump, the elementary coordinates
are signed coefficients. They vanish at the origin and are holomorphic. -/
theorem exercise_6_2_4 {U : Set (Space n)} {P : Space n → Polynomial ℂ}
    (poly : definition_6_2_2 U k P) {α : Space n → Space k}
    (roots : ∀ x ∈ U, Finset.univ.val.map (α x) = (P x).roots)
    (series : Expands 0 c f)
    (symm : ∀ᶠ z in 𝓝 (0 : Space k), ∀ e : Equiv.Perm (Fin k), f (z ∘ e) = f z) :
    ∀ᶠ x in 𝓝 (0 : Space n), DifferentiableAt ℂ (fun y => f (α y)) x := by
  obtain ⟨g, b, exp, eq⟩ := exercise_6_2_3 series symm
  have near : Tendsto α (𝓝 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [p170_l18 poly pos, poly.1.eventually_mem poly.2.1] with x small hx
    rw [dist_zero_right, pi_norm_lt_iff pos]
    intro i
    have member : α x i ∈ (P x).roots := by
      rw [← roots x hx]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    simpa [mem_ball] using small _ member
  let E := elementary ∘ α
  have D : DifferentiableOn ℂ E U := by
    apply differentiableOn_pi.mpr
    intro i
    apply ((poly.2.2.2.2 i.rev.val i.rev.isLt).const_mul ((-1 : ℂ)^(i.val+1))).congr
    intro x hx
    exact elementaryVieta (poly.2.2.1 x hx).1 (poly.2.2.1 x hx).2 (roots x hx) i
  have vanish : E 0 = 0 := by
    ext i
    have coeffZero := Polynomial.coeff_X_pow (R := ℂ) k i.rev.val
    change elementary (α 0) i = 0
    rw [elementaryVieta (poly.2.2.1 0 poly.2.1).1 (poly.2.2.1 0 poly.2.1).2
      (roots 0 poly.2.1), poly.2.2.2.1, coeffZero]
    rw [if_neg i.rev.isLt.ne, mul_zero]
  have limit : Tendsto E (𝓝 0) (𝓝 0) := by
    simpa only [vanish] using (D.differentiableAt
      (poly.1.mem_nhds poly.2.1)).continuousAt.tendsto
  filter_upwards [limit.eventually (expands_diff exp), poly.1.eventually_mem poly.2.1,
    eventually_eventually_nhds.mpr (near.eventually eq)] with x hx hu agree
  exact (hx.comp x (D.differentiableAt (poly.1.mem_nhds hu))).congr_of_eventuallyEq agree

abbrev SymmetricGermOnWeierstrassRoots := @exercise_6_2_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
