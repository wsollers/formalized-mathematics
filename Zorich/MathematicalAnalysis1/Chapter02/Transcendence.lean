import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-! The transcendence of e and π, which the book quotes on pages 73 and 124.

One lemma rules out an integer relation among exponentials whose approximating
polynomials have integral sums. For e the exponents are the integers themselves. For π
take a finite Galois extension containing πi; subsets of its automorphism group
index the terms of the expanded product, so coincident sums keep their
multiplicities, and the empty subset makes the constant term positive.
-/

namespace Zorich.MathematicalAnalysis1.Chapter02

open Polynomial Filter

private theorem integerLowerBound {d n k : ℤ} {p : ℕ} (hd : d ≠ 0) (hk : k ≠ 0)
    (hp : p.Prime) (hpd : d.natAbs < p) (hpk : k.natAbs < p) (hn : ¬ (p : ℤ) ∣ n)
    (m : ℕ) (z : ℤ) :
    1 ≤ ‖((d : ℂ) ^ m * n * k + p * (z : ℂ))‖ := by
  have small {a : ℤ} (ha : a ≠ 0) (hpa : a.natAbs < p) : ¬ (p : ℤ) ∣ a := fun h =>
    hpa.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h))
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hb : d ^ m * n * k + p * z ≠ 0 := by
    intro h
    have hdiv : (p : ℤ) ∣ d ^ m * n * k :=
      (dvd_add_left (dvd_mul_right (p : ℤ) z)).mp (h ▸ dvd_zero _)
    rcases hp'.dvd_or_dvd hdiv with h | h
    · exact (hp'.dvd_or_dvd h).elim (fun h => small hd hpd (hp'.dvd_of_dvd_pow h)) hn
    · exact small hk hpk h
  have hnorm : 1 ≤ ‖((d ^ m * n * k + p * z : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hb
  exact_mod_cast hnorm

-- The scaling needed for integrality grows exponentially, so the factorial still wins.
theorem noExpRelation {ι : Type*} (s : Finset ι) (a : ι → ℤ) (r : ι → ℂ)
    (k : ℤ) (hk : k ≠ 0) (hsum : (k : ℂ) + (∑ i ∈ s, a i * Complex.exp (r i)) = 0)
    (f : ℤ[X]) (hf : f.eval 0 ≠ 0) (hr : ∀ i ∈ s, r i ∈ f.aroots ℂ)
    (htrace : ∀ (g : ℤ[X]) (m : ℕ), g.natDegree ≤ m →
      ∃ z : ℤ, (f.leadingCoeff : ℂ) ^ m * (∑ i ∈ s, a i * aeval (r i) g) = (z : ℂ)) :
    False := by
  have hd : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro he
    exact hf (by rw [he, eval_zero]))
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  let A := ∑ i ∈ s, ‖(a i : ℂ)‖
  let B := ‖(f.leadingCoeff : ℂ)‖ ^ f.natDegree * c
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A B 1).eventually_lt_const
      zero_lt_one)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes
    (N + (f.eval 0).natAbs + f.leadingCoeff.natAbs + k.natAbs + 1)
  obtain ⟨n, hn, g, hg, happrox⟩ := hc p (by omega) hp
  let m := f.natDegree * p
  have hdeg : g.natDegree ≤ m := by
    rw [show m = p * f.natDegree from Nat.mul_comm _ _]
    exact hg.trans (Nat.sub_le _ _)
  obtain ⟨z, hz⟩ := htrace g m hdeg
  let err (i : ι) := n • Complex.exp (r i) - p • aeval (r i) g
  have herr : ‖∑ i ∈ s, a i * err i‖ ≤ A * (c ^ p / (Nat.factorial (p - 1) : ℝ)) := by
    refine (norm_sum_le s _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (happrox (hr i hi)) (norm_nonneg _)
  have heq : (f.leadingCoeff : ℂ) ^ m * (∑ i ∈ s, a i * err i) =
      -((f.leadingCoeff : ℂ) ^ m * n * k + p * (z : ℂ)) := by
    have hexp : (∑ i ∈ s, a i * Complex.exp (r i)) = -(k : ℂ) :=
      eq_neg_of_add_eq_zero_right hsum
    have split : (∑ i ∈ s, a i * err i) =
        n * (∑ i ∈ s, a i * Complex.exp (r i)) - p * (∑ i ∈ s, a i * aeval (r i) g) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [err, zsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [split, hexp, ← hz]
    ring
  have hlarge := integerLowerBound hd hk hp (by omega) (by omega) hn m z
  apply (not_lt_of_ge hlarge)
  calc
    _ = ‖(f.leadingCoeff : ℂ) ^ m * (∑ i ∈ s, a i * err i)‖ := by rw [heq, norm_neg]
    _ ≤ ‖(f.leadingCoeff : ℂ)‖ ^ m * (A * (c ^ p / (Nat.factorial (p - 1) : ℝ))) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left herr (pow_nonneg (norm_nonneg _) _)
    _ = A * B ^ p / (Nat.factorial (p - 1) : ℝ) := by
      dsimp only [B, m]
      rw [pow_mul, mul_pow]
      ring
    _ < 1 := hN p (by omega)

theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1) := by
  intro h
  obtain ⟨q, h₀, hq⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
    |>.exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero (Real.exp_ne_zero 1))
  let s := q.support.erase 0
  let f : ℤ[X] := ∏ i ∈ s, (X - C (i : ℤ))
  have hs {i : ℕ} (hi : i ∈ s) : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hf : f.eval 0 ≠ 0 := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (by exact_mod_cast hs hi)
  refine noExpRelation s (fun i => q.coeff i) (fun i => (i : ℂ)) (q.coeff 0) h₀ ?_ f hf ?_ ?_
  · rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr h₀), pow_zero, mul_one] at hq
    have hexp (i : ℕ) : Real.exp 1 ^ i = Real.exp (i : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    simpa only [eq_intCast (algebraMap ℤ ℝ), hexp, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_exp, Complex.ofReal_natCast,
      Complex.ofReal_zero] using congrArg Complex.ofReal hq
  · intro i hi
    refine mem_aroots.mpr ⟨fun h => hf (by rw [h, eval_zero]), ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero hi (by simp)
  · intro g m _
    refine ⟨f.leadingCoeff ^ m * ∑ i ∈ s, q.coeff i * g.eval (i : ℤ), ?_⟩
    have heval (i : ℕ) : aeval (i : ℂ) g = ((g.eval (i : ℤ) : ℤ) : ℂ) := by
      simpa only [eq_intCast (algebraMap ℤ ℂ), Int.cast_natCast] using
        aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (i : ℤ) g
    push_cast
    simp only [heval]

private theorem scaledIntegral {K : Type*} [Field K] {f g : ℤ[X]} {x : K}
    (hx : aeval x f = 0) {m : ℕ} (hm : g.natDegree ≤ m) :
    IsIntegral ℤ ((f.leadingCoeff : K) ^ m * aeval x g) := by
  have hdx : IsIntegral ℤ ((f.leadingCoeff : K) * x) := by
    simpa only [zsmul_eq_mul] using isIntegral_leadingCoeff_smul f x hx
  rw [aeval_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun i hi => ?_
  have him : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm
  have hpow : (f.leadingCoeff : K) ^ m =
      (f.leadingCoeff : K) ^ (m - i) * (f.leadingCoeff : K) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel him]
  have heq : (f.leadingCoeff : K) ^ m * (g.coeff i • x ^ i) =
      g.coeff i • ((f.leadingCoeff : K) ^ (m - i) * ((f.leadingCoeff : K) * x) ^ i) := by
    rw [hpow, mul_pow, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [heq]
  have hd : IsIntegral ℤ (f.leadingCoeff : K) := isIntegral_intCast _
  exact ((hd.pow (m - i)).mul (hdx.pow i)).zsmul _

private theorem map_evalInt {K L F : Type*} [Field K] [Field L]
    [FunLike F K L] [RingHomClass F K L] (e : F) (x : K) (g : ℤ[X]) :
    e (aeval x g) = aeval (e x) g :=
  (aeval_algHom_apply (e : K →+* L).toIntAlgHom x g).symm

-- Descent is needed only for the sum of values, not for each individual root.
private theorem integerSum {K ι : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (e : K →+* ℂ) (s : Finset ι) (r : ι → K)
    (hperm : ∀ σ : K ≃ₐ[ℚ] K, ∃ τ : ι ≃ ι,
      (∀ i, i ∈ s ↔ τ i ∈ s) ∧ ∀ i, σ (r i) = r (τ i))
    (f : ℤ[X]) (hr : ∀ i ∈ s, aeval (r i) f = 0)
    (g : ℤ[X]) (m : ℕ) (hm : g.natDegree ≤ m) :
    ∃ z : ℤ, (f.leadingCoeff : ℂ) ^ m * (∑ i ∈ s, aeval (e (r i)) g) = (z : ℂ) := by
  let a := (f.leadingCoeff : K) ^ m * (∑ i ∈ s, aeval (r i) g)
  have ha : IsIntegral ℤ a := by
    dsimp only [a]
    rw [Finset.mul_sum]
    exact IsIntegral.sum _ fun i hi => scaledIntegral (hr i hi) hm
  have hfixed : ∀ σ : K ≃ₐ[ℚ] K, σ a = a := by
    intro σ
    obtain ⟨τ, hτ, hσ⟩ := hperm σ
    simp only [a, _root_.map_mul, _root_.map_pow, map_intCast, map_sum]
    apply congrArg (fun b : K => (f.leadingCoeff : K) ^ m * b)
    refine Finset.sum_equiv τ hτ ?_
    intro i _
    rw [map_evalInt, hσ]
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) a).mpr hfixed
  have hrat : ∃ q : ℚ, e a = q :=
    ⟨q, (congrArg e hq.symm).trans (eq_ratCast (e.comp (algebraMap ℚ K)) q)⟩
  obtain ⟨z, hz⟩ := (map_isIntegral_int e ha).exists_int_iff_exists_rat.mp hrat
  exact ⟨z, by
    simpa only [a, _root_.map_mul, _root_.map_pow, map_intCast, map_sum, map_evalInt] using hz⟩

private theorem galoisObstruction {K ι : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (e : K →+* ℂ) (s : Finset ι) (r : ι → K)
    (hnz : ∀ i ∈ s, r i ≠ 0)
    (hperm : ∀ σ : K ≃ₐ[ℚ] K, ∃ τ : ι ≃ ι,
      (∀ i, i ∈ s ↔ τ i ∈ s) ∧ ∀ i, σ (r i) = r (τ i))
    (k : ℕ) (hk : 0 < k) (hsum : (k : ℂ) + (∑ i ∈ s, Complex.exp (e (r i))) = 0) :
    False := by
  classical
  have hex : ∀ i ∈ s, ∃ f : ℤ[X], f.coeff 0 ≠ 0 ∧ aeval (r i) f = 0 := by
    intro i hi
    have hr : IsAlgebraic ℤ (r i) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsAlgebraic.of_finite ℚ _)
    exact hr.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero (hnz i hi))
  choose! q hq hroot using hex
  let f := ∏ i ∈ s, q i
  have hf : f.eval 0 ≠ 0 := by
    dsimp only [f]
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rw [← coeff_zero_eq_eval_zero]
    exact hq i hi
  have hr : ∀ i ∈ s, aeval (r i) f = 0 := by
    intro i hi
    dsimp only [f]
    rw [map_prod]
    exact Finset.prod_eq_zero hi (hroot i hi)
  refine noExpRelation s 1 (fun i => e (r i)) k (by exact_mod_cast hk.ne')
    (by simpa using hsum) f hf ?_ (fun g m hm => by simpa using integerSum e s r hperm f hr g m hm)
  intro i hi
  refine mem_aroots.mpr ⟨?_, ?_⟩
  · intro he
    exact hf (by rw [he, eval_zero])
  · rw [← map_evalInt, hr i hi, map_zero]

private theorem exp_ne_neg_one {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (e : K →+* ℂ) (x : K) :
    Complex.exp (e x) ≠ -1 := by
  classical
  intro hx
  letI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  let u := (Finset.univ : Finset (K ≃ₐ[ℚ] K)).powerset
  let r (t : Finset (K ≃ₐ[ℚ] K)) := ∑ σ ∈ t, σ x
  let z := u.filter fun t => r t = 0
  let s := u.filter fun t => r t ≠ 0
  have hu : ∀ t, t ∈ u := fun t => Finset.mem_powerset.mpr (Finset.subset_univ t)
  have hz : 0 < z.card :=
    Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨hu _, by simp [r]⟩⟩
  have htotal : ∑ t ∈ u, Complex.exp (e (r t)) = 0 := by
    simp only [u, r, map_sum, Complex.exp_sum]
    rw [← Finset.prod_one_add (f := fun σ : K ≃ₐ[ℚ] K => Complex.exp (e (σ x)))]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : K ≃ₐ[ℚ] K)) ?_
    rw [AlgEquiv.one_apply, hx, add_neg_cancel]
  have hzero : ∑ t ∈ z, Complex.exp (e (r t)) = (z.card : ℂ) := by
    calc
      _ = ∑ _t ∈ z, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2, map_zero, Complex.exp_zero]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : (z.card : ℂ) + (∑ t ∈ s, Complex.exp (e (r t))) = 0 := by
    rw [← hzero]
    exact (Finset.sum_filter_add_sum_filter_not u (fun t => r t = 0)
      (fun t => Complex.exp (e (r t)))).trans htotal
  refine galoisObstruction e s r (fun t ht => (Finset.mem_filter.mp ht).2) ?_ z.card hz hsum
  intro σ
  let τ := (Equiv.mulLeft σ).finsetCongr
  have hτ : ∀ t, σ (r t) = r (τ t) := by
    intro t
    change σ (∑ η ∈ t, η x) = ∑ η ∈ t.map (Equiv.mulLeft σ).toEmbedding, η x
    rw [map_sum, Finset.sum_map]; rfl
  refine ⟨τ, ?_, hτ⟩
  intro t
  simp only [s, Finset.mem_filter, hu, true_and, ← hτ, ne_eq,
    _root_.map_eq_zero_iff σ σ.injective]

theorem transcendental_pi : Transcendental ℚ Real.pi := by
  refine fun h => ?_
  have hπ : IsAlgebraic ℤ Real.pi := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h
  have hπC : IsAlgebraic ℤ (algebraMap ℝ ℂ Real.pi) := IsAlgebraic.algebraMap hπ
  let y : ℂ := Real.pi * Complex.I
  have hy : IsIntegral ℚ y := by
    apply IsAlgebraic.isIntegral
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp
    exact hπC.mul Complex.isIntegral_int_I.isAlgebraic
  let f := minpoly ℚ y
  let K := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  haveI : f.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (p := f) (L := ℂ) (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K f
  haveI : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field (p := f) (minpoly.irreducible hy).separable
  have hyK : y ∈ K := IntermediateField.subset_adjoin ℚ (f.rootSet ℂ)
    (mem_rootSet.mpr ⟨minpoly.ne_zero hy, minpoly.aeval ℚ y⟩)
  exact exp_ne_neg_one (algebraMap K ℂ) ⟨y, hyK⟩ Complex.exp_pi_mul_I

end Zorich.MathematicalAnalysis1.Chapter02
