import Tao.Analysis1.Chapter05.ExponentialSums
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! A product over the conjugates of πi would give a forbidden exponential sum.
Keep different subsets with equal sum as separate indices, particularly at zero. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Polynomial

private abbrev Alg := ↥(algebraicClosure ℚ ℂ)

local instance : Algebra.IsAlgebraic ℚ Alg := algebraicClosure.isAlgebraic ℚ ℂ

local instance : IsAlgClosure ℚ Alg := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsGalois ℚ Alg := ⟨⟩

private theorem clearEvaluation (d : ℤ) (x : Alg) (h : IsIntegral ℤ (d • x))
    (g : ℤ[X]) (L : ℕ) (hl : g.natDegree ≤ L) :
    IsIntegral ℤ ((d:Alg)^L * aeval x g) := by
  rw [aeval_eq_sum_range,Finset.mul_sum]
  apply IsIntegral.sum
  intro i hi
  have t : i ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hl
  have e : (d:Alg)^L * (g.coeff i • x^i) =
      g.coeff i • ((d:Alg)^(L-i) * (d • x)^i) := by
    simp only [zsmul_eq_mul,mul_pow]
    rw [show (d:Alg)^L = (d:Alg)^(L-i) * (d:Alg)^i by rw [← pow_add,Nat.sub_add_cancel t]]
    ring
  rw [e]
  exact (((isIntegral_intCast d).pow (L-i)).mul (h.pow i)).zsmul _

private theorem integralFixed (x : Alg) (hx : IsIntegral ℤ x)
    (hfixed : ∀ σ : Alg ≃ₐ[ℚ] Alg, σ x = x) : ∃ k : ℤ, x = k := by
  obtain ⟨q,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr hfixed
  have iq : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ Alg).injective).mp hx
  obtain ⟨k,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  exact ⟨k,by simp⟩

private def subtotal (s : Finset Alg) := ∑ z ∈ s, z

private theorem stableSum (T : Finset Alg)
    (stable : ∀ (σ : Alg ≃ₐ[ℚ] Alg) z, z ∈ T ↔ σ z ∈ T)
    (s : Finset (Finset Alg)) (hs : ∀ U, U ∈ s ↔ U ⊆ T ∧ subtotal U ≠ 0)
    (g : ℤ[X]) (σ : Alg ≃ₐ[ℚ] Alg) :
    σ (∑ U ∈ s, aeval (subtotal U) g) = ∑ U ∈ s, aeval (subtotal U) g := by
  let e := σ.toEquiv.finsetCongr
  have v (U : Finset Alg) : subtotal (e U) = σ (subtotal U) := by
    simp [e,subtotal,Equiv.finsetCongr_apply,Finset.sum_map]
  rw [map_sum]
  refine Finset.sum_equiv e (fun U => ?_) (fun U _ => ?_)
  · rw [hs,hs,v,map_ne_zero_iff σ σ.injective]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h z hz
      change z ∈ U.map σ.toEquiv.toEmbedding at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      exact (stable σ x).mp (h hx)
    · intro h z hz
      exact (stable σ z).mpr (h (Finset.mem_map_of_mem _ hz))
  · rw [v]
    simp only [aeval_eq_sum_range,zsmul_eq_mul,map_sum,map_mul,map_intCast,map_pow]

private theorem noAlgebraicHalfTurn (x : Alg) :
    Complex.exp (x:ℂ) ≠ -1 := by
  classical
  intro turn
  let T := ((minpoly ℚ x).aroots Alg).toFinset
  have mem (y : Alg) : y ∈ T ↔ aeval y (minpoly ℚ x) = 0 := by
    have nz := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) x)
    simp only [T,Multiset.mem_toFinset,mem_aroots,nz,ne_eq,not_false_eq_true,true_and]
  have stable (σ : Alg ≃ₐ[ℚ] Alg) (y : Alg) : y ∈ T ↔ σ y ∈ T := by
    rw [mem,mem,aeval_algHom_apply,map_eq_zero_iff σ σ.injective]
  let Z := T.powerset.filter fun U => subtotal U = 0
  let s := T.powerset.filter fun U => subtotal U ≠ 0
  have hs (U) : U ∈ s ↔ U ⊆ T ∧ subtotal U ≠ 0 := by
    simp only [s,Finset.mem_filter,Finset.mem_powerset]
  have cnt : (Z.card:ℤ) ≠ 0 := by
    have p : Z.Nonempty := ⟨∅,by simp [Z,subtotal]⟩
    exact_mod_cast (Finset.card_pos.mpr p).ne'
  letI : Algebra.IsAlgebraic ℤ Alg :=
    ⟨fun y => (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y)⟩
  obtain ⟨d,hd,int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (s.image subtotal)
  let emb := algebraMap Alg ℂ
  apply noExponentialRelation s (fun U => emb (subtotal U)) (fun _ => 1) Z.card d cnt hd
  · intro U hU
    exact ⟨(map_ne_zero_iff emb emb.injective).mpr ((hs U).mp hU).2,
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ Alg).mpr (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (subtotal U))).algebraMap⟩
  · intro g L hl
    let y := (d:Alg)^L * ∑ U ∈ s, aeval (subtotal U) g
    have iy : IsIntegral ℤ y := by
      unfold y
      rw [Finset.mul_sum]
      exact IsIntegral.sum _ fun U hU =>
        clearEvaluation d _ (int _ (Finset.mem_image_of_mem subtotal hU)) g L hl
    obtain ⟨k,hk⟩ := integralFixed y iy fun σ => by
      unfold y
      rw [map_mul,map_pow,map_intCast,stableSum T stable s hs g σ]
    refine ⟨k,?_⟩
    have c := congrArg emb hk
    have ev (z : Alg) : emb (aeval z g) = aeval (emb z) g := by
      simp only [aeval_eq_sum_range,zsmul_eq_mul,map_sum,map_mul,map_intCast,map_pow]
    simp only [y,map_mul,map_pow,map_intCast,map_sum,ev] at c
    rw [← Complex.ofReal_intCast,← Complex.ofReal_pow] at c
    simpa only [Int.cast_one,one_mul,Complex.re_ofReal_mul,Complex.intCast_re]
      using congrArg Complex.re c
  · have H : (∏ z ∈ T, (1 + Complex.exp (emb z))) = 0 := by
      refine Finset.prod_eq_zero ((mem x).mpr (minpoly.aeval ℚ x)) ?_
      change 1 + Complex.exp (x:ℂ) = 0
      rw [turn,add_neg_cancel]
    rw [Finset.prod_one_add] at H
    have eq (U : Finset Alg) :
        (∏ z ∈ U, Complex.exp (emb z)) = Complex.exp (emb (subtotal U)) := by
      rw [subtotal,map_sum,Complex.exp_sum]
    simp_rw [eq] at H
    rw [← Finset.sum_filter_add_sum_filter_not T.powerset (fun U => subtotal U = 0)] at H
    have hz : (∑ U ∈ Z, Complex.exp (emb (subtotal U))) = (Z.card:ℂ) := by
      calc
        _ = ∑ _U ∈ Z, (1:ℂ) := Finset.sum_congr rfl fun U hu => by
          rw [(Finset.mem_filter.mp hu).2,map_zero,Complex.exp_zero]
        _ = _ := by simp
    rw [hz] at H
    simpa only [Int.cast_natCast,Int.cast_one,one_mul] using H

-- 112:11-16 Pi is transcendental: otherwise πi would be algebraic with exponential minus one.
theorem p112_l11_pi : Transcendental ℚ Real.pi := by
  intro h
  have a : IsAlgebraic ℚ (algebraMap ℝ ℂ Real.pi) := h.algebraMap
  have b : IsAlgebraic ℚ ((Real.pi:ℂ)*Complex.I) := a.mul Complex.isIntegral_rat_I.isAlgebraic
  exact noAlgebraicHalfTurn ⟨_,mem_algebraicClosure_iff.mpr b⟩ Complex.exp_pi_mul_I

abbrev TranscendentalPi := p112_l11_pi

end Tao.Analysis1.Chapter05
