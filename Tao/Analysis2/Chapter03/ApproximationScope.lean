import Tao.Analysis2.Chapter03.PolynomialDensity
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.MvPolynomial.Eval

/-! Remarks 3.8.20–21 (PDF 77). Failure on the line and an extension to compact
Euclidean sets. The latter uses the general theorem named in the text. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Topology Set Polynomial

theorem remark_3_8_20 (P : ℝ → ℝ) (hp : PolynomialOn univ P) :
    ∀ M : ℝ, ∃ x : ℝ, M < |Real.exp x - P x| := by
  obtain ⟨p,he⟩ := polynomialBridge.mp hp
  intro M
  obtain ⟨x,hx,h⟩ := ((Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*M))).and
    (p.tendsto_div_exp_atTop.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hx' := (div_lt_iff₀ (Real.exp_pos x)).mp h
  refine ⟨x,lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [he (mem_univ x)]
  linarith

abbrev ExponentialDistanceUnbounded := remark_3_8_20

theorem p077_l15 :
    ¬ ∃ P : ℕ → ℝ → ℝ, (∀ n, PolynomialOn univ (P n)) ∧
      UniformLimitIn RealDistance P Real.exp := by
  rintro ⟨P,hp,hu⟩
  obtain ⟨N,_,hN⟩ := hu 1 zero_lt_one
  obtain ⟨x,hx⟩ := remark_3_8_20 (P (N+1)) (hp _) 1
  rw [abs_sub_comm] at hx
  exact hx.not_ge (hN (N+1) (by omega) x).le

abbrev ExponentialNotUniformPolynomialLimit := p077_l15

variable {n : ℕ}

abbrev EuclideanCoordinates (n : ℕ) := PiLp 2 (fun _ : Fin n => ℝ)

def coordinateAlgebra (K : Set (EuclideanCoordinates n)) : Subalgebra ℝ C(K, ℝ) where
  carrier := {u | ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : K, u x = MvPolynomial.eval x.val.ofLp p}
  algebraMap_mem' c := ⟨MvPolynomial.C c,fun x => by simp⟩
  add_mem' := by
    rintro u v ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by simp [hp,hq]⟩
  mul_mem' := by
    rintro u v ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun x => by simp [hp,hq]⟩

theorem coordinatesSeparate (K : Set (EuclideanCoordinates n)) :
    (coordinateAlgebra K).SeparatesPoints := by
  intro x y hxy
  have h : ∃ i, x.val i ≠ y.val i := by
    by_contra! he
    apply hxy
    exact Subtype.ext (WithLp.ofLp_injective 2 (funext he))
  obtain ⟨i,hi⟩ := h
  let u : C(K,ℝ) := ⟨fun x => x.val i,(PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val⟩
  have hu : u ∈ coordinateAlgebra K := ⟨MvPolynomial.X i,fun t => (MvPolynomial.eval_X (f := t.val.ofLp) i).symm⟩
  exact ⟨fun t : K => t.val i,⟨u,hu,rfl⟩,hi⟩

theorem remark_3_8_21 (K : Set (EuclideanCoordinates n)) (hk : IsCompact K)
    (f : K → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : MvPolynomial (Fin n) ℝ) (P F : ↥(BoundedFunctions K RealDistance)),
      (∀ x, P.val x = MvPolynomial.eval x.val.ofLp p) ∧ F.val = f ∧
      UniformDistance RealDistance F P < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨⟨u,hu⟩,h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (coordinateAlgebra K) (coordinatesSeparate K) f hf _ (half_pos hε)
  obtain ⟨p,hp⟩ := hu
  have hb (g : K → ℝ) (hg : Continuous g) : BoundedRangeIn RealDistance g := by
    have hc : CompactSubset RealDistance (range g) :=
      (compactBridge _).mpr (isCompact_range hg)
    exact (corollary_1_5_6 example_1_1_4 _ hc).2
  refine ⟨p,⟨u,hb _ u.continuous⟩,⟨f,hb _ hf⟩,hp,rfl,?_⟩
  refine lt_of_le_of_lt (uniformDistanceLe (half_pos hε).le (fun x => ?_)) (half_lt_self hε)
  change |f x - u x| ≤ ε/2
  rw [abs_sub_comm]
  exact (h x).le

abbrev MultivariateWeierstrass := @remark_3_8_21

end

end Tao.Analysis2.Chapter03
