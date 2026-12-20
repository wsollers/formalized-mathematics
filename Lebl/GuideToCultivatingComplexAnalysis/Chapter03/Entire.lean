import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Modulus
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Metric Bornology Chapter02
open scoped Topology Polynomial
variable {f : ℂ → ℂ} {a b : ℂ} {M : ℝ}

def definition_3_3_9 (f : ℂ → ℂ) := Differentiable ℂ f
abbrev Entire := definition_3_3_9

theorem theorem_3_3_10 (d : Entire f) (h : IsBounded (range f)) : ∃ a, ∀ z, f z = a :=
  Differentiable.exists_const_forall_eq_of_bounded d h
abbrev Liouville := @theorem_3_3_10

lemma boundedConstant (d : Differentiable ℂ f) (h : ∀ z, ‖f z‖ ≤ M) : ∃ a, ∀ z, f z = a :=
  theorem_3_3_10 d (isBounded_iff_forall_norm_le.mpr ⟨M,by rintro _ ⟨z,rfl⟩; exact h z⟩)

theorem p080_l17 (d : Differentiable ℂ f) (p z : ℂ) :
    HasSum (fun n => taylor f p n * (z-p)^n) (f z) := by
  simpa [taylor,div_eq_mul_inv,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
    Complex.hasSum_taylorSeries_of_entire d p z
abbrev EntireTaylor := @p080_l17

theorem exercise_3_3_28 (d : Differentiable ℂ f) (h : ∀ z, ‖f z‖ ≤ Real.exp z.re) :
    ∃ a, ∀ z, f z = a*exp z := by
  obtain ⟨a,e⟩ := boundedConstant (d.div differentiable_exp exp_ne_zero)
    (M := 1) (fun z => by
      simp only [Pi.div_apply,norm_div,norm_exp]; exact (div_le_one (Real.exp_pos _)).mpr (h z))
  exact ⟨a,fun z => (div_eq_iff (exp_ne_zero _)).mp (e z)⟩
abbrev ExponentialMajorant := @exercise_3_3_28

theorem p080_l24 (d : Differentiable ℂ f) {n : ℕ} (m : 0 < M)
    (h : ∀ z, ‖f z‖ ≤ M*(1+‖z‖)^n) {k : ℕ} (v : n < k) : taylor f 0 k = 0 := by
  by_contra e
  have p := norm_pos_iff.mpr e
  let r := 1 + M * 2^n / ‖taylor f 0 k‖
  have hr : 1 < r := by unfold r; linarith [show 0 < M*2^n / ‖taylor f 0 k‖ by positivity]
  have a : 0 < r := zero_lt_one.trans hr
  have q := (theorem_3_3_8 d.differentiableOn a k (p := 0)).2
  obtain ⟨z,hz,b,_⟩ := maxValue (isCompact_sphere (0:ℂ) r)
    ⟨r,by simp [mem_sphere,abs_of_pos a]⟩ d.continuous.continuousOn
  rw [b] at q
  have w := h z
  rw [show ‖z‖ = r by simpa [mem_sphere] using hz] at w
  have t : ‖taylor f 0 k‖ * (r^n*r) ≤ M * (2*r)^n := by
    rw [← pow_succ]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le v) p.le).trans
      (((le_div_iff₀ (by positivity)).mp q).trans
        (w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith : 1+r ≤ 2*r) n) m.le)))
  rw [mul_pow] at t
  have j : M*2^n < ‖taylor f 0 k‖*r := by unfold r; field_simp; linarith
  exact (mul_lt_mul_of_pos_right j (pow_pos a n)).not_ge (by linarith)
abbrev HigherCoefficientsVanish := @p080_l24

open Polynomial in
theorem exercise_3_3_29 (d : Differentiable ℂ f) (n : ℕ) (m : 0 < M)
    (h : ∀ z, ‖f z‖ ≤ M*(1+‖z‖)^n) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z, f z = P.eval z := by
  let P := ∑ k ∈ Finset.range (n+1), C (taylor f 0 k) * X^k
  refine ⟨P,?_,fun z => ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    unfold P
    rw [finset_sum_coeff]
    exact Finset.sum_eq_zero fun k hk => by
      have l := Finset.mem_range.mp hk
      simp [coeff_C_mul,coeff_X_pow,show k ≠ i by omega,show i ≠ k by omega]
  · rw [← (p080_l17 d 0 z).tsum_eq,tsum_eq_sum (s := Finset.range (n+1)) (by
      intro k hk
      rw [p080_l24 d m h (show n < k by simp at hk; omega),zero_mul])]
    simp [P,eval_finsetSum]
abbrev PolynomialGrowth := @exercise_3_3_29

theorem exercise_3_3_30 (d : Differentiable ℂ f) (h : ∀ z, 0 < (f z).im) :
    ∃ a, ∀ z, f z = a := by
  have m (z) : f z ∈ upper := h z
  obtain ⟨a,e⟩ := boundedConstant (f := cay ∘ f)
    (fun z => (p035_l15.2.1 _ (m z)).comp _ (d z))
    (M := 1) (fun z => (show ‖cay (f z)‖ < 1 from p035_l15.1.mapsTo (m z)).le)
  exact ⟨f 0,fun z => p035_l15.1.injOn (m z) (m 0) ((e z).trans (e 0).symm)⟩
abbrev UpperRangeConstant := @exercise_3_3_30

theorem exercise_3_3_31 (d : Differentiable ℂ f) (v : a ≠ b)
    (h : ∀ z, f z ∉ segment ℝ a b) : ∃ c, ∀ z, f z = c := by
  let F := fun z => 4*(f z-a)/(b-a)-2
  have n := sub_ne_zero.mpr v.symm
  have m (z) : F z ∈ cut := by
    by_contra j
    simp only [cut,mem_setOf_eq,not_or,not_not,not_lt] at j
    let t := ((F z).re+2)/4
    obtain ⟨l,u⟩ := abs_le.mp j.2
    apply h z
    refine ⟨1-t,t,by unfold t; linarith,by unfold t; linarith,by ring,?_⟩
    have r : ((F z).re : ℂ) = F z := by rw [← re_add_im (F z)] <;> simp [j.1]
    rw [Complex.real_smul,Complex.real_smul]
    unfold t; push_cast; rw [r]; unfold F; field_simp; ring
  obtain ⟨bij,_,g,inv,dg⟩ := exercise_2_2_17.2
  have mg := inv.1.mapsTo bij.surjOn
  have D : Differentiable ℂ F := by unfold F; fun_prop
  obtain ⟨c,e⟩ := boundedConstant (f := g ∘ F)
    (fun z => (dg _ (m z)).comp _ (D z)) (M := 1) (fun z => (mg (m z)).1.le)
  refine ⟨f 0,fun z => ?_⟩
  have q : F z = F 0 := by
    rw [← inv.2 (m z),← inv.2 (m 0)]
    exact congrArg jouk ((e z).trans (e 0).symm)
  unfold F at q
  field_simp at q
  linear_combination q / 4
abbrev OmittedSegment := @exercise_3_3_31

theorem exercise_3_3_32 : ∃ f : ℂ → ℂ, Holomorphic f disc ∧ f '' disc = univ := by
  obtain ⟨b,_,g,i,d⟩ := p035_l15
  let F := fun z => (((-I*g z)^2)-1)^2
  refine ⟨F,fun z hz => (((d z hz).const_mul (-I) |>.pow 2).sub_const 1).pow 2,
    eq_univ_of_forall fun y => ?_⟩
  obtain ⟨w,hw,v⟩ : ∃ w : ℂ, 0 ≤ w.re ∧ w^2 = y := by
    by_cases u : 0 ≤ (Complex.sqrt y).re
    · exact ⟨_,u,rootSquare y⟩
    · exact ⟨-Complex.sqrt y,by simpa using le_of_not_ge u,by rw [neg_sq,rootSquare]⟩
  have t : w+1 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  obtain ⟨z,hz,l⟩ := exercise_2_2_16_b.1.surjOn t
  have r : I*z ∈ upper := by simpa [upper] using (show 0 < z.re from hz)
  refine ⟨cay (I*z),b.mapsTo r,?_⟩
  unfold F
  dsimp only at l
  rw [i.1 r,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul,l,add_sub_cancel_right,v]
abbrev SurjectiveDiscFunction := exercise_3_3_32

open Polynomial
variable {P : ℂ[X]}

theorem p080_l11 (h : 0 < P.degree) :
    Entire (fun z => P.eval z) ∧ ¬ IsBounded (range (fun z => P.eval z)) := by
  refine ⟨fun z => (P.hasDerivAt z).differentiableAt,?_⟩
  intro b
  obtain ⟨C,k⟩ := isBounded_iff_forall_norm_le.mp b
  obtain ⟨z,hz⟩ := ((P.tendsto_norm_atTop h tendsto_norm_cobounded_atTop).eventually
    (eventually_gt_atTop C)).exists
  exact hz.not_ge (k _ (mem_range_self z))
abbrev EntirePolynomialUnbounded := @p080_l11

theorem p081_l05 (h : 0 < P.degree) (v : ∀ z, P.eval z ≠ 0) :
    let R := fun z => (P.eval z)⁻¹
    Entire R ∧ Tendsto R (cobounded ℂ) (𝓝 0) ∧ IsBounded (range R) := by
  intro R
  have d : Differentiable ℂ R := fun z => (P.hasDerivAt z).differentiableAt.inv (v z)
  have t : Tendsto R (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded.comp
    (tendsto_norm_atTop_iff_cobounded.mp (P.tendsto_norm_atTop h tendsto_norm_cobounded_atTop))
  refine ⟨d,t,?_⟩
  rw [Metric.cobounded_eq_cocompact] at t
  exact (⟨⟨R,d.continuous⟩,t⟩ : ZeroAtInftyContinuousMap ℂ ℂ).isBounded_range
abbrev RootlessReciprocalDecay := @p081_l05

theorem theorem_3_3_11 (h : 0 < P.degree) : ∃ z, P.eval z = 0 :=
  Complex.exists_root h
abbrev ComplexPolynomialRoot := @theorem_3_3_11

theorem p081_l19 (h : P.eval a = 0) :
    ∃ Q : ℂ[X], P = Q * (X-C a) ∧ Q.natDegree = P.natDegree - 1 := by
  refine ⟨P /ₘ (X-C a),?_,by rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]⟩
  rw [mul_comm]; exact (mul_divByMonic_eq_iff_isRoot.mpr h).symm
abbrev RemoveRoot := @p081_l19

theorem exercise_3_3_33 (P : ℂ[X]) : ∃ a : ℂ, ∃ Z : Multiset ℂ,
    Z.card = P.natDegree ∧ ∀ z, P.eval z = a * (Z.map fun w => z-w).prod :=
  ⟨P.leadingCoeff,P.roots,(IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
    (IsAlgClosed.splits P).eval_eq_prod_roots⟩
abbrev LinearFactorization := exercise_3_3_33

theorem exercise_3_3_34 (h : ∀ z, deriv (fun w => P.eval w) z ≠ 0) :
    (∃ a b : ℂ, a ≠ 0 ∧ ∀ z, P.eval z = a*z+b) ∧ (fun z => P.eval z) ∈ Automorphisms univ := by
  have e : P.derivative.natDegree = 0 := by
    by_contra j
    obtain ⟨z,v⟩ := theorem_3_3_11 (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero j))
    exact h z ((P.hasDerivAt z).deriv.trans v)
  rw [natDegree_derivative] at e
  have t := eq_X_add_C_of_natDegree_le_one (p := P) (by omega)
  have v : P.coeff 1 ≠ 0 := by
    have H := h 0
    conv at H => lhs; arg 1; ext w; rw [t]; simp
    simpa using H
  have l : (fun z => P.eval z) = fun z => P.coeff 1 * z + P.coeff 0 := by
    funext z; conv_lhs => rw [t]
    simp
  exact ⟨⟨_,_,v,congrFun l⟩,l.symm ▸ exercise_2_2_14 _ (P.coeff 0) v⟩
abbrev PolynomialJacobian := @exercise_3_3_34

theorem exercise_3_3_35 (h : 0 < P.degree) : Function.Surjective (fun z => P.eval z) := by
  intro w
  obtain ⟨z,hz⟩ := theorem_3_3_11 (P := P-C w) (by
    rwa [← natDegree_pos_iff_degree_pos,natDegree_sub_C,natDegree_pos_iff_degree_pos])
  exact ⟨z,by simpa [sub_eq_zero] using hz⟩
abbrev NonconstantPolynomialOnto := @exercise_3_3_35

theorem p081_l30 (d : Differentiable ℂ f) (M : ℝ) :
    IsClosed {z | ‖f z‖ = M} := isClosed_eq d.continuous.norm continuous_const
abbrev ClosedModulusLevel := @p081_l30

theorem exercise_3_3_36_a (d : Differentiable ℂ f) (n : ¬∃ c, ∀ z, f z = c)
    (v : ∀ z, f z ≠ 0) (m : 0 < M) : ∃ z, ‖f z‖ = M := by
  obtain ⟨x,hx⟩ : ∃ x, ‖f x‖ ≤ M := by
    by_contra! e
    obtain ⟨c,k⟩ := boundedConstant (d.inv v) (M := M⁻¹)
      (fun z => by simpa [one_div] using one_div_le_one_div_of_le m (e z).le)
    exact n ⟨c⁻¹,fun z => by rw [← k z]; simp⟩
  obtain ⟨y,hy⟩ : ∃ y, M ≤ ‖f y‖ := by
    by_contra! e; exact n (boundedConstant d (M := M) fun z => (e z).le)
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
    d.continuous.norm.continuousOn ⟨hx,hy⟩
  exact ⟨z,hz⟩
abbrev EveryPositiveLevel := @exercise_3_3_36_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
