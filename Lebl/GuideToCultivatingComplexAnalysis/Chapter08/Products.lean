import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Zeros
import Mathlib.Analysis.SpecialFunctions.Log.Summable

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Complex Chapter02 Chapter05
open scoped Topology

variable {a f : ℕ → ℂ} {L : ℂ}

def prefixProd {R : Type*} [CommMonoid R] (f : ℕ → R) (N : ℕ) :=
  ∏ i ∈ Finset.range N, f i

def orderedProd (f : ℕ → ℂ) (L : ℂ) := Tendsto (prefixProd f) atTop (𝓝 L)

def definition_8_1_1 (a : ℕ → ℂ) := ∃ L, orderedProd (fun n => 1 + a n) L
abbrev ProductConverges := definition_8_1_1

def p195_l30 (a : ℕ → ℂ) := ∃ b, Tendsto (prefixProd fun n => 1 + ‖a n‖) atTop (𝓝 b)
abbrev AbsoluteProduct := p195_l30

def p197_l77 (a : ℕ → ℂ) (L : ℂ) :=
  AbsoluteProduct a ∧ orderedProd (fun n => 1 + a n) L
abbrev AbsoluteProductTo := p197_l77

def p195_l35 (f : ℕ → ℂ) := ∃ L ≠ 0, orderedProd f L
abbrev NonzeroProductConvention := p195_l35

def p196_l93 (f : ℕ → ℂ) := ∃ k : ℕ, NonzeroProductConvention (fun i => f (i+k))
abbrev NonzeroTailConvention := p196_l93

theorem p195_l05 {U : Set ℂ} {g : ℂ → ℂ} (o : IsOpen U) (d : Holomorphic g U)
    (s : ({0,1,I} : Set ℂ) ⊆ U) (h : ∀ z ∈ ({0,1,I} : Set ℂ), SimpleZero g z) :
    ∃ G, Holomorphic G U ∧ (∀ z ∈ U, g z = G z * z * (z-1) * (z-I)) ∧
      ((∀ z ∈ U, g z = 0 → z ∈ ({0,1,I} : Set ℂ)) → ∀ z ∈ U, G z ≠ 0) := by
  classical
  let S : Finset ℂ := {0,1,I}
  have e : (S : Set ℂ) = {0,1,I} := by simp [S]
  obtain ⟨G,u,b,c⟩ := factorList o S (fun _ => 1) d (e.symm ▸ s)
    (fun z hz => h z (e ▸ (show z ∈ (S : Set ℂ) from hz)))
  refine ⟨G,u,fun z hz => ?_,fun t z hz v => ?_⟩
  · rw [c _ hz]
    have v : (1 : ℂ) ≠ I := fun h => by simpa using congrArg Complex.im h
    simp [S,Finset.prod_insert,I_ne_zero.symm,v]; ring
  · have q := t z hz (by rw [c _ hz,v,mul_zero])
    exact b z (show z ∈ (S : Set ℂ) by rwa [e]) v
abbrev ThreeSimpleFactors := @p195_l05

theorem p195_l37 (z : ℂ) :
    Multipliable (fun n : ℤ => z - Real.pi*n) ↔ ∃ n : ℤ, z = Real.pi*n := by
  classical
  let g := fun n : ℤ => z - Real.pi*n
  constructor
  · rintro ⟨L,h⟩
    by_contra! t
    have p : Tendsto (fun s : Finset ℤ => ∏ i ∈ s, g i) atTop (𝓝 L) := h
    obtain ⟨s,b⟩ := eventually_atTop.mp (p.norm.eventually (gt_mem_nhds
      (show ‖L‖ < ‖L‖+1 by linarith)))
    let P := ∏ i ∈ s, g i
    have v : 0 < ‖P‖ := norm_pos_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (t i))
    obtain ⟨M,m⟩ := s.finite_toSet.bddAbove
    obtain ⟨N,q⟩ := exists_nat_gt (max (M:ℝ) (((‖L‖+1)/‖P‖+‖z‖)/Real.pi))
    obtain ⟨j,r⟩ := max_lt_iff.mp q
    have w : (N:ℤ) ∉ s := fun i => j.not_ge (by exact_mod_cast m i)
    have a : ‖∏ i ∈ insert (N:ℤ) s, g i‖ < ‖L‖+1 :=
      b _ (Finset.subset_insert _ _)
    rw [Finset.prod_insert w,norm_mul] at a
    have d := (lt_div_iff₀ v).mpr a
    have e := norm_sub_norm_le ((Real.pi:ℂ)*(N:ℤ)) z
    rw [norm_sub_rev,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,
      Int.cast_natCast,Complex.norm_natCast] at e
    have k := (div_lt_iff₀ Real.pi_pos).mp r
    simp only [g,Int.cast_natCast] at d
    linarith
  rintro ⟨n,t⟩
  exact (show HasProd g 0 from hasProd_zero_of_exists_eq_zero ⟨n,sub_eq_zero.mpr t⟩).multipliable
abbrev UnnormalizedSineFactors := p195_l37

theorem p196_l04 (h : ∃ i, f i = 0) : orderedProd f 0 :=
  (show HasProd f 0 from hasProd_zero_of_exists_eq_zero h).tendsto_prod_nat
abbrev VanishingFactor := @p196_l04

theorem p196_l08 (h : orderedProd f L) (v : L ≠ 0) :
    (∀ i, f i ≠ 0) ∧ (∀ i, prefixProd f (i+1) / prefixProd f i = f i) ∧
    Tendsto f atTop (𝓝 1) := by
  have b (i) : f i ≠ 0 := fun e => v (tendsto_nhds_unique h (p196_l04 ⟨i,e⟩))
  have q (i) : prefixProd f (i+1) / prefixProd f i = f i := by
    have n : prefixProd f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => b j
    rw [show prefixProd f (i+1) = prefixProd f i * f i from Finset.prod_range_succ _ _,
      mul_div_cancel_left₀ _ n]
  unfold orderedProd at h
  refine ⟨b,q,?_⟩
  have t := ((tendsto_add_atTop_iff_nat 1).mpr h).div h v
  rw [div_self v] at t
  exact t.congr (fun i => q i)
abbrev ProductRatioLimit := @p196_l08

theorem p196_l15 (h : orderedProd (fun n => 1 + a n) L) (v : L ≠ 0) :
    Tendsto a atTop (𝓝 0) := by
  simpa using (p196_l08 h v).2.2.sub_const 1
abbrev IncrementLimit := @p196_l15

lemma majOne (a : ℕ → ℂ) (n : ℕ) : 1 ≤ prefixProd (fun i => 1 + ‖a i‖) n :=
  Finset.one_le_prod fun _ _ => le_add_of_nonneg_right (norm_nonneg _)

lemma majInc (a : ℕ → ℂ) {m n : ℕ} (h : m ≤ n) :
    (∑ i ∈ Finset.range n, ‖a i‖) - (∑ i ∈ Finset.range m, ‖a i‖) ≤
      prefixProd (fun i => 1 + ‖a i‖) n - prefixProd (fun i => 1 + ‖a i‖) m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have j := mul_le_mul_of_nonneg_right (majOne a n) (norm_nonneg (a n))
    unfold prefixProd at *
    rw [Finset.sum_range_succ,Finset.prod_range_succ]; nlinarith

theorem p196_l27 (a : ℕ → ℂ) :
    Monotone (prefixProd fun i => 1 + ‖a i‖) ∧
    ∀ n, prefixProd (fun i => 1 + ‖a i‖) n ≤ Real.exp (∑ i ∈ Finset.range n, ‖a i‖) := by
  refine ⟨monotone_nat_of_le_succ fun n => ?_,fun n =>
    Real.prod_one_add_le_exp_sum _ (fun i => norm_nonneg (a i))⟩
  have b := majOne a n
  unfold prefixProd at *
  rw [Finset.prod_range_succ]
  exact le_mul_of_one_le_right (by linarith) (by simp)
abbrev MajorantProductBounds := p196_l27

theorem p196_l65 {x : ℝ} (h : 0 ≤ x) (l : x < 1) :
    x ≤ 2*Real.log (1+x) ∧ Real.log (1+x) ≤ x := by
  have t := Real.le_log_one_add_of_nonneg h
  have u : x/2 ≤ 2*x/(x+2) := (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    (by nlinarith)
  exact ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)]⟩
abbrev RealIncrementLogBounds := @p196_l65

theorem proposition_8_1_2 : AbsoluteProduct a ↔ Summable (fun i => ‖a i‖) := by
  constructor
  · rintro ⟨b,h⟩
    apply summable_of_sum_range_le (c := b) (fun i => norm_nonneg _)
    intro n
    have q := majInc a (Nat.zero_le n)
    have u := (p196_l27 a).1.ge_of_tendsto h n
    simp [prefixProd] at q u
    linarith
  · intro h
    exact ⟨_,(Real.multipliable_one_add_of_summable h).hasProd.tendsto_prod_nat⟩
abbrev ProductSumCriterion := @proposition_8_1_2

theorem p196_l88 (h : AbsoluteProduct a) : Tendsto a atTop (𝓝 0) ∧ Summable a :=
  let t := (proposition_8_1_2.mp h).of_norm
  ⟨t.tendsto_atTop_zero,t⟩
abbrev AbsolutelySummableIncrements := @p196_l88

lemma rightNonzero (b : ∀ n, -1 < (a n).re) (i) : 1 + a i ≠ 0 := by
  intro e
  have t := congrArg Complex.re e
  simp only [add_re,one_re,zero_re] at t
  linarith [b i]

theorem proposition_8_1_3 (h : AbsoluteProduct a) :
    ProductConverges a ∧ ((∀ n, -1 < (a n).re) →
      Summable (fun i => ‖log (1+a i)‖) ∧
      orderedProd (fun i => 1+a i) (exp (∑' i, log (1+a i))) ∧
      exp (∑' i, log (1+a i)) ≠ 0) := by
  have t := Complex.summable_log_one_add_of_summable (p196_l88 h).2
  exact ⟨⟨_,(Complex.multipliable_one_add_of_summable (p196_l88 h).2).hasProd.tendsto_prod_nat⟩,
    fun b => ⟨t.norm,(Complex.hasProd_of_hasSum_log (rightNonzero b) t.hasSum).tendsto_prod_nat,
      exp_ne_zero _⟩⟩
abbrev PrincipalLogProduct := @proposition_8_1_3

theorem p197_l84 (h : AbsoluteProduct a) : NonzeroTailConvention (fun n => 1+a n) := by
  obtain ⟨k,b⟩ := eventually_atTop.mp (((continuous_re.tendsto _).comp (p196_l88 h).1).eventually
    (lt_mem_nhds (show -1 < (0:ℂ).re by simp)))
  have s : AbsoluteProduct (fun i => a (i+k)) :=
    proposition_8_1_2.mpr ((summable_nat_add_iff k).mpr (proposition_8_1_2.mp h))
  obtain ⟨_,t,v⟩ := (proposition_8_1_3 s).2 (fun i => b _ (Nat.le_add_left _ _))
  exact ⟨k,_,v,t⟩
abbrev NonvanishingAbsoluteTail := @p197_l84

theorem p197_l57 (h : ∀ i, f i ≠ 0) (N : ℕ) :
    exp (∑ i ∈ Finset.range N, log (f i)) = prefixProd f N ∧
    ∃ k : ℤ, (∑ i ∈ Finset.range N, log (f i)) =
      log (prefixProd f N) + k * (2 * Real.pi * I) := by
  have e : exp (∑ i ∈ Finset.range N, log (f i)) = prefixProd f N := by
    rw [Complex.exp_sum]; simp [prefixProd,exp_log,h]
  exact ⟨e,exp_eq_exp_iff_exists_int.mp (e.trans
    (exp_log (show prefixProd f N ≠ 0 from Finset.prod_ne_zero_iff.mpr fun i _ => h i)).symm)⟩
abbrev FiniteLogAmbiguity := @p197_l57

theorem p197_l59 : ∃ w : ℂ, 0 < w.re ∧ 4 * log w ≠ log (w^4) := by
  let x := (Real.pi : ℂ)/3 * I
  have t : x.im = Real.pi/3 := by simp [x]
  have b : exp x = Complex.cos ((Real.pi : ℂ)/3) + Complex.sin ((Real.pi : ℂ)/3)*I :=
    Complex.exp_mul_I _
  refine ⟨exp x,?_,fun h => ?_⟩
  · rw [b,show (Real.pi:ℂ)/3 = ((Real.pi/3 : ℝ):ℂ) by push_cast; rfl,
      ← ofReal_cos,← ofReal_sin]
    simp [Real.cos_pi_div_three]
  rw [log_exp (by rw [t]; linarith [Real.pi_pos]) (by rw [t]; linarith [Real.pi_pos])] at h
  have q := log_im_le_pi ((exp x)^4)
  rw [← h] at q
  norm_num [t] at q
  linarith [Real.pi_pos]
abbrev FourPrincipalLogsWrap := p197_l59

theorem p197_l75 : (∀ n : ℕ, exp (2 * Real.pi * I) = (1 : ℂ)) ∧
    ¬ ∃ L : ℂ, Tendsto (fun n : ℕ => ∑ _i ∈ Finset.range n, (2 * Real.pi * I : ℂ))
      atTop (𝓝 L) := by
  refine ⟨fun _ => exp_two_pi_mul_I,?_⟩
  rintro ⟨L,h⟩
  have t := ((tendsto_add_atTop_iff_nat 1).mpr h).sub h
  simp only [Finset.sum_range_succ,add_sub_cancel_left,sub_self] at t
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    I_ne_zero) (tendsto_nhds_unique tendsto_const_nhds t)
abbrev ShiftedLogDivergence := p197_l75

lemma hasProdOfAbs (h : AbsoluteProductTo a L) : HasProd (fun i => 1+a i) L :=
  (Complex.multipliable_one_add_of_summable (p196_l88 h.1).2).hasProd_iff_tendsto_nat.mpr h.2

theorem proposition_8_1_4 (h : AbsoluteProductTo a 0) : ∃ n, a n = -1 := by
  by_contra! b
  have v (i) : 1 + a i ≠ 0 := by intro e; exact b i (by linear_combination e)
  exact tprod_one_add_ne_zero_of_summable v (proposition_8_1_2.mp h.1)
    (hasProdOfAbs h).tprod_eq
abbrev AbsoluteZeroFactor := @proposition_8_1_4

theorem proposition_8_1_5 (h : AbsoluteProductTo a L) (e : Equiv.Perm ℕ) :
    AbsoluteProductTo (a ∘ e) L :=
  ⟨proposition_8_1_2.mpr (e.summable_iff.mpr (proposition_8_1_2.mp h.1)),
    (e.hasProd_iff.mpr (hasProdOfAbs h)).tendsto_prod_nat⟩
abbrev AbsoluteReordering := @proposition_8_1_5

theorem exercise_8_1_3 {r : ℝ} (b : ∀ n, ‖1+a n‖ ≤ r) (u : r < 1) :
    orderedProd (fun n => 1+a n) 0 ∧ ¬ AbsoluteProduct a := by
  have v := (norm_nonneg _).trans (b 0)
  constructor
  · refine squeeze_zero_norm ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one v u)
    intro n
    unfold prefixProd
    rw [norm_prod]
    simpa using Finset.prod_le_prod (s := Finset.range n) (fun i _ => norm_nonneg (1+a i))
      (fun i _ => b i)
  · intro h
    have t := ((p196_l88 h).1.const_add 1).norm
    have q := le_of_tendsto t (Eventually.of_forall b)
    simp at q
    exact u.not_ge q
abbrev UniformContractionProduct := @exercise_8_1_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
