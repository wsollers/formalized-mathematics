import Lebl.BasicAnalysis1.Chapter02.PowerSeries

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {u v : Sequence} {r z : ℝ}

theorem exercise_2_6_1_a : absolute (fun i => 1/(2:ℝ)^(2*(i+1)+1)) := by
  apply absoluteBridge.mpr
  have g := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_abs_lt_one (by norm_num : |((2:ℝ)^2)⁻¹| < 1))
  apply (g.mul_left (2:ℝ)⁻¹).congr
  intro i
  rw [pow_succ (2:ℝ) (2*(i+1)), one_div, mul_inv, inv_pow, ← pow_mul, mul_comm]
abbrev FourthRatioSeries := exercise_2_6_1_a
theorem exercise_2_6_1_b : ¬seriesConv (fun i => swing i*(idx i-1)/idx i) := by
  intro h
  have g := (proposition_2_5_9 h).abs
  have e (i : ℕ) : |swing i*(idx i-1)/idx i| = 1-reciprocal i := by
    rw [abs_div,abs_mul,swingAbs,one_mul,abs_of_nonneg (by simp [idx]),
      abs_of_pos (idxPos _),reciprocal,sub_div,div_self (idxPos _).ne']
  simp only [e,abs_zero] at g
  have t := tendsto_nhds_unique g (example_2_1_4.const_sub 1)
  norm_num at t
abbrev AlternationWithoutDecay := exercise_2_6_1_b
theorem exercise_2_6_1_c : Conditional (fun i => swing i/(idx i ^ ((1:ℝ)/10))) := by
  obtain ⟨t,g⟩ := p102_l05 (show (0:ℝ)<1/10 by norm_num)
  have h : Conditional (alternating (pTerm (1/10))) := ⟨t,mt g.mp (by norm_num)⟩
  unfold alternating at h
  simpa [pTerm,div_eq_mul_inv] using h
abbrev AlternatingTenthRoots := exercise_2_6_1_c
theorem exercise_2_6_1_d : absolute (fun i => idx i^(i+1)/(idx i+1)^(2*(i+1))) := by
  apply absoluteBridge.mpr
  apply Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_abs_lt_one (by norm_num : |(1:ℝ)/2| < 1)))
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold idx; positivity),pow_mul,← div_pow]
  apply pow_le_pow_left₀ (by unfold idx; positivity)
  rw [div_le_iff₀ (by unfold idx; positivity)]
  nlinarith [sq_nonneg (idx i)]
abbrev RapidRootDecay := exercise_2_6_1_d

theorem noDecay (h : ∀ᶠ i in atTop, 1 ≤ |u i|) : ¬seriesConv u := by
  intro g
  have l := ge_of_tendsto (proposition_2_5_9 g).abs h
  norm_num at l
theorem exercise_2_6_5_a : Radius (fun z n => (2:ℝ)^n*z^n) (1/2) := by
  simp_rw [← mul_pow]
  refine ⟨by norm_num,fun z e => p109_l17.1.2.1 _ ?_,fun z e => p109_l17.1.2.2 _ ?_⟩ <;>
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] <;> linarith
abbrev DoubledGeometricRadius := exercise_2_6_5_a
theorem exercise_2_6_5_b : Radius (Power (fun n => n)) 1 := by
  refine ⟨zero_le_one,fun z h => absoluteBridge.mpr ?_,fun z h => noDecay ?_⟩
  · unfold Power p106_l65; simpa using! summable_pow_mul_geometric_of_norm_lt_one 1
      (r := z) (by rwa [Real.norm_eq_abs])
  · filter_upwards [eventually_ge_atTop 1] with i l
    simp only [Power,p106_l65,abs_mul,Nat.abs_cast,abs_pow]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast l) (one_le_pow₀ h.le)
abbrev WeightedGeometricRadius := exercise_2_6_5_b

theorem evalRatio (u : Sequence) (h : z ≠ 0) (n : ℕ) :
    ratio (Power u z) n = |z| * ratio u n := by
  simp only [ratio,Power,p106_l65,abs_mul,abs_pow,pow_succ,div_eq_mul_inv,mul_inv]
  have p := pow_ne_zero n (abs_ne_zero.mpr h)
  field_simp
  <;> ring
theorem evalNonzero (h : ∀ᶠ i in atTop, u i ≠ 0) (n : z ≠ 0) :
    ∀ᶠ i in atTop, Power u z i ≠ 0 := h.mono fun i e => mul_ne_zero e (pow_ne_zero _ n)
theorem exercise_2_6_9 (h : ∀ᶠ i in atTop, u i ≠ 0) :
    (Tendsto (ratio u) atTop atTop → Radius (Power u) 0) ∧
    (Lim (ratio u) 0 → entire (Power u)) ∧
    (∀ R : ℝ, 0 < R → Lim (ratio u) R → Radius (Power u) (1/R)) := by
  have t {R z : ℝ} (n : z ≠ 0) (s : Lim (ratio u) R) :
      Lim (ratio (Power u z)) (|z| * R) :=
    (s.const_mul _).congr' (Eventually.of_forall fun i => (evalRatio u n i).symm)
  have less {R : ℝ} (s : Lim (ratio u) R) (z : ℝ) (b : |z| * R < 1) :
      absolute (Power u z) := by
    by_cases n : z = 0
    · subst z; exact (p106_l73 u).1
    obtain ⟨r,l,g⟩ := exists_between b
    exact exercise_2_5_6_a (evalNonzero h n) g ((t n s).eventually (gt_mem_nhds l))
  refine ⟨fun g => ⟨le_rfl,fun _ e => (e.not_ge (abs_nonneg _)).elim,fun z e => ?_⟩,
    fun g z => less g z (by simp),fun R p s => ⟨by positivity,
      fun z e => less s z ((lt_div_iff₀ p).mp e),fun z e => ?_⟩⟩
  · apply exercise_2_5_6_b (evalNonzero h (abs_pos.mp e))
    simp_rw [funext (evalRatio u (abs_pos.mp e))]
    exact ((tendsto_const_mul_atTop_of_pos e).mpr g).eventually (eventually_ge_atTop _)
  · have n := abs_pos.mp (lt_trans (by positivity) e)
    exact exercise_2_5_6_b (evalNonzero h n)
      ((t n s).eventually_const_le ((div_lt_iff₀ p).mp e))
abbrev RatioRadiusFormula := @exercise_2_6_9
theorem exercise_2_6_5_c : Radius (Power (fun n => Nat.factorial n)) 0 := by
  apply (exercise_2_6_9 (Eventually.of_forall fun i => by positivity)).1
  apply idxTop.congr'; apply Eventually.of_forall; intro i
  simp [ratio,idx,Nat.factorial_succ,(Nat.factorial_pos i).ne',abs_of_pos (show (0:ℝ) < i+1 by positivity)]
abbrev FactorialZeroRadius := exercise_2_6_5_c
theorem exercise_2_6_5_d : entire (fun x n => (x-10)^n / (Nat.factorial (2*n):ℝ)) := by
  intro x
  apply absoluteBridge.mpr
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial |x-10|)
  intro n
  simp only [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (show n ≤ 2*n by omega))
abbrev EvenFactorialEntire := exercise_2_6_5_d
theorem exercise_2_6_5_e : Radius (fun z n => z^(2*n)) 1 := by
  simp_rw [pow_mul]
  refine ⟨zero_le_one,fun z h => p109_l17.1.2.1 _ ?_,fun z h => p109_l17.1.2.2 _ ?_⟩ <;>
    rw [abs_pow] <;> nlinarith [abs_nonneg z]
abbrev EvenGeometricRadius := exercise_2_6_5_e
theorem exercise_2_6_5_f : Radius (fun z n => (Nat.factorial n:ℝ)*z^(Nat.factorial n)) 1 := by
  refine ⟨zero_le_one,fun z e => ?_,fun z e => noDecay (Eventually.of_forall fun i => ?_)⟩
  · apply absoluteBridge.mpr
    apply (summable_nat_add_iff 1).mp
    have m : StrictMono (fun i => Nat.factorial (i+1)) := fun _ _ h =>
      Nat.factorial_lt_of_lt (by omega) (by omega)
    exact (absoluteBridge.mp (exercise_2_6_5_b.2.1 z e)).comp_injective m.injective
  · rw [abs_mul,abs_pow,Nat.abs_cast]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos i)
      (one_le_pow₀ e.le)
abbrev FactorialExponentRadius := exercise_2_6_5_f

theorem p110_l80 :
    (∀ z : ℝ, |z| = 1/2 → ¬seriesConv (fun n => (2:ℝ)^n*z^n)) ∧
    ∀ z : ℝ, |z| = 1 →
      ¬seriesConv (Power (fun n => n) z) ∧ ¬seriesConv (fun n => z^(2*n)) ∧
      ¬seriesConv (fun n => (Nat.factorial n:ℝ)*z^(Nat.factorial n)) := by
  refine ⟨fun z e => noDecay (Eventually.of_forall fun i => ?_),
    fun z e => ⟨noDecay ?_,noDecay (Eventually.of_forall fun i => ?_),
      noDecay (Eventually.of_forall fun i => ?_)⟩⟩
  · rw [← mul_pow,abs_pow,abs_mul,e]; norm_num
  · filter_upwards [eventually_ge_atTop 1] with i hi
    simpa only [Power,p106_l65,abs_mul,Nat.abs_cast,abs_pow,e,one_pow,mul_one] using
      (show (1:ℝ) ≤ i by exact_mod_cast hi)
  · simp [abs_pow,e]
  · rw [abs_mul,abs_pow,e,one_pow,mul_one,Nat.abs_cast]
    exact_mod_cast Nat.factorial_pos i
abbrev FinitePositiveRadiusEndpoints := p110_l80

theorem exercise_2_6_6_a (h : seriesConv (Power u 1)) : inside u 1 := by
  have q : seriesConv u := by unfold Power p106_l65 at h; simpa using h
  exact fun z e => boundedProduct (proposition_2_1_7 ⟨_,proposition_2_5_9 q⟩) (p109_l17.1.2.1 z e)
abbrev ConvergenceAtOneLowerBound := @exercise_2_6_6_a
theorem exercise_2_6_6_b (h : Conditional (Power u 1)) : Radius (Power u) 1 := by
  refine ⟨zero_le_one,exercise_2_6_6_a h.1,fun z e g => ?_⟩
  have s : |z⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ e
  have n := abs_pos.mp (zero_lt_one.trans e)
  have t := boundedProduct (proposition_2_1_7 ⟨_,proposition_2_5_9 g⟩) (p109_l17.1.2.1 _ s)
  exact h.2 (by unfold Power p106_l65; simpa [Power,p106_l65,mul_assoc,← mul_pow,n] using t)
abbrev BoundaryConditionalRadius := @exercise_2_6_6_b
abbrev oddGeom (z : ℝ) (n : ℕ) := z^(2*n+1)/4^(n+1)
theorem exercise_2_6_7 : Radius oddGeom 2 ∧
    ∀ z, |z| < 2 → OrderedSum (oddGeom z) (z/(4-z^2)) := by
  have eq (z : ℝ) : oddGeom z = fun i => z/4*(z^2/4)^i := by
    ext i; simp only [oddGeom,pow_succ,pow_mul,div_pow]; ring
  have g (z : ℝ) (e : |z| < 2) : |z^2/4| < 1 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_nonneg z]
  refine ⟨⟨by norm_num,fun z e => ?_,fun z e t => ?_⟩,fun z e => ?_⟩
  · rw [eq]; exact absoluteBridge.mpr ((summable_geometric_of_abs_lt_one (g z e)).mul_left _)
  · rw [eq] at t
    obtain ⟨a,t⟩ := t
    have n := abs_pos.mp (lt_trans (by norm_num) e)
    have u := scaleOrdered (z/4)⁻¹ t
    apply p109_l17.1.2.2 (z^2/4) _ ⟨_,by simpa [← mul_assoc,n] using u⟩
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  · rw [eq,show z/(4-z^2) = z/4*(1/(1-z^2/4)) by
      rw [show 1-z^2/4 = (4-z^2)/4 by ring,div_div_eq_mul_div]; ring]
    exact scaleOrdered _ (p109_l17.2 _ (g z e))
abbrev OddRationalSeries := exercise_2_6_7

theorem exercise_2_6_8_a : ∃ u v : Sequence, Radius (Power u) 1 ∧ Radius (Power v) 1 ∧
    entire (Power (fun i => u i+v i)) := by
  refine ⟨fun _ => 1,fun _ => -1,by unfold Power p106_l65; simpa using p109_l17.1,?_,?_⟩
  · refine ⟨zero_le_one,fun z e => absoluteBridge.mpr
      ((summable_geometric_of_abs_lt_one e).mul_left (-1)),fun z e => noDecay ?_⟩
    exact Eventually.of_forall fun i => by
      simpa [Power,p106_l65,abs_pow] using one_le_pow₀ (n := i) e.le
  · intro z; apply absoluteBridge.mpr; unfold Power p106_l65; simp
abbrev InfiniteRadiusByCancellation := exercise_2_6_8_a

def mobiusCoeff (i : ℕ) : ℝ := if i = 0 then 1 else 2
def reciprocalCoeff (i : ℕ) := mobiusCoeff i * (-1:ℝ)^i
theorem mobiusRadius (x : Sequence) (h : ∀ i, |x i| = mobiusCoeff i) :
    Radius (Power x) 1 := by
  have b : bounded x := ⟨2,fun i => by rw [h]; unfold mobiusCoeff; split <;> norm_num⟩
  refine ⟨zero_le_one,fun z e => boundedProduct b (p109_l17.1.2.1 z e),fun z e => noDecay ?_⟩
  exact Eventually.of_forall fun i => by
    rw [Power,p106_l65,abs_mul,h,abs_pow]
    exact one_le_mul_of_one_le_of_one_le (by unfold mobiusCoeff; split <;> norm_num) (one_le_pow₀ e.le)
theorem exercise_2_6_8_b : ∃ u v : Sequence, Radius (Power u) 1 ∧ Radius (Power v) 1 ∧
    entire (Power (Convolution u v)) := by
  have p i : 0 ≤ mobiusCoeff i := by unfold mobiusCoeff; split <;> norm_num
  refine ⟨mobiusCoeff,reciprocalCoeff,mobiusRadius _ (fun i => abs_of_nonneg (p i)),
    mobiusRadius _ (fun i => by simp [reciprocalCoeff,abs_mul,abs_pow,abs_of_nonneg (p i)]),?_⟩
  have e (n : ℕ) : Convolution mobiusCoeff reciprocalCoeff n =
      reciprocalCoeff n + 2 * prefixSum reciprocalCoeff n := by
    rw [Convolution,p104_l38,Finset.sum_range_succ']
    simp only [mobiusCoeff,Nat.succ_ne_zero,if_false,if_true,Nat.sub_zero,one_mul]
    rw [← Finset.mul_sum,add_comm]
    congr 2
    unfold prefixSum
    rw [← Finset.sum_range_reflect reciprocalCoeff]
    apply Finset.sum_congr rfl; intro i _; congr 1; omega
  have g (n : ℕ) : prefixSum reciprocalCoeff (n+1) = (-1:ℝ)^n := by
    induction n with
    | zero => simp [prefixSum,reciprocalCoeff,mobiusCoeff]
    | succ n ih => rw [remark_2_5_3,ih]; simp [reciprocalCoeff,mobiusCoeff,pow_succ]; ring
  intro z; apply absoluteBridge.mpr; apply (summable_nat_add_iff 1).mp
  apply summable_zero.congr
  intro i; rw [Power,p106_l65,e]
  cases i with
  | zero => norm_num [prefixSum,reciprocalCoeff,mobiusCoeff]
  | succ i => rw [g]; simp [reciprocalCoeff,mobiusCoeff,pow_succ]
abbrev ReciprocalProductEntire := exercise_2_6_8_b

theorem exercise_2_6_10_a :
    let b := fun i => idx i ^ reciprocal i - 1
    (∀ i, 0 < i → 0 < b i) ∧
    (∀ i, idx i*(idx i-1)/2*(b i)^2 ≤ (1+b i)^(i+1)) ∧
    Lim b 0 ∧ Lim (fun i => idx i ^ reciprocal i) 1 := by
  intro b
  have v (i) : (1+b i)^(i+1) = idx i := by
    simp only [b,add_sub_cancel,add_sub_cancel_left,add_sub_assoc,
      show ∀ a : ℝ, 1+(a-1) = a from fun a => by ring]
    simpa [reciprocal,idx,one_div] using
      Real.rpow_inv_natCast_pow (idxPos i).le (Nat.succ_ne_zero i)
  have p (i : ℕ) (h : 0 < i) : 0 < b i := sub_pos.mpr (Real.one_lt_rpow
    (by unfold idx; exact lt_add_of_pos_left _ (by exact_mod_cast h))
    (one_div_pos.mpr (idxPos i)))
  have q (i : ℕ) : 0 ≤ b i := by
    cases i with
    | zero => simp [b,idx,reciprocal]
    | succ i => exact (p _ (by omega)).le
  have estimate (c : ℝ) (h : 0 ≤ c) (n : ℕ) :
      1+n*c+(n:ℝ)*(n-1)/2*c^2 ≤ (1+c)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ (1+c) n,Nat.cast_succ]
      have g : 0 ≤ (n:ℝ)*(n-1) := by
        cases n with
        | zero => simp
        | succ n => simp; positivity
      nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+c by positivity),
        mul_nonneg g (pow_nonneg h 3)]
  have lower (i : ℕ) : idx i*(idx i-1)/2*(b i)^2 ≤ (1+b i)^(i+1) := by
    have g := estimate _ (q i) (i+1)
    push_cast at g; unfold idx
    linarith [mul_nonneg (idxPos i).le (q i)]
  have t : Lim b 0 := by
    apply definition_2_1_2.mpr
    intro ε e
    obtain ⟨N,l⟩ := exists_nat_gt (2/ε^2)
    refine ⟨N,fun n h => ?_⟩
    rw [sub_zero,abs_of_nonneg (q n)]
    have g := (lower n).trans_eq (v n)
    have f : (n:ℝ)*(b n)^2 ≤ 2 := by
      apply le_of_mul_le_mul_left _ (idxPos n)
      unfold idx at g ⊢; nlinarith
    have u := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp
      (l.trans_le (by exact_mod_cast h : (N:ℝ) ≤ n))
    by_contra! d
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le d 2) (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨p,lower,t,by simpa [b] using t.add_const 1⟩
abbrev SelfRootByBinomialBound := exercise_2_6_10_a
theorem exercise_2_6_10_b (u : Sequence) :
    rootRate (fun n => n*u n) = rootRate u ∧
    (∀ r, Radius (Power u) r → Radius (Power (fun n => n*u n)) r) ∧
    (entire (Power u) → entire (Power (fun n => n*u n))) := by
  let U := liftSeq (roots (Tail u 1))
  let V := liftSeq (fun i => idx i ^ reciprocal i)
  have t : Tendsto V atTop (𝓝 1) := by
    simpa [V,liftSeq] using EReal.tendsto_coe.mpr exercise_2_6_10_a.2.2.2
  have p : ∃ᶠ i in atTop, 0 ≤ U i := Frequently.of_forall fun i => by
    unfold U liftSeq; exact_mod_cast rootsPos _ _
  have q : 0 ≤ᶠ[atTop] V := Eventually.of_forall fun i => by
    change (0:EReal) ≤ ↑(idx i ^ reciprocal i); exact_mod_cast
      (Real.rpow_nonneg (idxPos i).le (reciprocal i))
  have e : rootRate (fun n => n*u n) = rootRate u := by
    have g : liftSeq (roots (Tail (fun n => n*u n) 1)) = U*V := by
      ext i
      simp [U,V,roots,Tail,definition_2_1_14,liftSeq,idx,abs_mul,Real.mul_rpow,
        EReal.coe_mul,mul_comm,abs_of_pos (show (0:ℝ) < i+1 by positivity)]
      rw [Real.mul_rpow (abs_nonneg _) (by positivity),EReal.coe_mul]
    unfold rootRate eHigh; rw [g]
    apply le_antisymm
    · simpa only [t.limsup_eq,mul_one] using EReal.limsup_mul_le p q
        (.inr (by rw [t.limsup_eq]; exact EReal.coe_ne_top 1)) (.inr (by rw [t.limsup_eq]; exact one_ne_zero))
    · simpa only [t.liminf_eq,mul_one] using EReal.le_limsup_mul p q
  have same {w : Sequence} (d : rootRate w = rootRate u) : entire (Power w) ∨
      ∃ r, Radius (Power w) r ∧ Radius (Power u) r := by
    by_cases h : rootRate u = ⊤
    · exact .inr ⟨_,(proposition_2_6_11 w).1 (d.trans h),(proposition_2_6_11 u).1 h⟩
    rcases (show 0 ≤ rootRate u from rootsHigh _).eq_or_lt with f|f
    · exact .inl ((proposition_2_6_11 w).2.1 (d.trans f.symm))
    have l := EReal.toReal_pos f h
    have g := (EReal.coe_toReal h (bot_lt_of_lt f).ne').symm
    exact .inr ⟨_,(proposition_2_6_11 w).2.2 _ l (d.trans g),(proposition_2_6_11 u).2.2 _ l g⟩
  refine ⟨e,?_,?_⟩
  · intro r h
    rcases same e with c|⟨s,l,g⟩
    · have z : rootRate u ≠ 0 := fun a => h.2.2 (r+1) ((lt_add_one _).trans_le (le_abs_self _))
        (proposition_2_5_15 ((proposition_2_6_11 u).2.1 a _))
      rcases (show 0 ≤ rootRate u from rootsHigh _).eq_or_lt with f|f
      · exact (z f.symm).elim
      by_cases t : rootRate u = ⊤
      · exact (((proposition_2_6_11 _).1 (e.trans t)).2.2 1 (by norm_num)
          (proposition_2_5_15 (c 1))).elim
      have l := (proposition_2_6_11 _).2.2 _ (EReal.toReal_pos f t)
        (e.trans (EReal.coe_toReal t (bot_lt_of_lt f).ne').symm)
      exact (l.2.2 _ ((lt_add_one _).trans_le (le_abs_self _)) (proposition_2_5_15 (c _))).elim
    have aux {i j} (a : Radius (Power u) i) (b : Radius (Power u) j) : i ≤ j := by
      by_contra! d; obtain ⟨z,t,v⟩ := exists_between d
      have f := abs_of_pos (b.1.trans_lt t)
      exact b.2.2 z (by rwa [f]) (proposition_2_5_15 (a.2.1 z (by rwa [f])))
    rwa [le_antisymm (aux h g) (aux g h)]
  · intro c
    rcases same e with g|⟨r,_,l⟩
    · exact g
    · exact (l.2.2 (r+1) ((lt_add_one _).trans_le (le_abs_self _))
        (proposition_2_5_15 (c _))).elim
abbrev IndexWeightPreservesRadius := exercise_2_6_10_b

end Lebl.BasicAnalysis1.Chapter02
