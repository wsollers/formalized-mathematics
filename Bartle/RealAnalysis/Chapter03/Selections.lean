import Bartle.RealAnalysis.Chapter03.Subsequences

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set
variable {x y z : SeqR} {a b : ℝ}

-- 92:27-29 FibonacciRatioLimit
theorem exercise_3_4_3 (h : Lim (fun n => (Nat.fib (n+1):ℝ)/Nat.fib n) a) :
    a = (1+Real.sqrt 5)/2 := by
  let f : SeqR := fun n => (Nat.fib (n+1):ℝ)/Nat.fib n
  have p (n : ℕ) (hn : 1 ≤ n) : (0:ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hn
  have t : 1 ≤ a := ge_of_tendsto h (eventually_atTop.mpr ⟨1,fun n hn =>
    (one_le_div (p n hn)).mpr (by exact_mod_cast Nat.fib_le_fib_succ)⟩)
  have s (n : ℕ) (hn : 1 ≤ n) : f (n+1) = 1+1/f n := by
    have k := p n hn
    have l := p (n+1) (by omega)
    unfold f
    rw [Nat.fib_add_two,Nat.cast_add]
    field_simp; ring
  have r : 0 < a := by linarith
  have g := fixed (f := fun x => 1+1/x) s h
    (((tendsto_const_nhds (x := (1:ℝ))).div h r.ne').const_add 1)
  field_simp at g
  nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

-- 92:33-35 PerturbedAlternation
theorem exercise_3_4_4_a : p066_l32 (fun n => 1-(-1)^n+1/(n:ℝ)) := by
  rintro ⟨a,h⟩
  refine alternating ⟨_,((example_3_1_6_a.const_add 1).sub h).congr' ?_⟩
  filter_upwards with n; ring
-- 92:33-35 QuarterTurnSines
theorem exercise_3_4_4_b : p066_l32 (fun n => Real.sin (n*Real.pi/4)) := by
  apply theorem_3_4_5_i (v := fun _ => 0) (w := fun _ => 1) _ _ tendsto_const_nhds
    tendsto_const_nhds zero_ne_one
  · refine ⟨fun n => 8*n,fun i j h => by dsimp only; omega,fun n _ => ?_⟩
    push_cast
    rw [show 8*(n:ℝ)*Real.pi/4 = 0+n*(2*Real.pi) by ring,Real.sin_add_nat_mul_two_pi,Real.sin_zero]
  · refine ⟨fun n => 8*n+2,fun i j h => by dsimp only; omega,fun n _ => ?_⟩
    push_cast
    rw [show (8*(n:ℝ)+2)*Real.pi/4 = Real.pi/2+n*(2*Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]

-- 92:37-39 ShuffleLimit
theorem exercise_3_4_5 (p : ∀ n ≥ 1, z (2*n-1) = x n) (q : ∀ n ≥ 1, z (2*n) = y n) :
    Lim z a ↔ Lim x a ∧ Lim y a := by
  refine ⟨fun h => ⟨theorem_3_4_2 h ⟨_,oddMono,fun n hn => (p n hn).symm⟩,
    theorem_3_4_2 h ⟨_,evenMono,fun n hn => (q n hn).symm⟩⟩,?_⟩
  rintro ⟨h,g⟩
  apply definition_3_1_3.mpr
  intro ε he
  obtain ⟨i,hi,r⟩ := definition_3_1_3.mp h ε he
  obtain ⟨j,hj,s⟩ := definition_3_1_3.mp g ε he
  refine ⟨2*(i+j),by omega,fun n hn => ?_⟩
  by_cases e : n%2 = 0
  · rw [show z n = y (n/2) by rw [← q _ (by omega),show 2*(n/2) = n by omega]]
    exact s _ (by omega)
  · rw [show z n = x (n/2+1) by rw [← p _ (by omega),show 2*(n/2+1)-1 = n by omega]]
    exact r _ (by omega)

def selfRoot (n : ℕ) := (n:ℝ)^(1/(n:ℝ))

-- 92:43-47 RootDecreaseTest
theorem exercise_3_4_6_a (n : ℕ) (hn : 1 ≤ n) :
    (selfRoot (n+1) < selfRoot n ↔ eu n < n) ∧
    (3 ≤ n → selfRoot (n+1) < selfRoot n) ∧ AntitoneOn selfRoot (Ici 3) ∧ p066_l31 selfRoot := by
  have t (k : ℕ) (hk : 1 ≤ k) : selfRoot (k+1) < selfRoot k ↔ eu k < k := by
    have e (i : ℕ) (hi : 1 ≤ i) : selfRoot i ^ i = (i:ℝ) := by
      rw [selfRoot,one_div,Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    have p (i : ℕ) : 0 ≤ selfRoot i := by unfold selfRoot; positivity
    rw [← pow_lt_pow_iff_left₀ (p _) (p _) (show k ≠ 0 by omega),
      ← pow_lt_pow_iff_left₀ (pow_nonneg (p _) _) (pow_nonneg (p _) _) (Nat.succ_ne_zero k),
      ← pow_mul,mul_comm k (k+1),pow_mul,e (k+1) (by omega),e k hk,
      eu,show 1+1/(k:ℝ) = (k+1)/k by field_simp,div_pow,
      div_lt_iff₀ (by positivity),pow_succ',Nat.cast_add,Nat.cast_one]
  have g (k : ℕ) (hk : 3 ≤ k) := (t k (by omega)).mpr
    ((p085_l79_corrected k (by omega)).2.2.trans_le (by exact_mod_cast hk))
  have m := antitoneOn_nat_Ici_of_succ_le fun k hk => (g k hk).le
  exact ⟨t n hn,g n,m,_,decLim m (a := 0) (by intros; unfold selfRoot; positivity)⟩
-- 92:49-49 SelfRootByDoubling
theorem exercise_3_4_6_b (h : Lim selfRoot a) : a = 1 := by
  have q : 1 ≤ a := ge_of_tendsto h (eventually_atTop.mpr ⟨1,fun n hn =>
    Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) (by positivity)⟩)
  have t : a^2 = 1*a := tendsto_nhds_unique ((h.comp evenMono.tendsto_atTop).pow 2)
    (((example_3_1_11_c (by norm_num : (0:ℝ) < 2)).mul h).congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Function.comp_apply,selfRoot,Nat.cast_mul,Nat.cast_ofNat,
        ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 2*n)]
      rw [show 1/(2*(n:ℝ))*2 = 1/n by field_simp,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)]))
  nlinarith

-- 92:51-53 EulerSquareSubsequence
theorem exercise_3_4_7_a : Lim (fun n => (1+1/(n:ℝ)^2)^(n^2)) (Real.exp 1) := by
  simpa [Function.comp_def] using exercise_3_2_8.1.comp
    (show StrictMono (fun n : ℕ => n^2) from fun i j e => by nlinarith).tendsto_atTop
-- 92:53-53 HalfEulerExponent
theorem exercise_3_4_7_b : Lim (fun n => (1+1/(2*(n:ℝ)))^n) (Real.exp (1/2)) := by
  simpa [div_eq_mul_inv,mul_comm] using Real.tendsto_one_add_div_pow_exp (1/2)
-- 92:54-54 DoubledEulerSquare
theorem exercise_3_4_7_c : Lim (fun n => (1+1/(n:ℝ)^2)^(2*n^2)) (Real.exp 2) := by
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add, sq]
  simpa only [e, Nat.mul_comm 2, pow_mul] using exercise_3_4_7_a.pow 2
-- 92:54-54 DoubleEulerIncrement
theorem exercise_3_4_7_d : Lim (fun n => (1+2/(n:ℝ))^n) (Real.exp 2) := Real.tendsto_one_add_div_pow_exp _
-- 92:55-57 TripleIndexRoot
theorem exercise_3_4_8_a : Lim (fun n => (3*(n:ℝ))^(1/(2*(n:ℝ)))) 1 := by
  have t := ((example_3_1_11_c (by norm_num : (0:ℝ) < 3)).mul example_3_1_11_d).sqrt
  simp only [mul_one,Real.sqrt_one] at t
  apply t.congr'
  filter_upwards with n
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg n),Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  ring_nf
-- 92:57-57 ThreeHalvesEulerExponent
theorem exercise_3_4_8_b : Lim (fun n => (1+1/(2*(n:ℝ)))^(3*n)) (Real.exp (3/2)) := by
  rw [show (3:ℝ)/2 = ((3:ℕ):ℝ)*(1/2) by norm_num,Real.exp_nat_mul]
  simpa [Nat.mul_comm 3,pow_mul] using exercise_3_4_7_b.pow 3
-- 92:59-60 NullSubselections
theorem exercise_3_4_9 (h : ∀ f : ℕ → ℕ, StrictMono f →
    ∃ g : ℕ → ℕ, StrictMono g ∧ Lim (x ∘ f ∘ g) 0) : Lim x 0 := subseqCriterion h

theorem selectLater (P : ℕ → ℕ → Prop) (h : ∀ k N : ℕ, ∃ j > N, P k j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, P k (f k) := by
  choose F p q using h
  let f : ℕ → ℕ := fun k => Nat.rec (F 0 0) (fun i j => F (i+1) j) k
  exact ⟨f,strictMono_nat_of_lt_succ fun i => p (i+1) (f i),fun k => by
    cases k with
    | zero => exact q 0 0
    | succ i => exact q (i+1) (f i)⟩

-- 92:62-63 AttainingLimitSuperior
theorem exercise_3_4_10 (h : definition_3_2_1 x) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Lim (x ∘ f) (sInf (upper x '' Ici 1)) := by
  obtain ⟨m,_,p,⟨a,l⟩,_⟩ := exercise_3_3_10 h
  have g := theorem_3_3_2_b m (theorem_3_2_2 l)
  obtain ⟨f,t,r⟩ := selectLater (fun k j => upper x (j) - 1/((k:ℝ)+1) < x j) (by
    intro k N
    obtain ⟨j,⟨i,hi,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (show (x '' Ici (N+1)).Nonempty from
      ⟨_,N+1,mem_Ici.mpr le_rfl,rfl⟩) (show upper x (N+1)-1/((k:ℝ)+1) < upper x (N+1) by
        exact sub_lt_self _ (by positivity))
    exact ⟨i,hi,by linarith [m (show 1 ≤ N+1 by omega) (show 1 ≤ i from Nat.le_trans (by omega) hi) hi]⟩)
  refine ⟨f,t,?_⟩
  have b := g.comp t.tendsto_atTop
  have d := b.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at d
  exact theorem_3_2_7 d b fun n hn => ⟨(r n).le,(p _ (hn.trans (t.id_le n))).2⟩
-- 92:65-65 RemoveAlternatingSign
theorem exercise_3_4_11 (p : ∀ n ≥ 1, 0 ≤ x n) (h : Lim (fun n => (-1)^n*x n) a) : Lim x |a| := by
  apply h.abs.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn; simp [abs_mul,abs_pow,abs_of_nonneg (p n hn)]

theorem unboundedAbove {v : SeqR} (h : ¬ BddAbove (v '' Ici 1)) (N : ℕ) (a : ℝ) :
    ∃ j > N, a < v j := by
  obtain ⟨M,g⟩ := ((finite_Iic N).image v).bddAbove
  by_contra! k
  apply h
  refine ⟨max M a,?_⟩
  rintro _ ⟨i,_,rfl⟩
  rcases le_or_gt i N with e|e
  · exact (g ⟨i,e,rfl⟩).trans (le_max_left _ _)
  · exact (k i e).trans (le_max_right _ _)
-- 92:67-68 ReciprocalSubsequence
theorem exercise_3_4_12 (h : ¬ definition_3_2_1 x) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n : ℕ, (n:ℝ) < |x (f n)|) ∧ Lim (fun n => 1/x (f n)) 0 := by
  have g : ¬ BddAbove ((fun n => |x n|) '' Ici 1) := by
    rintro ⟨M,t⟩
    exact h ⟨max 1 M,lt_max_of_lt_left one_pos,fun n hn => (t ⟨n,hn,rfl⟩).trans (le_max_right _ _)⟩
  obtain ⟨f,m,k⟩ := selectLater (fun n j => (n:ℝ) < |x j|) (fun n N => unboundedAbove g N n)
  refine ⟨f,m,k,smallError example_3_1_6_a ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_zero,abs_div,abs_one]; exact one_div_le_one_div_of_le (by positivity) (k n).le

-- 92:73-74 MissingSupremum
theorem exercise_3_4_14 (h : definition_3_2_1 x) (g : IsLUB (x '' Ici 1) a) (e : a ∉ x '' Ici 1) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Lim (x ∘ f) a := by
  have k : ∀ n, 1 ≤ n → upper x n = a := by
    intro n hn
    have l (i) (hi : 1 ≤ i) : x i < a := lt_of_le_of_ne (g.1 ⟨i,hi,rfl⟩)
      (fun he => e ⟨i,hi,he⟩)
    apply le_antisymm (csSup_le (s := x '' Ici n) ⟨_,n,mem_Ici.mpr le_rfl,rfl⟩ (by rintro _ ⟨i,hi,rfl⟩; exact (l i (hn.trans hi)).le))
    by_contra! p
    let r := sSup (x '' Icc 1 n)
    have fin := (finite_Icc 1 n).image x
    have hr : r ∈ x '' Icc 1 n := Set.Nonempty.csSup_mem ⟨_,1,⟨le_rfl,hn⟩,rfl⟩ fin
    have t : r ∈ upperBounds (x '' Icc 1 n) := fun _ hx => le_csSup fin.bddAbove hx
    have b : BddAbove (x '' Ici n) := ⟨a,by rintro _ ⟨i,hi,rfl⟩; exact (l i (hn.trans hi)).le⟩
    have s : a ≤ max r (upper x n) := by
      apply g.2
      rintro _ ⟨i,hi,rfl⟩
      rcases le_total i n with z|z
      · exact le_max_of_le_left (t ⟨i,⟨hi,z⟩,rfl⟩)
      · exact le_max_of_le_right (le_csSup b ⟨i,z,rfl⟩)
    obtain ⟨i,hi,hri⟩ := hr
    exact (max_lt (hri ▸ l i hi.1) p).not_ge s
  obtain ⟨f,m,t⟩ := exercise_3_4_10 h
  have q : upper x '' Ici 1 = {a} := by
    ext y
    exact ⟨by rintro ⟨n,hn,rfl⟩; exact k n hn, by rintro (rfl : y = a); exact ⟨1,mem_Ici.mpr le_rfl,k _ le_rfl⟩⟩
  exact ⟨f,m,by simpa [q] using t⟩
-- 92:76-77 NestedByBolzano
theorem exercise_3_4_15 (I : ℕ → Set ℝ) (c : ∀ n ≥ 1, IsClosed (I n)) (b : Bornology.IsBounded (I 1))
    (m : AntitoneOn I (Ici 1)) (p : ∀ n ≥ 1, x n ∈ I n) : ∃ a, ∀ n ≥ 1, a ∈ I n := by
  obtain ⟨f,t,a,h⟩ := theorem_3_4_8 (u := x) (p072_l98.mpr (b.subset (by
    rintro _ ⟨i,hi,rfl⟩; exact m (mem_Ici.mpr le_rfl) hi hi (p i hi))))
  refine ⟨a,fun n hn => (c n hn).mem_of_tendsto h ?_⟩
  filter_upwards [t.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
  exact m hn (hn.trans hi) hi (p _ (hn.trans hi))
-- 92:79-80 NoBoundNoConclusion
theorem exercise_3_4_16 : p066_l32 (fun n => n) ∧
    ∀ f : ℕ → ℕ, StrictMono f → ∀ a, Lim (fun n => f n) a → a = 0 :=
  ⟨example_3_2_8_a,fun _ m a t => False.elim (escapes (tendsto_natCast_atTop_atTop.comp
    m.tendsto_atTop) ⟨a,t⟩)⟩

abbrev FibonacciRatioLimit := @exercise_3_4_3
abbrev PerturbedAlternation := @exercise_3_4_4_a
abbrev QuarterTurnSines := @exercise_3_4_4_b
abbrev ShuffleLimit := @exercise_3_4_5
abbrev RootDecreaseTest := @exercise_3_4_6_a
abbrev SelfRootByDoubling := @exercise_3_4_6_b
abbrev EulerSquareSubsequence := @exercise_3_4_7_a
abbrev HalfEulerExponent := @exercise_3_4_7_b
abbrev DoubledEulerSquare := @exercise_3_4_7_c
abbrev DoubleEulerIncrement := @exercise_3_4_7_d
abbrev TripleIndexRoot := @exercise_3_4_8_a
abbrev ThreeHalvesEulerExponent := @exercise_3_4_8_b
abbrev NullSubselections := @exercise_3_4_9
abbrev AttainingLimitSuperior := @exercise_3_4_10
abbrev RemoveAlternatingSign := @exercise_3_4_11
abbrev ReciprocalSubsequence := @exercise_3_4_12
abbrev MissingSupremum := @exercise_3_4_14
abbrev NestedByBolzano := @exercise_3_4_15
abbrev NoBoundNoConclusion := @exercise_3_4_16

end
end Bartle.RealAnalysis.Chapter03
