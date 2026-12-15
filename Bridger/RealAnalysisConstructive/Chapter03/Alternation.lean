import Bridger.RealAnalysisConstructive.Chapter03.Ratios
import Bridger.RealAnalysisConstructive.Chapter01.Alternating

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology
variable {s a : SeqR} {N : ℕ} {x : ℝ}

def definition_3_3_31 (s : SeqR) := ∀ i, s i*s (i+1) ≤ 0
def falling (s : SeqR) (N : ℕ) := ∀ i ≥ N, s i*s (i+1) ≤ 0 ∧ |s (i+1)| ≤ |s i|
def signed (a : SeqR) (i : ℕ) := (-1:ℝ)^i * a i

theorem p139_l36 : falling s N ↔
    ∀ i ≥ N, ∃ r : ℝ, -1 ≤ r ∧ r ≤ 0 ∧ s (i+1) = r*s i := by
  constructor
  · intro h i l
    obtain ⟨p,q⟩ := h i l
    rcases lt_trichotomy (s i) 0 with u|u|u
    · rw [abs_of_neg u,abs_le] at q
      have v : 0 ≤ s (i+1) := by
        by_contra! l; exact p.not_gt (mul_pos_of_neg_of_neg u l)
      exact ⟨s (i+1)/s i, (le_div_iff_of_neg u).mpr (by linarith),
        (div_le_iff_of_neg u).mpr (by linarith), (div_mul_cancel₀ _ u.ne).symm⟩
    · rw [u,abs_zero,abs_nonpos_iff] at q; exact ⟨0,by norm_num,le_rfl,by simp [q]⟩
    · rw [abs_of_pos u,abs_le] at q
      have v : s (i+1) ≤ 0 := by
        by_contra! l; exact p.not_gt (mul_pos u l)
      exact ⟨s (i+1)/s i, (le_div_iff₀ u).mpr (by linarith),
        (div_le_iff₀ u).mpr (by linarith), (div_mul_cancel₀ _ u.ne').symm⟩
  · intro h i l
    obtain ⟨r,p,q,t⟩ := h i l
    rw [t,abs_mul,abs_of_nonpos q]
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg q (sq_nonneg (s i)),abs_nonneg (s i)]

theorem p139_l06 (h : falling s N) {n m : ℕ} (p : N ≤ n) (q : n ≤ m) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ pref s m = pref s n+u*s n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
  clear q
  induction d generalizing n with
  | zero => exact ⟨0,le_rfl,zero_le_one,by simp⟩
  | succ d ih =>
    obtain ⟨u,l,t,v⟩ := ih (n := n+1) (by omega)
    obtain ⟨r,b,c,e⟩ := p139_l36.mp h n p
    refine ⟨1+u*r,by nlinarith,by nlinarith,?_⟩
    rw [show n+d.succ = n+1+d by omega,v,step,e]; ring

theorem proposition_3_3_32 (h : falling s N) {n m : ℕ} (p : N ≤ n) (q : n ≤ m) :
    |pref s (n+1)-pref s m| + |pref s m-pref s n| = |s n| := by
  obtain ⟨u,l,t,v⟩ := p139_l06 h p q
  rw [step,v,show pref s n+s n-(pref s n+u*s n) = (1-u)*s n by ring,
    add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg (sub_nonneg.mpr t)]
  ring

theorem p139_l20 (h : falling s N) {n i j : ℕ} (p : N ≤ n) (l : n ≤ i) (r : n ≤ j) :
    |pref s i-pref s j| ≤ |s n| := by
  obtain ⟨u,t,w,e⟩ := p139_l06 h p l
  obtain ⟨v,k,q,f⟩ := p139_l06 h p r
  rw [e,f,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem p140_l48 (h : falling s N) {n m : ℕ} (p : N ≤ n) (q : n < m) :
    |s n| = |∑ i ∈ Ico (n+1) m, s i| + |∑ i ∈ Ico n m, s i| := by
  rw [← p132_l49 s q,← p132_l49 s q.le,abs_sub_comm (pref s m) (pref s (n+1))]
  exact (proposition_3_3_32 h p q.le).symm

theorem corollary_3_3_33 (h : falling s N) (k : Lim s 0) :
    ∃ S, SumTo s S ∧ ∀ n ≥ N,
      |pref s (n+1)-S|+|S-pref s n| = |s n| ∧ |pref s n-S| ≤ |s n| := by
  have u : CauchySeq (pref s) := by
    apply Metric.cauchySeq_iff.mpr
    intro e p
    obtain ⟨M,v⟩ := Metric.tendsto_atTop.mp k e p
    have t := v (max N M) (le_max_right _ _)
    rw [Real.dist_eq,sub_zero] at t
    refine ⟨max N M,fun i l j r => ?_⟩
    rw [Real.dist_eq]
    exact (p139_l20 h (le_max_left _ _) l r).trans_lt t
  obtain ⟨S,t⟩ := p120_l63.mp u
  refine ⟨S,t,fun n p => ?_⟩
  have b := (t.const_sub (pref s (n+1))).abs.add (t.sub_const (pref s n)).abs
  have c : |pref s (n+1)-S|+|S-pref s n| = |s n| :=
    tendsto_nhds_unique b (tendsto_const_nhds.congr'
      ((eventually_ge_atTop n).mono fun m l => (proposition_3_3_32 h p l).symm))
  exact ⟨c,by rw [abs_sub_comm]; linarith [abs_nonneg (pref s (n+1)-S)]⟩

abbrev summary_3_3_34_corrected := @corollary_3_3_33
theorem summary_3_3_34_counterexample :
    falling (fun _ => 0) 0 ∧ SumTo (fun _ => 0) 0 ∧
    ¬ |pref (fun _ => 0) 1-0| < |(0:ℝ)| := by unfold SumTo Lim pref; simp [falling]

lemma signedFacts (p : ∀ i, 0 ≤ a i) (d : Antitone a) (t : Lim a 0) :
    falling (signed a) 0 ∧ Lim (signed a) 0 := by
  have e (n : ℕ) : |signed a n| = a n := by simp [signed,abs_mul,abs_pow,abs_of_nonneg (p n)]
  constructor
  · intro n _; rw [e,e]
    refine ⟨?_,d (Nat.le_succ _)⟩
    unfold signed; rw [pow_succ]
    nlinarith [mul_nonneg (sq_nonneg ((-1:ℝ)^n)) (mul_nonneg (p n) (p (n+1)))]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs,e,Lim] using (show Lim (fun i => a i) 0 from t)

theorem exercise_3_3_8_a (p : ∀ i, 0 ≤ a i) (d : Antitone a) (n : ℕ) :
    let S := definition_3_3_1 (signed a)
    (S (2*n+1) ≤ S (2*n+2) ∧ S (2*n+2) ≤ S (2*n)) ∧
    (S (2*n+1) ≤ S (2*n+3) ∧ S (2*n+3) ≤ S (2*n+2)) := by
  intro S
  have u (m : ℕ) : S (m+1) = S m+signed a (m+1) := step _ _
  have v := d (Nat.le_succ (2*n+1))
  have w := d (Nat.le_succ (2*n+2))
  rw [u (2*n+2),u (2*n+1),u (2*n)]
  simp only [signed,pow_add,pow_mul,neg_one_sq,one_pow,pow_one,pow_succ,pow_zero,one_mul,neg_mul_neg, mul_one]
  exact ⟨⟨by linarith [p (2*n+2)],by linarith⟩,by linarith,by linarith [p (2*n+3)]⟩

lemma parityTrap (p : ∀ i, 0 ≤ a i) (d : Antitone a) {n m : ℕ} (q : n ≤ m) :
    let P := pref (signed a)
    P m ∈ Set.Icc (min (P n) (P (n+1))) (max (P n) (P (n+1))) := by
  intro P
  have nextPair (i : ℕ) : P (i+2) ∈ Set.Icc (min (P i) (P (i+1))) (max (P i) (P (i+1))) := by
    cases i with
    | zero =>
      have u := d (show 0 ≤ (1:ℕ) by decide)
      have v := p 0
      simp only [P,step,pref_zero,signed,pow_zero,pow_one,one_mul,zero_add,
        min_eq_left v,max_eq_right v,Set.mem_Icc]
      constructor <;> linarith [p 1]
    | succ i =>
      rcases Nat.even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [← two_mul]
        have u := (exercise_3_3_8_a p d j).1
        exact ⟨(min_le_right _ _).trans u.1,u.2.trans (le_max_left _ _)⟩
      · have u := (exercise_3_3_8_a p d j).2
        exact ⟨(min_le_left _ _).trans u.1,u.2.trans (le_max_right _ _)⟩
  let I := Set.Icc (min (P n) (P (n+1))) (max (P n) (P (n+1)))
  suffices P m ∈ I ∧ P (m+1) ∈ I from this.1
  induction m,q using Nat.le_induction with
  | base => exact ⟨⟨min_le_left _ _,le_max_left _ _⟩,⟨min_le_right _ _,le_max_right _ _⟩⟩
  | succ m _ ih =>
    obtain ⟨u,v⟩ := nextPair m
    exact ⟨ih.2,(le_min ih.1.1 ih.2.1).trans u,v.trans (max_le ih.1.2 ih.2.2)⟩

lemma paritySplit (p : ∀ i, 0 ≤ a i) (d : Antitone a) {n m : ℕ} (q : n ≤ m) :
    |pref (signed a) (n+1)-pref (signed a) m| +
      |pref (signed a) m-pref (signed a) n| = |signed a n| := by
  have h := parityTrap p d q
  dsimp only at h
  rw [step] at h ⊢
  rcases le_total 0 (signed a n) with u|u
  · rw [min_eq_left (le_add_of_nonneg_right u),max_eq_right (le_add_of_nonneg_right u)] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg u]
    ring
  · rw [min_eq_right (add_le_of_nonpos_right u),max_eq_left (add_le_of_nonpos_right u)] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos u]
    ring

theorem exercise_3_3_8_b (p : ∀ i, 0 ≤ a i) (d : Antitone a) (t : Lim a 0)
    (n m : ℕ) (q : n < m) :
    |pref (signed a) (n+1)-pref (signed a) (m+1)| +
      |pref (signed a) (m+1)-pref (signed a) n| = |signed a n| ∧ CauchySeq (pref (signed a)) := by
  refine ⟨paritySplit p d (by omega),Metric.cauchySeq_iff.mpr ?_⟩
  intro ε e
  obtain ⟨K,u⟩ := Metric.tendsto_atTop.mp (signedFacts p d t).2 ε e
  refine ⟨K,fun i l j r => ?_⟩
  have b := u K le_rfl
  rw [Real.dist_eq,sub_zero,abs_lt] at b
  have v := parityTrap p d l
  have w := parityTrap p d r
  dsimp only at v w
  rw [step] at v w
  rw [Real.dist_eq,abs_lt]
  rcases le_total 0 (signed a K) with k|k
  · rw [min_eq_left (le_add_of_nonneg_right k),max_eq_right (le_add_of_nonneg_right k)] at v w
    constructor <;> linarith [v.1,v.2,w.1,w.2]
  · rw [min_eq_right (add_le_of_nonpos_right k),max_eq_left (add_le_of_nonpos_right k)] at v w
    constructor <;> linarith [v.1,v.2,w.1,w.2]
theorem exercise_3_3_8_c (p : ∀ i, 0 ≤ a i) (d : Antitone a) (t : Lim a 0) :
    ∃ S, SumTo (signed a) S ∧ ∀ n ≥ 0,
      |pref (signed a) (n+1)-S|+|S-pref (signed a) n| = |signed a n| ∧
      |pref (signed a) n-S| ≤ |signed a n| := by
  obtain ⟨S,u⟩ := p120_l63.mp (exercise_3_3_8_b p d t 0 1 zero_lt_one).2
  refine ⟨S,u,fun n _ => ?_⟩
  have v := (u.const_sub (pref (signed a) (n+1))).abs.add (u.sub_const (pref (signed a) n)).abs
  have e : |pref (signed a) (n+1)-S|+|S-pref (signed a) n| = |signed a n| :=
    tendsto_nhds_unique v (tendsto_const_nhds.congr'
      ((eventually_ge_atTop n).mono fun m l => (paritySplit p d l).symm))
  exact ⟨e,by rw [abs_sub_comm]; linarith [abs_nonneg (pref (signed a) (n+1)-S)]⟩

def definition_3_3_35 := signed harm
lemma harmAnti : Antitone harm := by intro i j l; unfold harm; gcongr
theorem corollary_3_3_36 : Conditional definition_3_3_35 := by
  obtain ⟨S,t,_⟩ := exercise_3_3_8_c (fun i => by unfold harm; positivity) harmAnti p133_l119.1
  refine ⟨⟨S,t⟩,fun h => p133_l119.2 ?_⟩
  have v (i : ℕ) : |signed harm i| = harm i := by
    simp [signed,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ harm i by unfold harm; positivity)]
  simpa [Absolute,definition_3_3_26,definition_3_3_35,v] using h

open Chapter01 in
theorem p146_l30_corrected (d j m : ℕ) (u : 2*j ≤ m) :
    partialAlt (reciprocalTerm d) m ∈ panel d j := by
  rcases Nat.even_or_odd m with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [← two_mul] at u ⊢
    exact memUp ((panelAnti d).1 (by omega : j ≤ n)) (left (panel d n))
  · exact memUp ((panelAnti d).1 (by omega : j ≤ n)) (right (panel d n))

open Chapter01 in
theorem p146_l30_counterexample :
    partialAlt (reciprocalTerm 1) 1 ∉ panel 1 1 ∧ partialAlt (reciprocalTerm 2) 1 ∉ panel 2 1 := by
  rw [NonemptyInterval.mem_def,NonemptyInterval.mem_def]; decide +kernel

open Chapter01 in
theorem p146_l14 {d : ℕ} (h : 0 < d) (A : Number) (e : A.boxes = Set.range (panel d)) :
    Lim (fun n => (partialAlt (reciprocalTerm d) n:ℝ)) (val A) := by
  apply Metric.tendsto_atTop.mpr
  intro r p
  obtain ⟨q,l,t⟩ := exists_rat_btwn p
  obtain ⟨I,k,w⟩ := A.valid.1 q (by exact_mod_cast l)
  have b := inside k
  rw [e] at k
  obtain ⟨j,rfl⟩ := k
  refine ⟨2*j,fun m u => ?_⟩
  have v := NonemptyInterval.mem_def.mp (p146_l30_corrected d j m u)
  have c : ((panel d j).fst:ℝ) ≤ partialAlt (reciprocalTerm d) m := by exact_mod_cast v.1
  have f : (partialAlt (reciprocalTerm d) m:ℝ) ≤ (panel d j).snd := by exact_mod_cast v.2
  have g : ((panel d j).snd:ℝ)-(panel d j).fst < q := by unfold width at w; exact_mod_cast w
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith [b.1,b.2]

theorem exercise_3_3_10_a : SumTo definition_3_3_35 (log 2) := by
  have h := p146_l14 (by decide : 0 < 1) Chapter01.logTwoR rfl
  rw [Chapter01.p059_l63] at h
  unfold SumTo pref
  simpa [definition_3_3_35,harm,signed,Chapter01.partialAlt,Chapter01.reciprocalTerm] using h
abbrev p141_l18 := exercise_3_3_10_a
abbrev AlternatingHarmonicValue := @p141_l18
theorem exercise_3_3_10_b : SumTo (fun i => (-1:ℝ)^i/(2*i+1)) (π/4) := by
  have h := p146_l14 (by decide : 0 < 2) Chapter01.quarterR rfl
  rw [Chapter01.p060_l21] at h
  unfold SumTo pref
  simpa [Chapter01.partialAlt,Chapter01.reciprocalTerm,div_eq_mul_inv] using h

theorem p138_l49 (p : x ≠ 0) :
    Lim (fun i => |ratio (logTerm (-2*x)) i|) |2*x| := by
  have t := (p137_l49.1.mul_const |2*x|)
  rw [one_mul] at t
  apply t.congr; intro i
  have k : ratio (logTerm (-2*x)) i = ratio harm i * (-2*x) := by
    unfold ratio logTerm harm; rw [pow_succ _ (i+1)]
    field_simp
  rw [k,abs_mul (ratio harm i),abs_of_pos (by unfold ratio harm; positivity : 0 < ratio harm i),
    neg_mul,abs_neg]
theorem example_3_3_29 :
    (|x| < 1/2 → Absolute (logTerm (-2*x))) ∧
    logTerm (-2*(-1/2)) = harm ∧ logTerm (-2*(1/2)) = (fun i => -definition_3_3_35 i) := by
  refine ⟨fun p => absolute_iff.mpr ?_,?_,?_⟩
  · refine (Real.hasSum_pow_div_log_of_abs_lt_one (x := -2*x) ?_).summable
    rw [abs_mul]; norm_num; linarith
  · ext i; norm_num [logTerm,harm]
  · ext i; norm_num [logTerm,definition_3_3_35,signed,harm,pow_succ,div_eq_mul_inv]
theorem p138_l52 (h : 1/2 < |x|) : ¬Conv (logTerm (-2*x)) := by
  have p : x ≠ 0 := by intro t; simp [t] at h; linarith
  have u := exercise_3_1_13_b_corrected (p138_l49 p)
    (show 1 < |2*x| by rw [abs_mul]; norm_num; linarith)
  exact corollary_3_3_14 fun t => not_tendsto_atTop_of_tendsto_nhds t.abs u

theorem p138_l52_counterexample : 1/2 < |(2:ℝ)| ∧ ¬Escapes (logTerm (-2*2)) := by
  let s := logTerm (-2*2)
  have plus (i : ℕ) :
      s i+s (i+1) = (-4:ℝ)^i*((12*i+8)/(((i:ℝ)+1)*(i+1+1))) := by
    unfold s logTerm
    rw [show (-2:ℝ)*2 = -4 by norm_num,pow_succ _ (i+1),pow_succ _ i]
    push_cast; field_simp; ring
  have v (n : ℕ) : 0 ≤ pref s (2*n) ∧ pref s (2*n+1) ≤ -4 := by
    induction n with
    | zero => norm_num [s,logTerm,pref]
    | succ n ih =>
      have k : 0 ≤ s (2*n)+s (2*n+1) := by rw [plus,pow_mul]; positivity
      have l : s (2*n+1)+s (2*n+2) ≤ 0 := by
        rw [plus,pow_succ (-4:ℝ),pow_mul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)) (by positivity)
      rw [Nat.mul_succ]
      constructor
      · rw [step _ (2*n+1),step]; linarith [ih.1]
      · rw [step _ (2*n+2),step _ (2*n+1)]; linarith [ih.2]
  refine ⟨by norm_num,?_⟩
  rintro (h|h)
  · obtain ⟨n,k⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop 0))
    exact (v n).2.not_gt (lt_trans (by norm_num : (-4:ℝ) < 0) (k _ (by omega)))
  · obtain ⟨n,k⟩ := eventually_atTop.mp (h.eventually (eventually_lt_atBot 0))
    exact (v n).1.not_gt (k _ (by omega))

theorem p138_l52_corrected (q : x < -(1/2)) :
    Tendsto (pref (logTerm (-2*x))) atTop atTop := by
  have u : 0 < -2*x := by linarith
  exact (escapesUp (fun i => by unfold logTerm; positivity)).mp
    (p138_l52 (by linarith [neg_le_abs x]))

theorem p138_l34_counterexample : (¬∃ r : ℝ, r*0 = 1) ∧ logTerm (-2*(1/2)) 0 = -1 ∧
    definition_3_3_35 0 = 1 := by norm_num [logTerm,definition_3_3_35,signed,harm]

theorem p138_l51 : SumTo (logTerm (-2*(1/2))) (-log 2) ∧
    Conditional (logTerm (-2*(1/2))) := by
  rw [(example_3_3_29 (x := 1/2)).2.2]
  have t : SumTo (fun i => -definition_3_3_35 i) (-log 2) := by
    simpa using SumTo.scale exercise_3_3_10_a (-1)
  exact ⟨t,⟨_,t⟩,fun h => corollary_3_3_36.2 (by
    simpa [Absolute,definition_3_3_26] using h)⟩

theorem p139_l20_counterexample :
    falling (fun _ => 0) 0 ∧ Lim (fun _ => 0) 0 ∧
    ¬ |pref (fun _ => 0) 3-pref (fun _ => 0) 4| < |(0:ℝ)| := by
  simp [falling,Lim,pref]

abbrev SignedLogFamily := @example_3_3_29
abbrev LogRatio := @p138_l49
abbrev BeyondHalf := @p138_l52
abbrev Alternates := @definition_3_3_31
abbrev SignedMagnitudes := @signed
abbrev NestedZigzag := @p139_l06
abbrev ZigzagDiameter := @p139_l20
abbrev AlternatingFactors := @p139_l36
abbrev AlternatingBetween := @proposition_3_3_32
abbrev AlternatingTest := @corollary_3_3_33
abbrev BlockDistances := @p140_l48
abbrev EqualZeroError := @summary_3_3_34_counterexample
abbrev AlternatingSummary := @summary_3_3_34_corrected
abbrev AlternatingHarmonic := @definition_3_3_35
abbrev ConditionalHarmonic := @corollary_3_3_36
abbrev ParityBounds := @exercise_3_3_8_a
abbrev SplitDistance := @exercise_3_3_8_b
abbrev SignedTailBounds := @exercise_3_3_8_c
abbrev PanelLimit := @p146_l14
abbrev HarmonicLogTwo := @exercise_3_3_10_a
abbrev LeibnizQuarter := @exercise_3_3_10_b
abbrev FirstSumOutside := @p146_l30_counterexample
abbrev EventualPanel := @p146_l30_corrected

abbrev LogEndpointSign := @p138_l34_counterexample
abbrev NegativeLogTwo := @p138_l51
abbrev NoSignedEscape := @p138_l52_counterexample
abbrev PositiveLogEscape := @p138_l52_corrected
abbrev CollapsedDiameter := @p139_l20_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter03
