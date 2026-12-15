import Bridger.RealAnalysisConstructive.Chapter03.Series

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology
variable {s t : SeqR} {r p : ℝ}

def harm (i : ℕ) := 1/((i:ℝ)+1)
def ps (p : ℝ) (i : ℕ) := 1/((i:ℝ)+1)^p

theorem p133_l47 {n : ℕ} (p : 1 < n) : 1/2 < pref harm (2*n)-pref harm n := by
  rw [two_mul,p132_l03,add_sub_cancel_left]
  have q : (1:ℝ) < n := by exact_mod_cast p
  have k : ∑ _i ∈ range n, 1/(2*(n:ℝ)) = (1:ℝ)/2 := by
    simp only [sum_const,card_range,nsmul_eq_mul]; field_simp
  rw [← k,pref]
  apply sum_lt_sum
  · intro i t
    unfold tail harm; push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith [show (i:ℝ)+1 ≤ n by exact_mod_cast (mem_range.mp t)]
  · refine ⟨0,mem_range.mpr (by omega),?_⟩
    unfold tail harm; push_cast
    apply one_div_lt_one_div_of_lt (by positivity); linarith

theorem p133_l68 : 3 < pref harm 16 := by norm_num [harm,pref,sum_range_succ]
theorem p133_l113_counterexample : pref harm (2^1) = 1+1/2 := by norm_num [pref,harm,sum_range_succ]
theorem p133_l113_corrected (k : ℕ) (p : 2 ≤ k) :
    1+(k:ℝ)/2 < pref harm (2^k) := by
  induction k,p using Nat.le_induction with
  | base => norm_num [pref,harm,sum_range_succ]
  | succ k p ih =>
    rw [pow_succ',Nat.cast_succ]
    linarith [p133_l47 (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0))]

theorem proposition_3_3_16 : Tendsto (pref harm) atTop atTop := by
  apply (escapesUp (fun n => by unfold harm; positivity)).mp
  intro h
  obtain ⟨B,k⟩ := exercise_3_1_12 (p120_l63.mpr (show ∃ x, Lim (pref harm) x from h))
  obtain ⟨n,p⟩ := exists_nat_gt (2*B)
  have t := p133_l113_corrected (n+2) (by omega)
  push_cast at t
  linarith [(abs_lt.mp (k (2^(n+2)))).2]
theorem p133_l119 : Lim harm 0 ∧ ¬Conv harm :=
  ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    (escapesUp (fun n => by unfold harm; positivity)).mpr proposition_3_3_16⟩

theorem p134_l20 {N m n : ℕ} (h : ∀ i ≥ N, |s i| ≤ t i) (l : N ≤ m) (u : m ≤ n) :
    |pref s n-pref s m| ≤ pref t n-pref t m := by
  rw [p132_l49 _ u,p132_l49 _ u]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i p => h i (l.trans (mem_Ico.mp p).1))

theorem theorem_3_3_17_1 (h : ∀ᶠ i in atTop, |s i| ≤ t i) (k : Conv t) : Conv s := by
  obtain ⟨N,v⟩ := eventually_atTop.mp h
  rw [proposition_3_3_12] at k ⊢
  intro e p
  obtain ⟨M,u⟩ := k e p
  refine ⟨max N M,fun m l n r => ?_⟩
  have w := u m (by omega) n r
  rw [← p132_l49 _ (by omega : m+1 ≤ n+1)] at w ⊢
  exact (p134_l20 v (by omega) (by omega)).trans_lt (abs_lt.mp w).2

lemma escapeShift (s : SeqR) (N : ℕ) :
    Tendsto (pref s) atTop atTop ↔ Tendsto (pref (tail s N)) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat (f := pref s) N]
  constructor
  · intro h; refine tendsto_atTop.2 fun x => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (pref s N+x))] with i l
    rw [add_comm i N,p132_l03] at l
    exact le_of_add_le_add_left l
  · intro h; refine tendsto_atTop.2 fun x => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (x-pref s N))] with i l
    rw [add_comm i N,p132_l03]; linarith

lemma escapeOfPositive (h : ∀ᶠ i in atTop, 0 ≤ s i) (k : ¬Conv s) :
    Tendsto (pref s) atTop atTop := by
  obtain ⟨N,p⟩ := eventually_atTop.mp h
  rw [escapeShift s N]
  exact (escapesUp (s := tail s N) (fun i => p _ (Nat.le_add_right _ _))).mp
    (mt (proposition_3_3_11_1 _ _).mpr k)

theorem theorem_3_3_17_2 (h : ∀ᶠ i in atTop, |s i| ≤ t i) (k : ¬Conv s) :
    Tendsto (pref t) atTop atTop :=
  escapeOfPositive (h.mono fun i l => (abs_nonneg _).trans l) (mt (theorem_3_3_17_1 h) k)

theorem proposition_3_3_18 (p : ℝ) :
    (Conv (ps p) ↔ 1 < p) ∧ (p ≤ 1 → Tendsto (pref (ps p)) atTop atTop) := by
  have h : Conv (ps p) ↔ 1 < p := by
    rw [positiveSum (fun i => by unfold ps; positivity)]
    unfold ps
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^p) 1).trans Real.summable_one_div_nat_rpow
  refine ⟨h,fun q => theorem_3_3_17_2 (s := harm) ?_ p133_l119.2⟩
  apply Eventually.of_forall
  intro n; unfold harm ps
  rw [abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ n+1) q

theorem exercise_3_3_2_a (h : p ≤ 1) : Tendsto (pref (ps p)) atTop atTop :=
  (proposition_3_3_18 p).2 h
theorem p134_l29 (n : ℕ) :
    ps 2 (n+1) < telescoper n := by
  unfold ps telescoper; push_cast; rw [Real.rpow_two]
  apply one_div_lt_one_div_of_lt (by positivity); nlinarith [Nat.cast_nonneg (α := ℝ) n]
theorem p131_l117 : Conv (ps 3) := (proposition_3_3_18 3).1.mpr (by norm_num)
theorem p134_l59 (p : ℝ) (q : 1 < p) (j : ℕ) :
    (∑ i ∈ Ico ((2:ℕ)^j) (2^(j+1)), 1/(i:ℝ)^p) ≤
      (1/(2:ℝ)^(p-1))^j := by
  have v : (0:ℝ) < 2^j := by positivity
  calc
    _ ≤ ∑ _i ∈ Ico ((2:ℕ)^j) (2^(j+1)), 1/((2:ℝ)^j)^p := by
      apply sum_le_sum; intro i t
      apply one_div_le_one_div_of_le (by positivity)
      exact rpow_le_rpow v.le (by exact_mod_cast (mem_Ico.mp t).1) (by linarith)
    _ = _ := by
      rw [sum_const,Nat.card_Ico,pow_succ',two_mul,Nat.add_sub_cancel,nsmul_eq_mul]
      push_cast
      rw [← rpow_natCast (2:ℝ) j,← rpow_mul (by norm_num),mul_comm (j:ℝ),rpow_mul
        (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,rpow_natCast,rpow_sub (by norm_num : (0:ℝ)<2),
        rpow_one,div_pow,div_pow]
      simp [div_eq_mul_inv,mul_comm]

lemma ratioCompare (hs : ∀ᶠ i in atTop, 0 ≤ s i) (ht : ∀ᶠ i in atTop, 0 ≤ t i)
    (p : 0 < r) (k : Lim (fun i => s i/t i) r) (u : Conv t) : Conv s := by
  obtain ⟨y,l⟩ := u
  refine theorem_3_3_17_1 (t := fun i => (r+1)*t i) ?_ ⟨_,SumTo.scale l _⟩
  filter_upwards [hs,ht,k.eventually_lt_const (show r < r+1 by linarith),
    k.eventually (lt_mem_nhds p)] with i a b c d
  have w : 0 < t i := b.lt_of_ne fun h => by simp [← h] at d
  rw [abs_of_nonneg a]
  exact ((div_lt_iff₀ w).mp c).le
theorem theorem_3_3_19 (hs : ∀ᶠ i in atTop, 0 ≤ s i) (ht : ∀ᶠ i in atTop, 0 ≤ t i)
    (p : 0 < r) (k : Lim (fun i => s i/t i) r) : Conv s ↔ Conv t :=
  ⟨ratioCompare ht hs (inv_pos.mpr p) (by simpa [inv_div] using k.inv₀ p.ne'),
    ratioCompare hs ht p k⟩
theorem remark_3_3_20 : Lim (fun i => ps 2 i/telescoper i) 1 ∧ Conv (ps 2) := by
  have h : Lim (fun i => ps 2 i/telescoper i) 1 := by
    have k := p133_l119.1.const_add 1
    rw [add_zero] at k
    apply k.congr
    intro i; unfold ps telescoper harm; rw [rpow_two]; field_simp; ring
  exact ⟨h,(theorem_3_3_19 (Eventually.of_forall fun i => by unfold ps; positivity)
    (Eventually.of_forall fun i => by unfold telescoper; positivity) one_pos h).mpr
      ⟨1,example_3_3_7⟩⟩

theorem p135_l25 {a : ℝ} (p : 0 < a) (b : ℝ) :
    Tendsto (pref (fun i => 1/(a*((i:ℝ)+1)+b))) atTop atTop := by
  let s : SeqR := fun i => 1/(a*((i:ℝ)+1)+b)
  have k : Lim (fun i => a+b*harm i) a := by simpa using (p133_l119.1.const_mul b).const_add a
  have w := k.eventually (lt_mem_nhds p)
  have eq (i : ℕ) : a*((i:ℝ)+1)+b = (a+b*harm i)*(i+1) := by
    unfold harm; field_simp <;> ring
  have u : ∀ᶠ i in atTop, 0 ≤ s i := w.mono fun i l => by
    unfold s; rw [eq]; positivity
  apply escapeOfPositive u
  apply mt (theorem_3_3_19 u (Eventually.of_forall (fun i => by unfold harm; positivity))
    (inv_pos.mpr p) _).mp p133_l119.2
  apply (k.inv₀ p.ne').congr'
  filter_upwards [w] with i l
  unfold s; rw [eq]; unfold harm at *; field_simp

theorem proposition_3_3_27 (h : Absolute s) : Conv s :=
  theorem_3_3_17_1 (t := fun i => |s i|) (Eventually.of_forall fun _ => le_rfl) h
theorem p138_l22 {N : ℝ → ℕ} (h : PairMod (pref fun i => |s i|) N) : PairMod (pref s) N := by
  intro e p; refine ⟨(h e p).1,fun i l j m => ?_⟩
  have u := (h e p).2
  have v {a b : ℕ} (t : a ≤ b) := p134_l20 (s := s) (t := fun i => |s i|)
    (fun _ _ => le_rfl) (Nat.zero_le a) t
  rcases le_total j i with t|t
  · exact (v t).trans (abs_le.mp (u i l j m)).2
  · rw [abs_sub_comm]; exact (v t).trans (abs_le.mp (u j m i l)).2

abbrev ReciprocalCubes := @p131_l117
abbrev HarmonicEscape := @proposition_3_3_16
abbrev HarmonicBlock := @p133_l47
abbrev SixteenTerms := @p133_l68
abbrev SecondHarmonic := @p133_l113_counterexample
abbrev DyadicGrowth := @p133_l113_corrected
abbrev NullYetDivergent := @p133_l119
abbrev MajorantTest := @theorem_3_3_17_1
abbrev MinorantTest := @theorem_3_3_17_2
abbrev TailComparison := @p134_l20
abbrev SquareComparison := @p134_l29
abbrev PowerSeriesCriterion := @proposition_3_3_18
abbrev DyadicMajorant := @p134_l59
abbrev LimitComparison := @theorem_3_3_19
abbrev SecondSquareProof := @remark_3_3_20
abbrev AffineDenominators := @p135_l25
abbrev AbsoluteImpliesOrdered := @proposition_3_3_27
abbrev SameAbsoluteModulus := @p138_l22
abbrev SlowPowerDivergence := @exercise_3_3_2_a

end
end Bridger.RealAnalysisConstructive.Chapter03
