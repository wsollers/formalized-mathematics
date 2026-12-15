import Bridger.RealAnalysisConstructive.Chapter01.Goldbach
import Bridger.RealAnalysisConstructive.Chapter02.Brackets
import Mathlib.NumberTheory.ZetaValues

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Chapter01 Chapter02
open scoped Topology

abbrev definition_3_1_1 := ℕ → ℝ
abbrev SeqR := definition_3_1_1
abbrev notation_3_1_2 (a : SeqR) (n : ℕ) := a (n+1)
def p116_l09 (n : ℕ) : ℝ × ℝ × ℝ :=
  (2^n, (1/2)^n, Real.sqrt^[n] 2)

def Mod (a : SeqR) (x : ℝ) (N : ℝ → ℕ) :=
  ∀ e > 0, ∀ i ≥ N e, |a i - x| ≤ e
def Strong (a : SeqR) (x : ℝ) (N : ℝ → ℕ) :=
  ∀ e > 0, ∀ i ≥ N e, |a i - x| < e
def definition_3_1_3 (a : SeqR) (x : ℝ) := ∃ N, Mod a x N
def definition_3_1_11 (a : SeqR) (N : ℝ → ℕ) :=
  ∀ e > 0, 0 < N e ∧ ∀ i ≥ N e, ∀ j ≥ N e, |a i - a j| ≤ e
abbrev PairMod := definition_3_1_11
abbrev Lim (a : SeqR) (x : ℝ) := Tendsto a atTop (𝓝 x)

variable {a b : SeqR} {x y : ℝ} {N M : ℝ → ℕ}

theorem remark_3_1_4 {r : ℝ} (p : 0 < r) (q : r < 1) :
    (Strong a x N → Mod a x N) ∧ (Mod a x N → Strong a x (fun e => N (r*e))) :=
  ⟨fun h e t i l => (h e t i l).le, fun h e t i l =>
    (h _ (mul_pos p t) i l).trans_lt (mul_lt_of_lt_one_left t q)⟩

lemma mod_iff : definition_3_1_3 a x ↔ Lim a x := by
  rw [Lim, Metric.tendsto_atTop]
  simp only [Real.dist_eq]
  constructor
  · rintro ⟨N,h⟩ e p
    exact ⟨_,(remark_3_1_4 (by norm_num : (0:ℝ)<1/2) (by norm_num)).2 h e p⟩
  · intro h
    choose! N k using h
    exact ⟨N,fun e p i l => (k e p i l).le⟩

lemma pair_iff : (∃ N, PairMod a N) ↔ CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  simp only [Real.dist_eq]
  constructor
  · rintro ⟨N,h⟩ e p
    exact ⟨N (e/2),fun i l j m =>
      ((h _ (half_pos p)).2 i l j m).trans_lt (half_lt_self p)⟩
  · intro h
    choose! N k using h
    exact ⟨fun e => N e+1,fun e p => ⟨Nat.succ_pos _,fun i l j m =>
      (k e p i (Nat.le_of_succ_le l) j (Nat.le_of_succ_le m)).le⟩⟩

theorem p117_l10 (m : ℕ) (p : 0 < m) :
    (∀ k ≥ m, |1/(k:ℝ) - 0| ≤ 1/m) ∧ |1/(m:ℝ)-0| = 1/m ∧
      ∀ k ≥ 2*m, |1/(k:ℝ)-0| < 1/m := by
  have t (k : ℕ) : |1/(k:ℝ)-0| = 1/k := by rw [sub_zero,abs_of_nonneg (by positivity)]
  constructor
  · intro k h; rw [t]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  · refine ⟨t m,fun k h => ?_⟩
    rw [t]; exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (show m < k by omega))

theorem example_3_1_5 : Lim (fun k => 1 - 1/(k:ℝ)) 1 ∧
    ∀ e : ℝ, 0 < e → ∀ k : ℕ, 1/e < k → |1 - 1/(k:ℝ) - 1| < e := by
  refine ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)),?_⟩
  intro e p k h
  have hk : (0:ℝ) < k := lt_trans (by positivity) h
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hk,mul_comm]
  exact (div_lt_iff₀ p).mp h

lemma incompatible {u v : ℝ} (hne : u ≠ v)
    (hu : ∀ n : ℕ, ∃ k ≥ n, a k = u) (hv : ∀ n : ℕ, ∃ k ≥ n, a k = v) :
    ¬ ∃ z, Lim a z := by
  rintro ⟨z,h⟩
  obtain ⟨N,k⟩ := pair_iff.mpr h.cauchySeq
  have p := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i,r,s⟩ := hu (N (|u-v|/2))
  obtain ⟨j,t,w⟩ := hv (N (|u-v|/2))
  have d := (k _ (half_pos p)).2 i r j t
  rw [s,w] at d
  linarith

theorem example_3_1_6 : ¬ ∃ z, Lim (fun k => (-1:ℝ)^k) z := by
  apply incompatible (show (1:ℝ) ≠ -1 by norm_num)
  · exact fun n => ⟨2*n,by omega,by rw [pow_mul]; norm_num⟩
  · exact fun n => ⟨2*n+1,by omega,by rw [pow_succ,pow_mul]; norm_num⟩

def gold (n : ℕ) : ℝ := if pairTest (2*n) then 0 else 1
theorem example_3_1_7 (h : Lim gold x) : x = 0 := by
  by_contra hx
  obtain ⟨N,k⟩ := Metric.tendsto_atTop.mp h _ (abs_pos.mpr hx)
  obtain ⟨p,l,t⟩ := Nat.exists_infinite_primes N
  have z : pairTest (2*p) = true := (p084_l12 _).mpr ⟨p,p,t,t,by omega⟩
  simpa [Real.dist_eq,gold,z] using k p l

theorem p117_l56 : goldbach ↔ ∀ k : ℕ, 1 < k → gold k = 0 := by
  have t (k : ℕ) : gold k = 0 ↔ primePair (2*k) := by
    rw [← p084_l12]; simp [gold]
  constructor
  · exact fun h k p => (t k).mpr (h _ (by omega) (even_two_mul _))
  · rintro h n p ⟨k,rfl⟩
    rw [← two_mul]
    exact (t k).mp (h k (by omega))

theorem proposition_3_1_8 (h : Lim a x) (k : Lim a y) : x = y :=
  tendsto_nhds_unique h k

theorem proposition_3_1_9 (h : Lim a x) (k : Lim b y) :
    Lim (fun i => a i+b i) (x+y) ∧ Lim (fun i => a i-b i) (x-y) ∧
    Lim (fun i => a i*b i) (x*y) ∧ (y ≠ 0 → Lim (fun i => a i/b i) (x/y)) ∧
    Lim (fun i => |a i|) |x| :=
  ⟨h.add k,h.sub k,h.mul k,h.div k,h.abs⟩

theorem p118_l20_counterexample : ¬ (0:ℝ) < 1/(2*|0|) := by norm_num

theorem p118_l20_corrected (h : Mod a x N) (k : Mod b y M) :
    Mod (fun i => a i*b i) (x*y)
      (fun e => max (N (e/2/(1+|y|))) (M (min 1 (e/2/(1+|x|))))) := by
  intro e p i l
  have u := h (e/2/(1+|y|)) (by positivity) i (le_of_max_le_left l)
  have v := k (min 1 (e/2/(1+|x|))) (by positivity) i (le_of_max_le_right l)
  have w : |b i| ≤ 1+|y| := by linarith [abs_sub_abs_le_abs_sub (b i) y,v.trans (min_le_left _ _)]
  calc
    _ = |(a i-x)*b i+(b i-y)*x| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ |a i-x| * (1+|y|)+|b i-y| * (1+|x|) := by
      rw [abs_mul,abs_mul]; gcongr; linarith
    _ ≤ e := by linarith [(le_div_iff₀ (by positivity : 0 < 1+|y|)).mp u,
      (le_div_iff₀ (by positivity : 0 < 1+|x|)).mp (v.trans (min_le_right _ _))]

theorem p118_l50 (h : Mod b y M) (p : y ≠ 0) (i : ℕ) (l : M (|y|/2) ≤ i) :
    0 < |y|/2 ∧ |y|/2 ≤ |b i| := by
  have t := half_pos (abs_pos.mpr p)
  have u := abs_sub_abs_le_abs_sub y (b i)
  rw [abs_sub_comm] at u
  exact ⟨t,by linarith [h _ t i l]⟩

theorem proposition_3_1_10 (h : Lim a x) (k : Lim b y)
    (l : ∀ᶠ i in atTop, a i ≤ b i) : x ≤ y := le_of_tendsto_of_tendsto h k l

theorem p119_l10 (a : SeqR) (x : ℝ) (e : ℝ) (n : ℕ) :
    (∀ i ≥ n, |a i-x| ≤ e) ↔ ∀ i ≥ n, a i ∈ Set.Icc (x-e) (x+e) := by
  simp only [Set.mem_Icc,abs_le]
  constructor <;> intro h i p <;> specialize h i p <;> constructor <;> linarith

theorem p119_l12 {e : ℝ} (h : ∀ i > 6, |a i-x| ≤ e) :
    x+e-(x-e) = 2*e ∧ ∀ i ≥ 7, a i ∈ Set.Icc (x-e) (x+e) :=
  ⟨by ring,(p119_l10 _ _ _ _).mp h⟩

theorem p120_l03 {e : ℝ} (h : PairMod a N) (p : 0 < e) (i : ℕ) (l : N e ≤ i) :
    (∀ j ≥ N e, a j ∈ Set.Icc (a i-e) (a i+e)) ∧
    (∀ c : ℝ, |a i-c| > e → ¬ ∀ j ≥ N e, a j ∈ Set.Icc (c-e) (c+e)) :=
  ⟨(p119_l10 _ _ _ _).mp fun j m => (h e p).2 j m i l,
   fun c t u => t.not_ge ((p119_l10 _ _ _ _).mpr u i l)⟩

def squares (n : ℕ) := ∑ i ∈ range (n+1), 1/(i:ℝ)^2
theorem p120_l31 {n m : ℕ} (p : 0 < n) (l : n ≤ m) :
    0 ≤ squares m-squares n ∧ squares m-squares n ≤ 1/(n:ℝ)-1/m := by
  induction m, l using Nat.le_induction with
  | base => simp
  | succ m l ih =>
    have q : 0 < (m:ℝ) := by exact_mod_cast p.trans_le l
    have t : (1:ℝ)/(m+1)^2 ≤ 1/m-1/(m+1) := by
      field_simp; nlinarith
    rw [show squares (m+1) = squares m + 1/((m:ℝ)+1)^2 by
      unfold squares; rw [sum_range_succ,Nat.cast_add,Nat.cast_one], Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [show (0:ℝ) ≤ 1/(m+1)^2 by positivity]

theorem example_3_1_12 : PairMod squares (fun e => ⌊1/e⌋₊+1) := by
  intro e p
  refine ⟨Nat.succ_pos _,?_⟩
  have aux (n m : ℕ) (t : ⌊1/e⌋₊+1 ≤ n) (l : n ≤ m) : |squares m-squares n| ≤ e := by
    have k : 0 < n := by omega
    have s : 1/e < n := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast t)
    have u := p120_l31 k l
    rw [abs_of_nonneg u.1]
    have r : (1:ℝ)/n < e := by
      rw [div_lt_iff₀ (by positivity),mul_comm]; exact (div_lt_iff₀ p).mp s
    linarith [u.2,show (0:ℝ) ≤ 1/m by positivity]
  intro i l j t
  rcases le_total j i with d|d
  · exact aux _ _ t d
  · rw [abs_sub_comm]; exact aux _ _ l d

theorem p120_l58 : Lim squares (Real.pi^2/6) :=
  (tendsto_add_atTop_iff_nat (f := fun n => ∑ i ∈ range n, 1/(i:ℝ)^2) 1).mpr
    hasSum_zeta_two.tendsto_sum_nat

theorem proposition_3_1_13 (h : Mod a x N) :
    PairMod a (fun e => N (e/2)+1) := by
  intro e p
  refine ⟨Nat.succ_pos _,fun i l j t => ?_⟩
  have u := h _ (half_pos p) i (Nat.le_of_succ_le l)
  have v := h _ (half_pos p) j (Nat.le_of_succ_le t)
  linarith [abs_sub_le (a i) x (a j), abs_sub_comm x (a j)]

def panels (a : SeqR) (N : ℝ → ℕ) : Set Panel :=
  {I | ∃ k : ℕ, 0 < k ∧ I = (a (N (1/k))-1/k, a (N (1/k))+1/k)}

lemma tiny {e : ℝ} (p : 0 < e) : ∃ k : ℕ, 0 < k ∧ 1/(k:ℝ) < e := by
  obtain ⟨k,h⟩ := exists_nat_gt (1/e)
  have u : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) h)
  exact ⟨k,u,(div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ p).mp h)⟩

theorem p121_l05 (h : PairMod a N) : Fine (panels a N) ∧ Coherent (panels a N) := by
  constructor
  · intro e p
    obtain ⟨k,t,l⟩ := tiny (half_pos p)
    refine ⟨_,⟨k,t,rfl⟩,?_⟩
    simp only [span]; linarith
  · rintro I ⟨k,t,rfl⟩ J ⟨m,u,rfl⟩
    let n := max (N (1/k)) (N (1/m))
    have r := (h (1/k) (by positivity)).2 (N (1/k)) le_rfl n (le_max_left _ _)
    have s := (h (1/m) (by positivity)).2 n (le_max_right _ _) (N (1/m)) le_rfl
    dsimp; linarith [(abs_le.mp r).2,(abs_le.mp s).2]

theorem theorem_3_1_14 (h : PairMod a N) :
    ∃ z : Number, Common (panels a N) (val z) ∧ Lim a (val z) := by
  obtain ⟨p,q⟩ := p121_l05 h
  refine ⟨complete _ p q,commonValue p q,Metric.tendsto_atTop.mpr ?_⟩
  intro e t
  obtain ⟨k,l,w⟩ := tiny (half_pos t)
  have v := commonValue p q _ ⟨k,l,rfl⟩
  simp only [Set.mem_Icc] at v
  refine ⟨N (1/k),fun i r => ?_⟩
  rw [Real.dist_eq,abs_lt]
  have s := abs_le.mp ((h (1/k) (by positivity)).2 i r _ le_rfl)
  constructor <;> linarith

theorem proposition_3_1_15 (h : PairMod a N) (k : Lim a x) : Mod a x N := by
  intro e p i l
  exact le_of_tendsto ((tendsto_const_nhds (x := a i)).sub k).abs
    ((eventually_ge_atTop (N e)).mono fun j t => (h e p).2 i l j t)

theorem p120_l63 : CauchySeq a ↔ ∃ x, Lim a x := by
  constructor
  · intro h
    obtain ⟨N,l⟩ := pair_iff.mpr h
    obtain ⟨z,_,k⟩ := theorem_3_1_14 l
    exact ⟨_,k⟩
  · rintro ⟨x,k⟩; exact k.cauchySeq

theorem p116_l05 :
    (∀ (S : RFam) (X : Number), converges S X → ∃ I : ℕ → RBox,
      (∀ n, I n ∈ S ∧ X ∈ I n ∧ val (lengthR (I n)) < 1/((n:ℝ)+1)) ∧
      Lim (fun n => val (I n).lo) (val X) ∧ Lim (fun n => val (I n).hi) (val X)) ∧
    (∀ (a : SeqR) (N : ℝ → ℕ), PairMod a N → ∃ X : Number,
      Common (panels a N) (val X) ∧ Mod a (val X) N ∧ converges (measured X) X) := by
  constructor
  · intro S X t
    obtain ⟨f,g⟩ := p081_l04.mp t
    have select (n : ℕ) : ∃ I ∈ S, val (lengthR I) < 1/((n:ℝ)+1) := by
      obtain ⟨I,h,k⟩ := remark_1_7_6.mp f (1/((n:ℚ)+1)) (by positivity)
      exact ⟨I,h,by simpa using realLt.mp k⟩
    choose I h k using select
    refine ⟨I,fun n => ⟨h n,g _ (h n),k n⟩,?_,?_⟩
    all_goals
      apply Metric.tendsto_atTop.mpr
      intro e p
      obtain ⟨M,l⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const p)
      refine ⟨M,fun n u => ?_⟩
      have v := (k n).trans (l n u)
      rw [lengthR,valSub] at v
      obtain ⟨r,s⟩ := memVal.mp (g _ (h n))
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  · intro a N h
    obtain ⟨X,c,t⟩ := theorem_3_1_14 h
    exact ⟨X,c,proposition_3_1_15 h t,proposition_1_8_10 X⟩

abbrev FamilySequenceCorrespondence := @p116_l05
abbrev ThreeLists := @p116_l09
abbrev RealSequence := @definition_3_1_1
abbrev StartAtOne := @notation_3_1_2
abbrev SequenceConvergence := @definition_3_1_3
abbrev StrengthenModulus := @remark_3_1_4
abbrev ReciprocalThreshold := @p117_l10
abbrev ApproachOne := @example_3_1_5
abbrev OscillatingSigns := @example_3_1_6
abbrev PairIndicator := @gold
abbrev GoldbachLimit := @example_3_1_7
abbrev GoldbachRange := @p117_l56
abbrev UniqueSequenceLimit := @proposition_3_1_8
abbrev SequenceAlgebra := @proposition_3_1_9
abbrev VanishingProductBudget := @p118_l20_counterexample
abbrev ProductModulus := @p118_l20_corrected
abbrev DenominatorTail := @p118_l50
abbrev SequenceOrder := @proposition_3_1_10
abbrev CenteredTail := @p119_l10
abbrev SeventhOnward := @p119_l12
abbrev CauchyModulus := @definition_3_1_11
abbrev MovingPanel := @p120_l03
abbrev TelescopeSquares := @p120_l31
abbrev SquareModulus := @example_3_1_12
abbrev EulerBasel := @p120_l58
abbrev CauchyEquivalence := @p120_l63
abbrev HalfErrorCauchy := @proposition_3_1_13
abbrev CompleteSequence := @theorem_3_1_14
abbrev ReciprocalPanels := @p121_l05
abbrev RetainThreshold := @proposition_3_1_15

end
end Bridger.RealAnalysisConstructive.Chapter03
