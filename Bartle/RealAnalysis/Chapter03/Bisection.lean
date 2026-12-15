import Bartle.RealAnalysis.Chapter03.Selections

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set
open scoped Classical

def often (x : SeqR) (a b : ℝ) := ∀ N : ℕ, ∃ j > N, x j ∈ Icc a b

structure Box (x : SeqR) where
  l : ℝ
  r : ℝ
  i : ℕ
  hits : often x l r
  mem : x i ∈ Icc l r

variable {x : SeqR}

-- 91:9-25 RecurrentHalf
theorem p091_l09 (B : Box x) :
    ∃ C : Box x, B.i < C.i ∧ B.l ≤ C.l ∧ C.r ≤ B.r ∧ C.r-C.l = (B.r-B.l)/2 ∧
      (∀ n > B.i, x n ∈ Icc C.l C.r → C.i ≤ n) ∧
      (if _ : often x B.l ((B.l+B.r)/2) then C.l = B.l else C.r = B.r) := by
  classical
  let m := (B.l+B.r)/2
  have p := B.mem.1.trans B.mem.2
  by_cases h : often x B.l m
  · have t := h B.i
    have e := Nat.find_spec t
    refine ⟨⟨_,_,_,h,e.2⟩,e.1,le_rfl,show m ≤ B.r by unfold m; linarith,
      show m-B.l = _ by unfold m; ring,fun n hn g => Nat.find_min' t ⟨hn,g⟩,?_⟩
    simp [show often x B.l ((B.l+B.r)/2) from h]
  · have q : often x m B.r := by
      unfold often at h
      push Not at h
      obtain ⟨k,hk⟩ := h
      intro N
      obtain ⟨n,hn,e⟩ := B.hits (max N k)
      obtain ⟨g,r⟩ := max_lt_iff.mp hn
      exact ⟨n,g,le_of_not_ge (fun t => hk n r ⟨e.1,t⟩),e.2⟩
    have t := q B.i
    have e := Nat.find_spec t
    refine ⟨⟨_,_,_,q,e.2⟩,e.1,show B.l ≤ m by unfold m; linarith,le_rfl,
      show B.r-m = _ by unfold m; ring,fun n hn g => Nat.find_min' t ⟨hn,g⟩,?_⟩
    simp [show ¬ often x B.l ((B.l+B.r)/2) from h]

-- 91:6-35 NestedBisectionSelection
theorem theorem_3_4_8_bisection {a b : ℝ} (p : ∀ n ≥ 1, x n ∈ Icc a b) :
    ∃ B : ℕ → Box x, (B 0).i = 1 ∧ StrictMono (fun n => (B n).i) ∧
      (∀ n, (B (n+1)).l ≥ (B n).l ∧ (B (n+1)).r ≤ (B n).r ∧
        (B n).r-(B n).l = (b-a)/2^n) ∧
      ∃ c, (∀ n, c ∈ Icc (B n).l (B n).r) ∧ Lim (fun n => x (B n).i) c := by
  classical
  let start : Box x := ⟨a,b,1,fun N => ⟨N+1,by omega,p _ (by omega)⟩,p 1 le_rfl⟩
  choose F h using fun A : Box x => p091_l09 A
  let B := fun n : ℕ => F^[n] start
  have s (n) : B (n+1) = F (B n) := Function.iterate_succ_apply' _ _ _
  have l : Monotone (fun n => (B n).l) := monotone_nat_of_le_succ fun n => by
    rw [s]; exact (h _).2.1
  have r : Antitone (fun n => (B n).r) := antitone_nat_of_succ_le fun n => by
    rw [s]; exact (h _).2.2.1
  have d (n) : (B n).r-(B n).l = (b-a)/2^n := by
    induction n with
    | zero => simp [B,start]
    | succ n ih => rw [s,(h _).2.2.2.1,ih,pow_succ]; ring
  let c := sSup (range fun n => (B n).l)
  have u (i j) : (B i).l ≤ (B j).r := by
    rcases le_total i j with g|g
    · exact (l g).trans ((B j).mem.1.trans (B j).mem.2)
    · exact ((B i).mem.1.trans (B i).mem.2).trans (r g)
  have k (n) : c ∈ Icc (B n).l (B n).r :=
    ⟨le_csSup ⟨(B n).r,by rintro _ ⟨j,rfl⟩; exact u j n⟩ (mem_range_self n),
      csSup_le (range_nonempty _) (by rintro _ ⟨j,rfl⟩; exact u j n)⟩
  refine ⟨B,rfl,strictMono_nat_of_lt_succ (fun n => by rw [s]; exact (h _).1),
    fun n => ⟨l (Nat.le_succ n),r (Nat.le_succ n),d n⟩,c,k,?_⟩
  apply smallError (v := fun n => (b-a)/2^n) (by
    simpa [div_eq_mul_inv] using (example_3_1_11_b (by norm_num : (0:ℝ) < 2⁻¹)
      (by norm_num)).const_mul (b-a))
  filter_upwards with n
  rw [← d,abs_le]
  constructor <;> linarith [(B n).mem.1,(B n).mem.2,(k n).1,(k n).2]

def signed (n : ℕ) : ℝ := (-1)^n/(n:ℝ)

-- 92:70-71 NegativeDyadicMembership
theorem exercise_3_4_13 (k n : ℕ) (hn : 0 < n) :
    signed n ∈ Icc (-(1/(2:ℝ)^k)) 0 ↔ n%2 = 1 ∧ 2^k ≤ n := by
  unfold signed
  by_cases e : n%2 = 1
  · have t : (-1:ℝ)^n = -1 := by
      calc
        _ = (-1:ℝ)^(2*(n/2)+1) := by congr 1; omega
        _ = _ := by norm_num [pow_succ,pow_mul]
    rw [t,mem_Icc,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [e,true_and,one_mul,and_iff_left (neg_nonpos.mpr (by positivity : 0 ≤ 1/(n:ℝ)))]
    exact_mod_cast Iff.rfl
  · have t : (-1:ℝ)^n = 1 := by
      calc
        _ = (-1:ℝ)^(2*(n/2)) := by congr 1; omega
        _ = _ := by norm_num [pow_mul]
    simp [e,t,hn.ne',not_le.mpr (by positivity : 0 < 1/(n:ℝ))]

-- 376:8-8 OddEnumerationFailsAtSix
theorem hint_3_4_13_counterexample : signed 11 ∉ Icc (-(1/(2:ℝ)^4)) 0 := by
  rw [exercise_3_4_13 4 11 (by decide)]; decide

-- 376:8-8 LeastAdmissibleOdd
theorem hint_3_4_13_corrected (k i : ℕ) :
    often signed (-(1/(2:ℝ)^(k+1))) 0 ∧
    ¬ often signed (-(1/(2:ℝ)^k)) (-(1/(2:ℝ)^(k+1))) ∧
    ∃! j, IsLeast {n | i < n ∧ signed n ∈ Icc (-(1/(2:ℝ)^k)) 0} j ∧
      j = 2*(max (i+1) (2^k)/2)+1 := by
  have powNonneg := Nat.zero_le (2^k)
  refine ⟨?_,?_,?_⟩
  · intro N
    refine ⟨2*(N+2^(k+1))+1,by omega,?_⟩
    rw [exercise_3_4_13 _ _ (by omega)]
    omega
  · intro h
    obtain ⟨j,hj,e⟩ := h (2^(k+1))
    have p := (exercise_3_4_13 k j (by omega)).mp ⟨e.1,e.2.trans (by simp)⟩
    have t : |signed j| = 1/(j:ℝ) := by simp [signed,abs_div,abs_pow]
    have l : (2:ℝ)^(k+1) < j := by exact_mod_cast hj
    linarith [e.2,neg_le_abs (signed j),one_div_lt_one_div_of_lt (by positivity) l]
  · refine ⟨_,⟨⟨⟨show i < 2*(max (i+1) (2^k)/2)+1 by omega,?_⟩,?_⟩,rfl⟩,fun _ h => h.2⟩
    · rw [exercise_3_4_13 _ _ (by omega)]; omega
    · rintro j ⟨hj,h⟩
      rw [exercise_3_4_13 _ _ (by omega)] at h
      omega

def dyadicIndex : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*(max (dyadicIndex k+1) (2^k)/2)+1

-- 92:70-71 SignedDyadicSubsequence
theorem exercise_3_4_13_indices :
    (List.range 7).map dyadicIndex = [1,3,5,7,9,17,33] ∧ StrictMono dyadicIndex ∧
    (∀ k, IsLeast {n | dyadicIndex k < n ∧ signed n ∈ Icc (-(1/(2:ℝ)^k)) 0} (dyadicIndex (k+1))) ∧
    Lim (signed ∘ dyadicIndex) 0 := by
  have h (k) : IsLeast {n | dyadicIndex k < n ∧ signed n ∈ Icc (-(1/(2:ℝ)^k)) 0} (dyadicIndex (k+1)) := by
    obtain ⟨i,⟨hi,e⟩,_⟩ := (hint_3_4_13_corrected k (dyadicIndex k)).2.2
    rw [e] at hi
    exact hi
  have m := strictMono_nat_of_lt_succ fun k => (h k).1.1
  refine ⟨by decide,m,h,?_⟩
  apply smallError (example_3_1_6_a.comp m.tendsto_atTop)
  filter_upwards with n
  simp [signed,abs_div,abs_pow]

abbrev RecurrentHalf := @p091_l09
abbrev NestedBisectionSelection := @theorem_3_4_8_bisection
abbrev NegativeDyadicMembership := @exercise_3_4_13
abbrev OddEnumerationFailsAtSix := @hint_3_4_13_counterexample
abbrev LeastAdmissibleOdd := @hint_3_4_13_corrected
abbrev SignedDyadicSubsequence := @exercise_3_4_13_indices

end
end Bartle.RealAnalysis.Chapter03
