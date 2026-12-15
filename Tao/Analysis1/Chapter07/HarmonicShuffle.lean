import Tao.Analysis1.Chapter07.Alternating
import Tao.Analysis1.Chapter07.Rearrangements
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Example 7.4.4. A pair in the original list and a triple in the new one
have different endpoints. No unordered sum is used to compare their limits. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Filter Real
open scoped Topology

def altOne (i : ℕ) := (-1:ℝ)^i / ((i:ℝ)+1)

-- 193:70-71 Delete the first two terms of the positive-first alternating harmonic series.
def example_7_4_4_series (i : ℕ) := altOne (2+i)
abbrev ThirdOnward := example_7_4_4_series

private theorem two_step (a : Stream) (n : ℕ) :
    Prefix a (2*(n+1)) = Prefix a (2*n) + a (2*n) + a (2*n+1) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,prefix_succ,prefix_succ]

-- 194:6-7 Complete pairs from one give the difference between two harmonic numbers.
theorem p194_l06_pairs (n : ℕ) :
    Prefix altOne (2*n) = (_root_.harmonic (2*n):ℝ) - _root_.harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [two_step,ih,show 2*(n+1)=2*n+1+1 by omega,harmonic_succ (2*n+1),harmonic_succ (2*n),
      harmonic_succ n]
    simp only [altOne,pow_succ,pow_mul]
    push_cast
    norm_num
    field_simp
    <;> ring
abbrev AlternatingHarmonicPairs := p194_l06_pairs

-- 194:6-7 The harmonic-minus-log limit identifies the even subsequence and hence the whole sum.
theorem p194_l06_log : SumsTo altOne (log 2) := by
  obtain ⟨p,d,h⟩ := example_7_2_13_terms
  have c : SeriesConverges altOne := by
    have eq : signed 0 unitFrac = altOne := by
      funext i
      simp [signed,unitFrac,altOne,div_eq_mul_inv]
    rw [← eq]
    exact
      (proposition_7_2_12 0 p (fun i => d (Nat.le_succ i))).mpr h
  obtain ⟨L,H⟩ := c
  have e : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have T : Approaches (fun n => Prefix altOne (2*n)) (log 2) := by
    have u := ((tendsto_harmonic_sub_log.comp e).sub tendsto_harmonic_sub_log).add_const (log 2)
    rw [sub_self,zero_add] at u
    apply u.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply,p194_l06_pairs,Nat.cast_mul,Nat.cast_ofNat,
      log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
    ring
  have eq : L = log 2 := tendsto_nhds_unique (H.comp e) T
  rwa [← eq]
abbrev AlternatingHarmonicLog := p194_l06_log

-- 194:4-7 The original list converges conditionally, not absolutely, to log 2 minus one half.
theorem example_7_4_4 :
    OnlyConditional ThirdOnward ∧ SumsTo ThirdOnward (log 2-1/2) := by
  have t : SumsTo ThirdOnward (log 2-1/2) := by
    have h := (DropPrefixLimit altOne 2 _).mp p194_l06_log
    rwa [show Prefix altOne 2 = 1/2 by norm_num [Prefix,definition_7_2_2_prefix,
      Finset.sum_range_succ,altOne]] at h
  refine ⟨⟨⟨_,t⟩,?_⟩,t⟩
  have eq : (fun i => |ThirdOnward i|) = fun i => unitFrac (2+i) := by
    funext i; simp [ThirdOnward,example_7_4_4_series,altOne,abs_div,abs_pow,unitFrac,
      abs_of_nonneg (by positivity : 0 ≤ ((2+i:ℕ):ℝ)+1)] <;> positivity
  unfold Absolute definition_7_2_8
  rw [eq]
  intro h
  obtain ⟨_,t',_⟩ := PrefixPlusTail unitFrac 2 (.inr h)
  exact p183_l38.2 ⟨_,t'⟩
abbrev OriginalHarmonicTail := example_7_4_4

-- 194:8-9 Every pair has positive total; its first term is positive.
theorem p194_l08 (n : ℕ) :
    ThirdOnward (2*n) = 1/(2*(n:ℝ)+3) ∧
    ThirdOnward (2*n+1) = -(1/(2*(n:ℝ)+4)) ∧
    0 < ThirdOnward (2*n) + ThirdOnward (2*n+1) := by
  have A : ThirdOnward (2*n) = 1/(2*(n:ℝ)+3) := by
    unfold ThirdOnward example_7_4_4_series altOne
    rw [pow_add,pow_mul]; push_cast; norm_num <;> ring
  have B : ThirdOnward (2*n+1) = -(1/(2*(n:ℝ)+4)) := by
    unfold ThirdOnward example_7_4_4_series altOne
    rw [pow_add,pow_succ _ (2*n),pow_mul]; push_cast; norm_num <;> ring
  refine ⟨A,B,?_⟩
  rw [A,B,← sub_eq_add_neg]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
abbrev PositiveHarmonicPairs := p194_l08

-- 194:9-12 Every nonempty prefix is positive, for both even and odd lengths.
theorem p194_l09 (k : ℕ) (hk : 0 < k) : 0 < Prefix ThirdOnward k := by
  have h (n : ℕ) : 0 ≤ Prefix ThirdOnward (2*n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [two_step]; linarith [(p194_l08 n).2.2]
  obtain ⟨n,hn⟩ : ∃ n, k=2*(n+1) ∨ k=2*n+1 := by
    by_cases e : k%2=0
    · exact ⟨k/2-1,.inl (by omega)⟩
    · exact ⟨k/2,.inr (by omega)⟩
  rcases hn with rfl|rfl
  · rw [two_step]; linarith [h n,(p194_l08 n).2.2]
  · rw [prefix_succ,(p194_l08 n).1]; exact add_pos_of_nonneg_of_pos (h n) (by positivity)
abbrev PositiveHarmonicPrefixes := p194_l09

-- 194:13-15 Map triple positions to one even offset and the next two odd offsets, with explicit inverse.
def example_7_4_4_perm : Equiv.Perm ℕ where
  toFun i := if i%3=0 then 2*(i/3) else 4*(i/3)+2*(i%3)-1
  invFun j := if j%2=0 then 3*(j/2) else 3*(j/4)+(j%4+1)/2
  left_inv i := by dsimp only; split_ifs <;> first | contradiction | omega
  right_inv j := by dsimp only; split_ifs <;> first | contradiction | omega
abbrev TwoNegativesShuffle := example_7_4_4_perm

def shuffled : Stream := ThirdOnward ∘ TwoNegativesShuffle

-- 194:13-18 The triple at offset k uses denominators 2k+3, 4k+4 and 4k+6.
theorem p194_l13 (k : ℕ) :
    shuffled (3*k) = 1/(2*(k:ℝ)+3) ∧
    shuffled (3*k+1) = -(1/(4*(k:ℝ)+4)) ∧
    shuffled (3*k+2) = -(1/(4*(k:ℝ)+6)) := by
  have r (i : ℕ) : TwoNegativesShuffle i =
      if i%3=0 then 2*(i/3) else 4*(i/3)+2*(i%3)-1 := rfl
  have a : TwoNegativesShuffle (3*k) = 2*k := by rw [r]; split <;> omega
  have b : TwoNegativesShuffle (3*k+1) = 2*(2*k)+1 := by rw [r]; split <;> omega
  have c : TwoNegativesShuffle (3*k+2) = 2*(2*k+1)+1 := by rw [r]; split <;> omega
  unfold shuffled
  simp only [Function.comp_apply,a,b,c]
  refine ⟨(p194_l08 k).1,?_,?_⟩
  · rw [(p194_l08 (2*k)).2.1]; push_cast; ring
  · rw [(p194_l08 (2*k+1)).2.1]; push_cast; ring
abbrev ShuffleBlockTerms := p194_l13

-- 194:16-18 The printed parenthesis is negative, but its last denominator is not the sixth term.
theorem p194_l17_counterexample :
    (1/5-1/8-1/9 : ℝ) < 0 ∧ shuffled 5 ≠ -(1/9) := by
  have h := (p194_l13 1).2.2
  norm_num at h
  rw [h]
  norm_num
abbrev NinthNotInSecondBlock := p194_l17_counterexample

-- 194:16-18 The actual second block ends with a tenth, and has negative total.
theorem p194_l17_corrected :
    shuffled 3 = 1/5 ∧ shuffled 4 = -(1/8) ∧ shuffled 5 = -(1/10) ∧
    shuffled 3 + shuffled 4 + shuffled 5 < 0 := by
  obtain ⟨h,k,l⟩ := p194_l13 1
  norm_num at h k l
  exact ⟨h,k,l,by linarith⟩
abbrev CorrectSecondBlock := p194_l17_corrected

-- 194:16-18 Every complete triple is negative and equals half a pair from the tail starting at two.
theorem p194_l16 (k : ℕ) :
    let t := shuffled (3*k)+shuffled (3*k+1)+shuffled (3*k+2)
    t < 0 ∧ t = (altOne (2*k+1)+altOne (2*k+2))/2 := by
  obtain ⟨u,v,w⟩ := p194_l13 k
  dsimp only
  rw [u,v,w]
  have E : 1/(2*(k:ℝ)+3) + -(1/(4*(k:ℝ)+4)) + -(1/(4*(k:ℝ)+6)) =
      (1/(2*(k:ℝ)+3) - 1/(2*(k:ℝ)+2))/2 := by field_simp <;> ring
  rw [E]
  constructor
  · exact div_neg_of_neg_of_pos (sub_neg.mpr (one_div_lt_one_div_of_lt
      (by positivity) (by linarith))) (by norm_num)
  · unfold altOne
    rw [pow_add _ (2*k) 1,pow_add _ (2*k) 2,pow_mul]
    push_cast
    norm_num
    ring
abbrev NegativeShuffleBlocks := p194_l16

-- 194:16-20 Summing the triple identity leaves half the alternating prefix after removing its first term.
theorem p194_l19 (n : ℕ) :
    Prefix shuffled (3*n) = (Prefix altOne (2*n+1)-1)/2 := by
  induction n with
  | zero => norm_num [prefix_succ,altOne]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+2+1 by omega,prefix_succ,prefix_succ,prefix_succ,ih,
      show 2*(n+1)+1=2*n+1+1+1 by omega,prefix_succ _ (2*n+1+1),prefix_succ _ (2*n+1)]
    linarith [(p194_l16 n).2]
abbrev ShuffleBlockTotals := p194_l19

private theorem subseq (f : ℕ → ℕ) (h : ∀ n, n ≤ f n) : Tendsto f atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => n) h tendsto_id

-- 194:18-20 The one- and two-term remainders vanish, so the triple limit is the full rearranged sum.
theorem example_7_4_4_shuffled : SumsTo shuffled ((log 2-1)/2) := by
  let L := (log 2-1)/2
  have T : Approaches (fun n => Prefix shuffled (3*n)) L :=
    (((p194_l06_log.comp (subseq (fun n => 2*n+1) (by intro; omega))).sub_const 1).div_const 2).congr
      fun n => (p194_l19 n).symm
  have V := exercise_7_2_3 example_7_4_4.1.1
  have U : Approaches (fun n => shuffled (3*n)) 0 :=
    (V.comp (subseq (fun n => TwoNegativesShuffle (3*n)) (by
      intro n; change n ≤ if (3*n)%3=0 then 2*(3*n/3) else 4*(3*n/3)+2*(3*n%3)-1
      split <;> omega)))
  have W : Approaches (fun n => shuffled (3*n+1)) 0 :=
    (V.comp (subseq (fun n => TwoNegativesShuffle (3*n+1)) (by
      intro n; change n ≤ if (3*n+1)%3=0 then 2*((3*n+1)/3) else 4*((3*n+1)/3)+2*((3*n+1)%3)-1
      split <;> omega)))
  have T1 : Approaches (fun n => Prefix shuffled (3*n+1)) L := by
    have t := theorem_6_1_19_a T U
    rw [add_zero] at t
    exact t.congr fun n => (prefix_succ shuffled (3*n)).symm
  have T2 : Approaches (fun n => Prefix shuffled (3*n+2)) L := by
    have t := theorem_6_1_19_a T1 W
    rw [add_zero] at t
    exact t.congr fun n => (prefix_succ shuffled (3*n+1)).symm
  apply (WeakLimitCriterion ..).mpr
  intro ε he
  obtain ⟨i,A⟩ := (WeakLimitCriterion ..).mp T ε he
  obtain ⟨j,B⟩ := (WeakLimitCriterion ..).mp T1 ε he
  obtain ⟨k,C⟩ := (WeakLimitCriterion ..).mp T2 ε he
  refine ⟨3*(i+j+k),fun n hn => ?_⟩
  rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 by omega) with e|e|e
  · rw [e]; exact A (n/3) (by omega)
  · rw [e]; exact B (n/3) (by omega)
  · rw [e]; exact C (n/3) (by omega)
abbrev ShuffledHarmonicLimit := example_7_4_4_shuffled

-- 194:6-20 Certified six-place brackets on opposite sides of zero, and eventual negativity of every shuffled prefix.
theorem p194_l20 :
    0.193147 < log 2-1/2 ∧ log 2-1/2 < 0.193148 ∧
    -0.153427 < (log 2-1)/2 ∧ (log 2-1)/2 < -0.153426 ∧
    (∀ᶠ n in atTop, Prefix shuffled n < 0) ∧ ¬Absolute shuffled := by
  have l := Real.log_two_gt_d9
  have u := Real.log_two_lt_d9
  refine ⟨by linarith,by linarith,by linarith,by linarith,
    example_7_4_4_shuffled.eventually (gt_mem_nhds (by linarith)),?_⟩
  intro c
  have t := (AbsoluteRearrangement c TwoNegativesShuffle.symm).1
  exact example_7_4_4.1.2 (by simpa [shuffled,Function.comp_def] using t)
abbrev OppositeHarmonicTotals := p194_l20

end Tao.Analysis1.Chapter07
