import Abbott.UnderstandingAnalysis.Chapter03.IrrationalSets
import Mathlib.Data.Nat.Pairing

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem SafeEnumeration (x : ℝ) (hx : Irrational x) :
    ∃ f : ℕ → ℚ, Function.Surjective f ∧ ∀ n, (1/2:ℝ)^(3*n+3) ≤ |x-f n| := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  obtain ⟨b,hb,_⟩ := exists_rat_btwn (show x+1 < x+2 by linarith)
  let a := fun n : ℕ => q (Nat.unpair n).1
  let f := fun n : ℕ => if (1/2:ℝ)^(3*n+3) ≤ |x-a n| then a n else b
  refine ⟨f,?_,?_⟩
  · intro r
    obtain ⟨k,hk⟩ := hq r
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
      (abs_pos.mpr (sub_ne_zero.mpr (show x ≠ (r:ℝ) from fun h => hx ⟨r,h.symm⟩)))
      (by norm_num : (1/2:ℝ)<1)
    let n := Nat.pair k m
    have hn : m ≤ n := Nat.right_le_pair _ _
    have ha : a n = r := by simp [a,n,hk]
    have hle : (1/2:ℝ)^(3*n+3) ≤ |x-a n| := by
      rw [ha]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : m ≤ 3*n+3)).trans hm.le
    exact ⟨n,(if_pos hle).trans ha⟩
  · intro n
    unfold f
    split
    · assumption
    · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by linarith [neg_le_abs (x-(b:ℝ))])

theorem theorem_P118L031 (x : ℝ) (hx : Irrational x) :
    ∃ r : ℕ → ℚ, Function.Surjective r ∧ x ∈ (RationalBalls r)ᶜ ∧ x ∉ derivedSet (RationalBalls r)ᶜ := by
  let T := fun k : ℕ => (1/8:ℝ)^k
  have hp (k : ℕ) : 0 < T k := by unfold T; positivity
  have right (k : ℕ) : ∃ q : ℚ, x+T k/2 < q ∧ (q:ℝ) < x+T k/2+T k/32 :=
    exists_rat_btwn (by linarith [hp k])
  have left (k : ℕ) : ∃ q : ℚ, x-T k/4-T k/32 < q ∧ (q:ℝ) < x-T k/4 :=
    exists_rat_btwn (by linarith [hp k])
  choose a ha using right
  choose b hb using left
  obtain ⟨f,hf,hs⟩ := SafeEnumeration x hx
  let r := fun n : ℕ => if n%3=0 then a (n/3) else if n%3=1 then b (n/3) else f (n/3)
  have r0 (k : ℕ) : r (3*k) = a k := by simp [r]
  have r1 (k : ℕ) : r (3*k+1) = b k := by
    unfold r
    rw [show (3*k+1)%3=1 by omega,show (3*k+1)/3=k by omega]; simp
  have r2 (k : ℕ) : r (3*k+2) = f k := by
    unfold r
    rw [show (3*k+2)%3=2 by omega,show (3*k+2)/3=k by omega]; simp
  have p0 (k : ℕ) : (1/2:ℝ)^(3*k+1) = T k/2 := by
    rw [pow_succ,pow_mul]; norm_num [T]; ring
  have p1 (k : ℕ) : (1/2:ℝ)^(3*k+1+1) = T k/4 := by rw [pow_succ,p0]; ring
  have hm : x ∈ (RationalBalls r)ᶜ := by
    intro hh
    obtain ⟨n,hn⟩ := mem_iUnion.mp hh
    rw [mem_ball,Real.dist_eq] at hn
    let k := n/3
    rcases (show n=3*k ∨ n=3*k+1 ∨ n=3*k+2 by unfold k; omega) with he|he|he
    · rw [he,r0,p0,abs_lt] at hn; linarith [(ha k).1]
    · rw [he,r1,p1,abs_lt] at hn; linarith [(hb k).2]
    · rw [he,r2] at hn; exact (hs k).not_gt hn
  refine ⟨r,fun q => ?_,hm,fun h => ?_⟩
  · obtain ⟨k,hk⟩ := hf q
    exact ⟨_,(r2 k).trans hk⟩
  · obtain ⟨y,⟨hy,hy'⟩,hne⟩ := (definition_3_2_4 _ _).mp h (1/4) (by norm_num)
    rw [mem_ball,Real.dist_eq] at hy
    obtain ⟨k,h1,h2⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < 4*|y-x| from mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne)))
      (by linarith) (by norm_num : (0:ℝ)<1/8) (by norm_num)
    rw [pow_succ] at h1
    change T k * (1/8) < _ at h1
    change _ ≤ T k at h2
    apply hy'
    rcases hne.lt_or_gt with hl|hl
    · rw [abs_of_neg (sub_neg.mpr hl)] at h1 h2
      refine mem_iUnion.mpr ⟨3*k+1,?_⟩
      rw [r1,p1,mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [(hb k).1,(hb k).2,hp k]
    · rw [abs_of_pos (sub_pos.mpr hl)] at h1 h2
      refine mem_iUnion.mpr ⟨3*k,?_⟩
      rw [r0,p0,mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [(ha k).1,(ha k).2,hp k]
abbrev IsolatedIrrationalRemainder := @theorem_P118L031

end Abbott.UnderstandingAnalysis.Chapter03
