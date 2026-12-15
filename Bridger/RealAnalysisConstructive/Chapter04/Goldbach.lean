import Bridger.RealAnalysisConstructive.Chapter04.Steps
import Bridger.RealAnalysisConstructive.Chapter01.Goldbach
import Mathlib.Algebra.Order.Group.MinMax

namespace Bridger.RealAnalysisConstructive.Chapter04
open Set Chapter01

def p180_l06 := residueSign
def p180_l09 := goldDigit p180_l06
def p180_l23 := goldSum p180_l06
def p180_l30 := goldR p180_l06

def p181_l03 (n : ℕ) (r : ℚ) : ℚ :=
  let g := p180_l23 (n+1)
  g - (g+1)*max (1-3*r) 0 + (1-g)*max (3*r-2) 0

noncomputable section
abbrev G₄ := val p180_l30
theorem p180_l41 : goldbach ↔ G₄ = 0 := by
  simpa only [G₄,p180_l30,realEq,valZero] using exercise_goldbach_2 p180_l06

def polygon (g x : ℝ) := g - (g+1)*max (1-3*x) 0 + (1-g)*max (3*x-2) 0
def p180_l50 := polygon G₄

theorem p180_l54 {x : ℝ} (i : x ∈ Icc (0:ℝ) (1/3)) :
    p180_l50 x = 3*x*(G₄+1)-1 := by
  unfold p180_l50 polygon
  rw [max_eq_left (by linarith [i.2]),max_eq_right (by linarith [i.2])]; ring

theorem p180_l57 {x : ℝ} (i : x ∈ Icc (1/3:ℝ) (2/3)) : p180_l50 x = G₄ := by
  unfold p180_l50 polygon
  rw [max_eq_right (by linarith [i.1]),max_eq_right (by linarith [i.2])]; ring

theorem p180_l60 {x : ℝ} (i : x ∈ Icc (2/3:ℝ) 1) :
    p180_l50 x = 3*G₄-2-3*x*(G₄-1) := by
  unfold p180_l50 polygon
  rw [max_eq_right (by linarith [i.1]),max_eq_left (by linarith [i.1])]; ring

theorem p180_l65 :
    StrictMonoOn p180_l50 (Icc 0 (1/3)) ∧
    EqOn p180_l50 (fun _ => G₄) (Icc (1/3) (2/3)) ∧
    StrictMonoOn p180_l50 (Icc (2/3) 1) := by
  have h := p085_l20 p180_l06
  rw [realLe,valAbs,valEmbed] at h
  norm_num at h
  have u : -1 < G₄ ∧ G₄ < 1 := abs_lt.mp (h.trans_lt (by norm_num))
  refine ⟨?_,fun _ i => p180_l57 i,?_⟩
  · intro x i y j t
    rw [p180_l54 i,p180_l54 j]
    linarith [mul_pos (sub_pos.mpr t) (show 0 < G₄+1 by linarith [u.1])]
  · intro x i y j t
    rw [p180_l60 i,p180_l60 j]
    linarith [mul_pos (sub_pos.mpr t) (sub_pos.mpr u.2)]

def nodes : ℕ → ℝ := fun i => (i:ℝ) / 3
def heights : ℕ → ℝ
  | 0 => -1
  | 1 => G₄
  | 2 => G₄
  | _ => 1

theorem appendix_4_iii_2 :
    ∃ F, UC F (Icc 0 1) ∧ EqOn F p180_l50 (Icc 0 1) ∧
      (∀ i < 3, EqOn F (line (nodes i) (nodes (i+1)) (heights i) (heights (i+1)))
        (Icc (nodes i) (nodes (i+1)))) ∧ ∀ i ≤ 3, F (nodes i) = heights i := by
  obtain ⟨F,u,k,v⟩ := corollary_4_2_23 nodes heights 3 (by
    intro i _; unfold nodes; rw [Nat.cast_succ]; linarith)
  refine ⟨F,by simpa [nodes] using u,?_,k,v⟩
  intro x i
  rcases le_total x (1/3) with a|a
  · have j : x ∈ Icc (0:ℝ) (1/3) := ⟨i.1,a⟩
    rw [k 0 (by decide) (show x ∈ Icc (nodes 0) (nodes (0+1)) by simpa [nodes] using j),p180_l54 j]
    norm_num [line,nodes,heights,p170_l33] <;> ring
  rcases le_total x (2/3) with b|b
  · have j : x ∈ Icc (1/3:ℝ) (2/3) := ⟨a,b⟩
    rw [k 1 (by decide) (show x ∈ Icc (nodes 1) (nodes (1+1)) by norm_num [nodes]; exact j),
      p180_l57 j]
    norm_num [line,nodes,heights,p170_l33] <;> ring
  · have j : x ∈ Icc (2/3:ℝ) 1 := ⟨b,i.2⟩
    rw [k 2 (by decide) (show x ∈ Icc (nodes 2) (nodes (2+1)) by norm_num [nodes]; exact j),
      p180_l60 j]
    norm_num [line,nodes,heights,p170_l33] <;> ring

theorem p181_l07 : UC p180_l50 (Icc 0 1) := by
  obtain ⟨_,u,k,_⟩ := appendix_4_iii_2
  exact replaceUC u k

theorem p181_l09 : p180_l50 0 = -1 ∧ p180_l50 1 = 1 ∧ p180_l50 (1/2) = G₄ := by
  exact ⟨by rw [p180_l54 (by norm_num)]; ring,by rw [p180_l60 (by norm_num)]; ring,
    p180_l57 (by norm_num)⟩

theorem p181_l11 {x : ℝ} (i : x ∈ Icc (1/3:ℝ) (2/3)) :
    p180_l50 x = 0 ↔ goldbach := by rw [p180_l57 i,p180_l41]

theorem p181_l12_pos (h : 0 < G₄) :
    ∃ z ∈ Ioo (0:ℝ) (1/3), p180_l50 z = 0 ∧
      ∀ x ∈ Icc (0:ℝ) 1, p180_l50 x = 0 → x = z := by
  let z := 1/(3*(G₄+1))
  have k : 0 < 3*(G₄+1) := by positivity
  have i : z ∈ Ioo (0:ℝ) (1/3) := ⟨one_div_pos.mpr k,(div_lt_iff₀ k).mpr (by linarith)⟩
  refine ⟨z,i,?_,?_⟩
  · rw [p180_l54 (Ioo_subset_Icc_self i)]
    have w : z*(3*(G₄+1)) = 1 := div_mul_cancel₀ _ k.ne'
    linarith
  · intro x j w
    rcases le_total x (1/3) with a|a
    · rw [p180_l54 ⟨j.1,a⟩] at w
      exact (eq_div_iff k.ne').mpr (by linarith)
    rcases le_total x (2/3) with b|b
    · rw [p180_l57 ⟨a,b⟩] at w; exact (h.ne' w).elim
    rw [p180_l60 ⟨b,j.2⟩] at w
    rcases j.2.eq_or_lt with c|c
    · rw [c] at w; linarith
    · linarith [mul_pos (sub_pos.mpr c) h]

theorem p181_l12_neg (h : G₄ < 0) :
    ∃ z ∈ Ioo (2/3:ℝ) 1, p180_l50 z = 0 ∧
      ∀ x ∈ Icc (0:ℝ) 1, p180_l50 x = 0 → x = z := by
  let z := (2-3*G₄)/(3*(1-G₄))
  have k : 0 < 3*(1-G₄) := by linarith
  have i : z ∈ Ioo (2/3:ℝ) 1 :=
    ⟨(lt_div_iff₀ k).mpr (by linarith),(div_lt_iff₀ k).mpr (by linarith)⟩
  refine ⟨z,i,?_,?_⟩
  · rw [p180_l60 (Ioo_subset_Icc_self i)]
    have w : z*(3*(1-G₄)) = 2-3*G₄ := (div_mul_cancel₀ _ k.ne')
    linarith
  · intro x j w
    rcases le_total (2/3) x with a|a
    · rw [p180_l60 ⟨a,j.2⟩] at w; exact (eq_div_iff k.ne').mpr (by linarith)
    rcases le_total (1/3) x with b|b
    · rw [p180_l57 ⟨b,a⟩] at w; exact (h.ne w).elim
    rw [p180_l54 ⟨j.1,b⟩] at w
    rcases j.1.eq_or_lt with c|c
    · rw [← c] at w; norm_num at w
    · linarith [mul_neg_of_pos_of_neg c h]

def OuterZero :=
  (0 < G₄ ∧ ∃ z ∈ Ioo (0:ℝ) (1/3), p180_l50 z = 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, p180_l50 x = 0 → x = z) ∨
  (G₄ < 0 ∧ ∃ z ∈ Ioo (2/3:ℝ) 1, p180_l50 z = 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, p180_l50 x = 0 → x = z)

theorem p181_l12 {m : ℕ} (h : alarm m = true) : OuterZero := by
  have scan (n : ℕ) :
      (goldSum p180_l06 n = 0 ∧ (0 < n → goldDigit p180_l06 n = 0)) ∨
        0 < G₄ ∨ G₄ < 0 := by
    induction n with
    | zero => exact .inl ⟨by simp [goldSum],by simp⟩
    | succ n ih =>
      rcases ih with ⟨z,_⟩|t
      · by_cases d : goldDigit p180_l06 (n+1) = 0
        · exact .inl ⟨by rw [stepGold,z,d]; ring,fun _ => d⟩
        · right
          rcases firstDigit p180_l06 z d with ⟨_,p⟩|⟨_,p⟩
          · left; simpa only [G₄,p180_l30,realLt,valZero] using p
          · right; simpa only [G₄,p180_l30,realLt,valZero] using p
      · exact .inr t
  obtain ⟨_,_,u,⟨n,rfl⟩,v⟩ := (p084_l15 m).mp h
  rcases scan n with t|p|p
  · have r := ((digitZero p180_l06 n).mp (t.2 (by omega))).resolve_left (by omega)
    rw [two_mul] at r
    exact (v r).elim
  · exact .inl ⟨p,p181_l12_pos p⟩
  · exact .inr ⟨p,p181_l12_neg p⟩

theorem p181_l13 (h : ¬ goldbach) : OuterZero := by
  have k : G₄ ≠ 0 := fun e => h (p180_l41.mpr e)
  rcases ne_iff_lt_or_gt.mp k with p|p
  · exact .inr ⟨p,p181_l12_neg p⟩
  · exact .inl ⟨p,p181_l12_pos p⟩

theorem p181_l14 (s : SignAt (p180_l50 (1/2))) : goldbach ∨ ∃ m, alarm m = true := by
  rw [p181_l09.2.2] at s
  exact p175_l45 p180_l06 s

theorem p181_l15 {x : ℝ} (i : x ∈ Icc (0:ℝ) 1) (h : p180_l50 x = 0) :
    0 ≤ G₄ ∨ G₄ ≤ 0 := by
  rcases alternatives (show (1/3:ℝ) < 2/3 by norm_num) x with l|r
  · right; by_contra! t
    obtain ⟨z,j,_,k⟩ := p181_l12_pos t
    exact l.not_ge ((k _ i h).le.trans j.2.le)
  · left; by_contra! t
    obtain ⟨z,j,_,k⟩ := p181_l12_neg t
    exact r.not_ge (j.1.le.trans (k _ i h).ge)

theorem appendix_4_iii_1 :
    HasSum (fun i : ℕ => (p180_l09 (i+1):ℝ) / 2^(i+1)) G₄ := by
  simpa only [G₄,p180_l30,p180_l09,dyad,one_mul,Rat.cast_inv,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,Rat.cast_ofNat,one_div,inv_pow,div_eq_mul_inv] using p085_l04 p180_l06

lemma parameterError {x : ℝ} (i : x ∈ Icc (0:ℝ) 1) (u v : ℝ) :
    |polygon u x-polygon v x| ≤ |u-v| := by
  let c := 1-max (1-3*x) 0-max (3*x-2) 0
  have t : |c| ≤ 1 := by
    unfold c; rw [abs_le]
    obtain ⟨a,b⟩ := i
    simp only [max_def]; split_ifs <;> constructor <;> linarith
  rw [show polygon u x-polygon v x = (u-v)*c by unfold polygon c; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) t

lemma argumentError {u : ℝ} (s : |u| ≤ 1) (x y : ℝ) :
    |polygon u x-polygon u y| ≤ 12*|x-y| := by
  have a : |max (1-3*x) 0-max (1-3*y) 0| ≤ 3*|x-y| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1-3*x-(1-3*y) = -(3*(x-y)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have b : |max (3*x-2) 0-max (3*y-2) 0| ≤ 3*|x-y| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 3*x-2-(3*y-2) = 3*(x-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  obtain ⟨p,q⟩ := abs_le.mp s
  rw [show polygon u x-polygon u y =
    (1-u)*(max (3*x-2) 0-max (3*y-2) 0)-(u+1)*(max (1-3*x) 0-max (1-3*y) 0) by
      unfold polygon; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-u),
    abs_of_nonneg (by linarith : 0 ≤ u+1)]
  linarith [mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ u+1),
    mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-u),abs_nonneg (x-y)]

theorem p181_l05 (X : Number) (j : val X ∈ Icc (0:ℝ) 1) {e : ℚ} (h : 0 < e)
    (n : ℕ) (k : 2/e < (n:ℚ)+1) {I : Q} (i : I ∈ X.boxes) (q : width I < e/24) :
    |p180_l50 (val X)-(p181_l03 n I.fst:ℝ)| < e := by
  let t := p180_l23 (n+1)
  have w := p085_l15 p180_l06 n h k
  have s := inside (A := p180_l30) (I := goldBox p180_l06 n) ⟨n,rfl⟩
  have l : 2*dyad n < e := by simp only [width,goldBox,box] at w; linarith
  have m : |G₄-(t:ℝ)| < (e:ℝ)/2 := by
    simp only [brackets,goldBox,box,Rat.cast_add,Rat.cast_sub] at s
    have d : 2*(dyad n:ℝ) < e := by exact_mod_cast l
    unfold G₄ t p180_l23
    rw [abs_lt]; constructor <;> linarith [s.1,s.2]
  have a : |(t:ℝ)| ≤ 1 := by
    have b := p084_l45 p180_l06 (Nat.zero_le (n+1))
    rw [show goldSum p180_l06 0 = 0 by simp [goldSum],sub_zero,
      show dyad 0 = 1 by simp [dyad]] at b
    have c : |t| ≤ 1 := b.trans (sub_le_self _ (dyadPos _).le)
    exact_mod_cast c
  have r : |val X-(I.fst:ℝ)| < (e:ℝ)/24 := by
    have o := inside i
    rw [abs_of_nonneg (sub_nonneg.mpr o.1)]
    exact (sub_le_sub o.2 (le_refl (I.fst:ℝ))).trans_lt (by unfold width at q; exact_mod_cast q)
  have z : (p181_l03 n I.fst:ℝ) = polygon (t:ℝ) I.fst := by
    simp [p181_l03,polygon,t]
  rw [z]
  unfold p180_l50
  linarith [abs_sub_le (polygon G₄ (val X)) (polygon t (val X)) (polygon t I.fst),
    argumentError a (val X) I.fst,parameterError j G₄ t]

theorem p181_l06 (X : Number) (j : val X ∈ Icc (0:ℝ) 1) {e : ℚ} (h : 0 < e) :
    ∃ n : ℕ, ∃ I ∈ X.boxes, |p180_l50 (val X)-(p181_l03 n I.fst:ℝ)| < e := by
  obtain ⟨n,t⟩ := exists_nat_gt (2/e)
  obtain ⟨I,i,q⟩ := X.valid.1 (e/24) (by positivity)
  exact ⟨n,I,i,p181_l05 X j h n (by linarith) i q⟩

abbrev ResidueSelector := @p180_l06
abbrev SignedTest := @p180_l09
abbrev SignedPartialSum := @p180_l23
abbrev GoldbachPresentation := @p180_l30
abbrev ConjectureAtZero := @p180_l41
abbrev GoldbachFunction := @p180_l50
abbrev InitialThird := @p180_l54
abbrev MiddleThird := @p180_l57
abbrev FinalThird := @p180_l60
abbrev ThreeSegmentGraph := @p180_l65
abbrev RationalGoldbachEvaluation := @p181_l03
abbrev EvaluationBudget := @p181_l05
abbrev GoldbachFunctionPrecision := @p181_l06
abbrev LocateFromFiniteAlarm := @p181_l12
abbrev ExternalOuterZero := @p181_l13
abbrev UniformGoldbach := @p181_l07
abbrev ThreeSamples := @p181_l09
abbrev MiddleZeros := @p181_l11
abbrev UniqueLeftZero := @p181_l12_pos
abbrev UniqueRightZero := @p181_l12_neg
abbrev BisectionDecision := @p181_l14
abbrev RootGivesWeakSign := @p181_l15
abbrev GoldbachSeriesIdentity := @appendix_4_iii_1
abbrev GoldbachByInterpolation := @appendix_4_iii_2
end
end Bridger.RealAnalysisConstructive.Chapter04
