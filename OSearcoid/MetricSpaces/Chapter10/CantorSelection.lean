import OSearcoid.MetricSpaces.Chapter10.Extensions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Set Metric Chapter03

theorem p196_l26 {y : ℝ} (member : y ∈ cantorSet) (n k : ℕ) (digit : k % 3 = 1) :
    y * 3^(n+1) ∉ Ioo (k : ℝ) (k+1) := by
  induction n generalizing y k with
  | zero =>
    rintro ⟨lower,upper⟩
    norm_num at lower upper
    have small : k < 3 := by
      have unitBound : y ≤ 1 := (cantorSet_subset_unitInterval member).2
      have gridBound : (k : ℝ) < 3 := by linarith
      exact_mod_cast gridBound
    have : k = 1 := by omega
    subst k
    rcases splitGap member with low | high <;> norm_num at lower upper <;> linarith
  | succ n earlier =>
    have split : ∃ d : ℕ, ∃ z ∈ cantorSet, y = (d + z)/3 := by
      rw [cantorSet_eq_union_halves] at member
      rcases member with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
      · exact ⟨0,z,hz,by norm_num⟩
      exact ⟨2,z,hz,by norm_num⟩
    obtain ⟨d,z,hz,rfl⟩ := split
    let shift := d * 3^(n+1)
    have divisible : 3 ∣ shift := dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero n)) d
    have scale : ((d:ℝ)+z)/3 * 3^(n+1+1) = shift + z * 3^(n+1) := by
      unfold shift; push_cast; rw [pow_succ _ (n+1)]; ring
    rw [scale]
    rintro ⟨lower,upper⟩
    have below : shift ≤ k := by
      have : (shift:ℝ) < (↑(k+1 : ℕ) : ℝ) := by
        push_cast
        linarith [mul_nonneg (cantorSet_subset_unitInterval hz).1
          (show (0:ℝ) ≤ 3^(n+1) by positivity)]
      exact Nat.le_of_lt_succ (by exact_mod_cast this)
    apply earlier (y := z) (k := k-shift) hz (by omega)
    rw [Nat.cast_sub below]
    constructor <;> linarith
abbrev MiddleGridCellsContainNoCantorPoints := @p196_l26

def rightGap (x : ℝ) := ∃ n k : ℕ, k % 3 = 1 ∧ x * 3^(n+1) = k

theorem gapSide {x : ℝ} (reduced : ReducedThird x) :
    ∃ r > 0, ∀ y ∈ cantorSet, dist y x < r →
      (rightGap x → y ≤ x) ∧ (¬ rightGap x → x ≤ y) := by
  have gap (n k : ℕ) (digit : k % 3 = 1) (y : ℝ) (member : y ∈ cantorSet)
      (near : dist y x < 1 / 3^(n+1)) :
      (x * 3^(n+1) = k → y ≤ x) ∧ (x * 3^(n+1) = k + 1 → x ≤ y) := by
    have positive : (0:ℝ) < 3^(n+1) := by positivity
    rw [Real.dist_eq,lt_div_iff₀ positive] at near
    have close : |y * 3^(n+1) - x * 3^(n+1)| < 1 := by
      rw [← sub_mul,abs_mul,abs_of_pos positive]; exact near
    have outside := p196_l26 member n k digit
    constructor <;> intro equal <;> by_contra! wrong <;> apply outside <;>
      constructor <;> linarith [(abs_lt.mp close).1,(abs_lt.mp close).2,
        mul_lt_mul_of_pos_right wrong positive]
  by_cases right : rightGap x
  · obtain ⟨n,k,digit,same⟩ := right
    exact ⟨1 / 3^(n+1),by positivity,fun y member near =>
      ⟨fun _ => (gap n k digit y member near).1 same,
        fun impossible => (impossible ⟨n,k,digit,same⟩).elim⟩⟩
  obtain ⟨n,k,positive,nonzero,_,reduced,eq⟩ := reduced
  cases n with
  | zero => omega
  | succ n =>
    have scaled := ((div_eq_iff (by positivity : (3:ℝ)^(n+1) ≠ 0)).mp eq).symm
    have notFirst : k % 3 ≠ 1 := fun digit => right ⟨n,k,digit,scaled⟩
    have shifted : x * 3^(n+1) = ((k-1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub nonzero,Nat.cast_one]; linarith
    exact ⟨1 / 3^(n+1),by positivity,fun y member near =>
      ⟨fun impossible => (right impossible).elim,
        fun _ => (gap n (k-1) (by omega) y member near).2 shifted⟩⟩

open Classical in
def p196_l04 (A : Set ℝ) (x : ℝ) :=
  if x-infDist x A ∈ A ∧ (x+infDist x A ∉ A ∨ rightGap x) then x-infDist x A
  else x+infDist x A
abbrev NearestPointWithTiesResolvedByTheLastTernaryDigit := p196_l04

variable {A : Set ℝ}

theorem selected (closed : IsClosed A) (present : A.Nonempty) (x : ℝ) :
    p196_l04 A x ∈ A ∧ dist x (p196_l04 A x) = infDist x A := by
  have available := p195_l35 closed present x
  unfold p196_l04
  split
  · exact ⟨by tauto,by rw [Real.dist_eq,sub_sub_cancel,abs_of_nonneg infDist_nonneg]⟩
  exact ⟨by tauto,by simp [Real.dist_eq,abs_of_nonneg (infDist_nonneg (x := x) (s := A))]⟩

theorem p196_l27 (inside : A ⊆ cantorSet) (closed : IsClosed A) (present : A.Nonempty)
    (x : ℝ) (member : x ∈ cantorSet) (outside : x ∉ A)
    (left : x-infDist x A ∈ A) (right : x+infDist x A ∈ A) :
    ∃ r > 0, ∀ y ∈ cantorSet, dist y x < r → p196_l04 A y = p196_l04 A x := by
  obtain ⟨r,positive,side⟩ := gapSide (p195_l39 inside member outside left right)
  refine ⟨min r (infDist x A),lt_min positive ((closed.notMem_iff_infDist_pos present).mp outside),
    fun y hy near => ?_⟩
  obtain ⟨small,closer⟩ := lt_min_iff.mp near
  rw [Real.dist_eq,abs_lt] at closer
  obtain ⟨belongs,closest⟩ := selected closed present y
  have away := infDist_le_dist_of_mem (x := x) belongs
  rw [Real.dist_eq,le_abs] at away
  rw [Real.dist_eq] at closest
  have bounds := abs_le.mp closest.le
  rcases lt_trichotomy y x with before | equal | after
  · have digit : rightGap x := by
      by_contra no
      exact before.not_ge ((side y hy small).2 no)
    have chosen : p196_l04 A x = x-infDist x A := if_pos ⟨left,.inr digit⟩
    have bound := infDist_le_dist_of_mem (x := y) left
    rw [Real.dist_eq,abs_of_pos (by linarith)] at bound
    rw [chosen]
    rcases away with h | h <;> linarith [bounds.1,bounds.2]
  · rw [equal]
  have digit : ¬ rightGap x := fun yes => after.not_ge ((side y hy small).1 yes)
  have chosen : p196_l04 A x = x+infDist x A := if_neg (by tauto)
  have bound := infDist_le_dist_of_mem (x := y) right
  rw [Real.dist_eq,abs_of_neg (by linarith)] at bound
  rw [chosen]
  rcases away with h | h <;> linarith [bounds.1,bounds.2]
abbrev TieResolutionIsLocallyConstantAtDoubleNearestPoints := @p196_l27

theorem p196_l10 (inside : A ⊆ cantorSet) (closed : IsClosed A) (present : A.Nonempty) :
    ContinuousOn (p196_l04 A) cantorSet ∧ MapsTo (p196_l04 A) cantorSet A ∧
      EqOn (p196_l04 A) id A := by
  have fixed : EqOn (p196_l04 A) id A := fun x hx =>
    (dist_eq_zero.mp ((selected closed present x).2.trans (infDist_zero_of_mem hx))).symm
  refine ⟨fun x hx => Metric.continuousWithinAt_iff.mpr fun ε positive => ?_,
    fun x _ => (selected closed present x).1,fixed⟩
  by_cases member : x ∈ A
  · refine ⟨ε/2,half_pos positive,fun y _ near => ?_⟩
    rw [fixed member,id_eq]
    have closest := (selected closed present y).2.trans_le (infDist_le_dist_of_mem member)
    exact (dist_triangle_left _ _ y).trans_lt (by linarith)
  have chooseSide (f g : ℝ → ℝ) (smooth : Continuous f) (other : Continuous g)
      (either : ∀ y, p196_l04 A y = f y ∨ p196_l04 A y = g y) (missing : g x ∉ A) :
      ∃ δ > 0, ∀ y ∈ cantorSet, dist y x < δ → dist (p196_l04 A y) (p196_l04 A x) < ε := by
    have pick (y : ℝ) (absent : g y ∉ A) : p196_l04 A y = f y :=
      (either y).resolve_right fun equal => absent (equal ▸ (selected closed present y).1)
    obtain ⟨r,pos,avoid⟩ := Metric.isOpen_iff.mp (closed.isOpen_compl.preimage other) x missing
    obtain ⟨δ,small,control⟩ := Metric.continuous_iff.mp smooth x ε positive
    refine ⟨min r δ,lt_min pos small,fun y _ near => ?_⟩
    rw [pick x missing,pick y (avoid (mem_ball.mpr (lt_min_iff.mp near).1))]
    exact control y (lt_min_iff.mp near).2
  have options (y : ℝ) : p196_l04 A y = y-infDist y A ∨ p196_l04 A y = y+infDist y A := by
    unfold p196_l04; split <;> simp
  have lower := continuous_id.sub (continuous_infDist_pt (s := A))
  have upper := continuous_id.add (continuous_infDist_pt (s := A))
  by_cases left : x-infDist x A ∈ A
  · by_cases right : x+infDist x A ∈ A
    · obtain ⟨r,pos,same⟩ := p196_l27 inside closed present x hx member left right
      exact ⟨r,pos,fun y hy near => by rw [same y hy near,dist_self]; exact positive⟩
    exact chooseSide _ _ lower upper options right
  exact chooseSide _ _ upper lower (fun y => (options y).symm) left
abbrev TernaryNearestPointSelectionRetractsTheCantorSetContinuously := @p196_l10

theorem p196_l17 (left : (2/3 : ℝ) ∈ A) (right : (8/9 : ℝ) ∈ A)
    (clearance : infDist (7/9) A = 1/9) :
    (7/9 : ℝ) ∈ cantorSet ∧ p196_l04 A (7/9) = 2/3 ∧
      ∀ y ∈ cantorSet, y ∉ Ioo (7/9 : ℝ) (8/9) := by
  have third : (1/3:ℝ) ∈ cantorSet := by simpa using branchMember oneInCantor (d := 0) (.inl rfl)
  have digit : rightGap (7/9) := ⟨1,7,by decide,by norm_num⟩
  refine ⟨by convert branchMember third (d := 2) (.inr rfl) using 1; norm_num,?_,?_⟩
  · unfold p196_l04
    rw [clearance,show (7/9:ℝ) - 1/9 = 2/3 by norm_num,if_pos ⟨left,.inr digit⟩]
  rintro y hy ⟨lo,hi⟩
  exact p196_l26 hy 1 7 (by decide) (by norm_num; constructor <;> linarith)
abbrev SevenNinthsChoosesTheLeftEndpointOfTheNearestPair := @p196_l17

end OSearcoid.MetricSpaces.Chapter10
