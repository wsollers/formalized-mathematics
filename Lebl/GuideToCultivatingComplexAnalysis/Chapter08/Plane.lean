import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Divisors
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Topology

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter04 Chapter05
open scoped Topology
variable {a : ℕ → ℂ} {μ : ℂ → ℕ} {ℓ : ℕ → ℕ}

def escapes (a : ℕ → ℂ) := ∀ K : Set ℂ, IsCompact K → {i | a i ∈ K ∧ a i ≠ 0}.Finite

def lists (a : ℕ → ℂ) (μ : ℂ → ℕ) :=
  escapes a ∧ ∀ z ≠ 0, (copies a z).ncard = μ z

def equation_8_1 (a : ℕ → ℂ) (ℓ : ℕ → ℕ) :=
  ∀ r : ℝ, 0 < r → Summable (fun i => (r / ‖a i‖)^(ℓ i+1))
abbrev AdmissibleDegrees := equation_8_1

def elementarySeq (a : ℕ → ℂ) (ℓ : ℕ → ℕ) (i : ℕ) (z : ℂ) := Elementary (ℓ i) (z / a i)
def canonical (a : ℕ → ℂ) (ℓ : ℕ → ℕ) (m : ℕ) (z : ℂ) :=
  z^m * prodValue (elementarySeq a ℓ) z

lemma eventuallyOutside {S : Set ℕ} (h : S.Finite) : ∀ᶠ n in atTop, n ∉ S := by
  obtain ⟨N,q⟩ := h.bddAbove
  exact (eventually_gt_atTop N).mono fun _ hn m => hn.not_ge (q m)

theorem p201_l40 (h : escapes a) (r : ℝ) :
    ∀ᶠ i in atTop, a i = 0 ∨ r < ‖a i‖ := by
  filter_upwards [eventuallyOutside (h _ (isCompact_closedBall 0 r))] with i t
  exact or_iff_not_imp_left.mpr fun v => lt_of_not_ge fun e =>
    t ⟨by simpa [mem_closedBall] using e,v⟩
abbrev EscapeCompactDiscs := @p201_l40

lemma halfSeries : Summable (fun i : ℕ => (1/2 : ℝ)^(i+1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem p201_l42 (h : escapes a) : AdmissibleDegrees a id := by
  intro r p
  apply halfSeries.of_norm_bounded_eventually_nat
  filter_upwards [p201_l40 h (2*r)] with i b
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  rcases b with b|b
  · rw [b]; simp
  exact (div_le_iff₀ (by linarith : 0 < ‖a i‖)).mpr (by linarith)
abbrev LinearDegreesWork := @p201_l42

lemma seqEntire (a : ℕ → ℂ) (ℓ : ℕ → ℕ) (i : ℕ) :
    Holomorphic (elementarySeq a ℓ i) univ :=
  fun z _ => (elementaryDiff (ℓ i) _).comp z (differentiableAt_fun_id.div_const _)

theorem p201_l43 (h : escapes a) (t : AdmissibleDegrees a ℓ) :
    normalProduct (elementarySeq a ℓ) univ := by
  apply normalMajorant isOpen_univ (seqEntire a ℓ)
  intro K _ k
  obtain ⟨r,p,b⟩ := k.isBounded.subset_ball_lt 0 0
  refine ⟨_,t r p,?_⟩
  filter_upwards [p201_l40 h r] with i u
  intro z hz
  have j : ‖z‖ ≤ r := by simpa using (mem_ball.mp (b hz)).le
  have v : ‖z/a i‖ ≤ r / ‖a i‖ := by
    rw [norm_div]; exact div_le_div_of_nonneg_right j (norm_nonneg _)
  have w : r / ‖a i‖ ≤ 1 := by
    rcases u with u|u
    · simp [u]
    exact div_le_one_of_le₀ u.le (norm_nonneg _)
  rw [norm_sub_rev]
  exact (lemma_8_2_3 (ℓ i) (v.trans w)).trans (pow_le_pow_left₀ (norm_nonneg _) v _)
abbrev CanonicalCompactProduct := @p201_l43

theorem theorem_8_2_4 (j : lists a μ) (t : AdmissibleDegrees a ℓ) :
    normalProduct (elementarySeq a ℓ) univ ∧ realizes univ μ (canonical a ℓ (μ 0)) := by
  have h := p201_l43 j.1 t
  have d := seqEntire a ℓ
  have q := corollary_8_1_9 isOpen_univ d h
  let P := prodValue (elementarySeq a ℓ)
  refine ⟨h,fun z hz => (differentiableAt_fun_id.pow _).mul (q.1 z hz),fun z hz => ?_⟩
  have D := analytic isOpen_univ q.1 z hz
  change analyticOrderAt ((id : ℂ → ℂ) ^ μ 0 * P) z = _
  rw [analyticOrderAt_mul (analyticAt_id.pow _) D,analyticOrderAt_pow analyticAt_id]
  by_cases u : z = 0
  · subst z
    have b : P 0 ≠ 0 := by
      intro e
      obtain ⟨i,x⟩ := (q.2 0 trivial).mp e
      simpa [elementarySeq,elementaryZeroIff] using x
    rw [D.analyticOrderAt_eq_zero.mpr b,analyticOrderAt_id]; simp
  have v : (copies a z).Finite := (j.1 {z} isCompact_singleton).subset
    fun i (e : a i = z) => ⟨e,by rwa [e]⟩
  rw [analyticAt_id.analyticOrderAt_eq_zero.mpr u,smul_zero,zero_add,← j.2 z u]
  apply countProduct isOpen_univ d h hz v
  · intro i
    by_cases w : a i = 0
    · simp [elementarySeq,elementaryZeroIff,w,copies,Ne.symm u]
    exact ((p200_l12 (ℓ i) w).2 z).trans eq_comm
  · intro i hi
    change a i = z at hi
    exact hi ▸ (p200_l12 (ℓ i) (show a i ≠ 0 by rwa [hi])).1
abbrev WeierstrassPlaneProduct := @theorem_8_2_4

theorem p201_l03 (h : divisorData univ μ) :
    ∃ a, lists a μ ∧ AdmissibleDegrees a id ∧
      normalProduct (elementarySeq a id) univ ∧ realizes univ μ (canonical a id (μ 0)) := by
  obtain ⟨a,_,r,k⟩ := enumCopies h 0
  have j : lists a μ := ⟨fun K => k K (subset_univ _),fun z v => (r z trivial v).2⟩
  exact ⟨a,j,p201_l42 j.1,theorem_8_2_4 j (p201_l42 j.1)⟩
abbrev PrescribedPlaneDivisor := @p201_l03

theorem p201_l119 (h : escapes a) (b : ∀ i, i ≤ ℓ i) : AdmissibleDegrees a ℓ := by
  intro r p
  apply (p201_l42 h r p).of_norm_bounded_eventually_nat
  filter_upwards [p201_l40 h r] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply pow_le_pow_of_le_one (by positivity) _ (Nat.add_le_add_right (b i) 1)
  rcases hi with hi|hi
  · simp [hi]
  exact div_le_one_of_le₀ hi.le (norm_nonneg _)
abbrev HigherDegreesWork := @p201_l119

theorem exercise_8_2_1 {ε : ℝ} (p : 0 < ε)
    (b : ∀ i : ℕ, (i+1 : ℝ) ^ (1+ε) ≤ ‖a i‖) :
    normalProduct (fun i z => 1 - z / a i) univ := by
  apply normalMajorant isOpen_univ (fun i z _ => by fun_prop)
  intro K _ k
  obtain ⟨r,q,t⟩ := k.isBounded.subset_ball_lt 0 0
  have S := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr
    (show 1 < 1+ε by linarith))
  refine ⟨_,S.mul_left r,Eventually.of_forall fun i z hz => ?_⟩
  have v : ‖z‖ ≤ r := by simpa using (mem_ball.mp (t hz)).le
  simp only [sub_right_comm (1 : ℂ),sub_self,zero_sub,norm_neg,norm_div,
    Nat.cast_add,Nat.cast_one,← div_eq_mul_inv]
  rw [show (1:ℂ) - z / a i - 1 = -(z / a i) by ring,norm_neg,norm_div]
  exact div_le_div₀ q.le v (by positivity) (b i)
abbrev SuperlinearGenusZero := @exercise_8_2_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
