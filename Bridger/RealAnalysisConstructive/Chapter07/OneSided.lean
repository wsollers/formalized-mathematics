import Bridger.RealAnalysisConstructive.Chapter07.Tauber
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03
open scoped Classical
variable {s : SeqR} {L C δ σ : ℝ} {n : ℕ}

-- The transform of y Q(y) uses only radii strictly inside the disk.
lemma abelPolynomial (h : Abel s L) (Q : Polynomial ℝ) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[<] 1) (𝓝 (Q.eval 1*L)) ∧
      ∀ r ∈ Ico (0:ℝ) 1, SumTo (fun k => s k*(r^k*Q.eval (r^k))) (F r) := by
  obtain ⟨f,v,t⟩ := h
  induction Q using Polynomial.induction_on' with
  | add P Q h₁ h₂ =>
    obtain ⟨F,H,A⟩ := h₁
    obtain ⟨G,K,B⟩ := h₂
    refine ⟨fun r => F r+G r,by simpa [add_mul] using H.add K,fun r i => ?_⟩
    unfold SumTo Lim
    change Tendsto (fun n => ∑ k ∈ Finset.range n, _) atTop _
    simpa [pref,mul_add,Finset.sum_add_distrib] using (A r i).add (B r i)
  | monomial m c =>
    have u (r) (i : r ∈ Ico (0:ℝ) 1) : r^(m+1) ∈ Ico (0:ℝ) 1 :=
      ⟨pow_nonneg i.1 _,pow_lt_one₀ i.1 i.2 (Nat.succ_ne_zero _)⟩
    have j : Tendsto (fun r : ℝ => r^(m+1)) (𝓝[<] 1) (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        (((tendsto_id (x := 𝓝 (1:ℝ))).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).pow (m+1)),
        (show ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ico (0:ℝ) 1 from Ico_mem_nhdsLT zero_lt_one).mono fun r i => (u r i).2⟩
    refine ⟨fun r => c*f (r^(m+1)),by simpa using (t.comp j).const_mul c,fun r i => ?_⟩
    convert (v _ (u r i)).scale c using 1
    ext k; simp [terms,term,← pow_mul,mul_comm (m+1) k,Nat.mul_succ,pow_add]; ring

def ramp (a b y : ℝ) := max 0 (min 1 ((y-a)/(b-a)))

-- Approximate the ramp after factoring out the endpoint zeros of its difference from y.
lemma rampPolynomial {a b : ℝ} (ha : 0 < a) (hb : b < 1) (ab : a < b)
    (p : 0 < δ) (d : σ = 1 ∨ σ = -1) :
    ∃ Q : Polynomial ℝ, Q.eval 1 = 1 ∧ ∀ y ∈ Icc (0:ℝ) 1,
      σ*(y*Q.eval y-ramp a b y) ∈ Icc 0 (2*δ*y*(1-y)) := by
  let g := fun y => ramp a b y/max a y-(1-ramp a b y)/max (1-b) (1-y)
  have C : ContinuousOn g (Icc 0 1) := by
    have A (y : ℝ) := (ha.trans_le (le_max_left a y)).ne'
    have B (y : ℝ) := ((sub_pos.mpr hb).trans_le (le_max_left _ (1-y))).ne'
    unfold g ramp; fun_prop (disch := first | exact A _ | exact B _ | linarith)
  obtain ⟨P,H⟩ := exists_polynomial_near_of_continuousOn 0 1 g C δ p
  refine ⟨1+(1-Polynomial.X)*(P+Polynomial.C (σ*δ)),by simp,fun y i => ?_⟩
  have E : y+y*(1-y)*g y = ramp a b y := by
    unfold g
    rcases le_total y a with j|j
    · have z : ramp a b y = 0 := max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr j) (sub_nonneg.mpr ab.le)))
      rw [z,max_eq_right (sub_le_sub_left (j.trans ab.le) 1)]
      have := sub_pos.mpr (j.trans_lt (ab.trans hb)); field_simp; ring
    rw [max_eq_right j]
    have := ha.trans_le j
    rcases le_total y b with k|k
    · rw [max_eq_right (sub_le_sub_left k 1)]
      have := sub_pos.mpr (k.trans_lt hb); field_simp; ring
    have z : ramp a b y = 1 := by
      rw [ramp,min_eq_left ((one_le_div (sub_pos.mpr ab)).mpr (by linarith)),max_eq_right zero_le_one]
    rw [z]; simp; field_simp; ring
  have W : σ*(P.eval y-g y+σ*δ) ∈ Icc 0 (2*δ) := by
    have K := abs_lt.mp (H y i)
    rcases d with rfl|rfl <;> constructor <;> linarith [K.1,K.2]
  have J := mul_nonneg i.1 (sub_nonneg.mpr i.2)
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C]
  rw [show σ*(y*(1+(1-y)*(P.eval y+σ*δ))-ramp a b y) =
    σ*(P.eval y-g y+σ*δ)*(y*(1-y)) by rw [← E]; ring,mul_assoc (2*δ)]
  exact ⟨mul_nonneg W.1 J,mul_le_mul_of_nonneg_right W.2 J⟩

def window (δ : ℝ) (n k : ℕ) := (1-δ)*n ≤ k ∧ (k:ℝ) ≤ (1+δ)*n
def cutoff (n k : ℕ) : ℝ := if k < n then 1 else 0
def damping (n : ℕ) := exp (-(1/(n:ℝ)))

lemma cutoffPolynomial (p : 0 < δ) (q : δ ≤ 1/2) (d : σ = 1 ∨ σ = -1) :
    ∃ Q : Polynomial ℝ, Q.eval 1 = 1 ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      let y := damping n ^ k
      σ*(y*Q.eval y-cutoff n k) ∈ Icc 0
        (2*δ*y*(1-y)+if window δ n k then 1 else 0) := by
  classical
  let a := if σ = 1 then exp (-1-δ) else exp (-1)
  let b := if σ = 1 then exp (-1) else exp (-1+δ)
  have A : 0 < a := by unfold a; split <;> positivity
  have B : b < 1 := by unfold b; split <;> rw [exp_lt_one_iff] <;> linarith
  have D : a < b := by unfold a b; split <;> rw [exp_lt_exp] <;> linarith
  obtain ⟨Q,H,W⟩ := rampPolynomial A B D p d
  refine ⟨Q,H,fun n h k => ?_⟩
  intro y
  have Y : y = exp (-(k:ℝ)/n) := by unfold y damping; rw [← exp_nat_mul]; congr 1; ring
  have U := W y ⟨by rw [Y]; positivity,by
    rw [Y,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg n)⟩
  have z (j : y ≤ a) : ramp a b y = 0 := max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr j) (sub_nonneg.mpr D.le)))
  have o (j : b ≤ y) : ramp a b y = 1 := by
    rw [ramp,min_eq_left ((one_le_div (sub_pos.mpr D)).mpr (by linarith)),max_eq_right zero_le_one]
  have t : 0 ≤ ramp a b y := le_max_left _ _
  have v : ramp a b y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have V : σ*(ramp a b y-cutoff n k) ∈ Icc 0 (if window δ n k then 1 else 0) := by
    have nh : 0 < (n:ℝ) := by positivity
    by_cases w : window δ n k
    · rw [if_pos w,cutoff]
      by_cases l : k < n
      · rw [if_pos l]
        rcases d with rfl|rfl
        · rw [o (by simp only [b,if_true,Y,exp_le_exp,le_div_iff₀ nh]; linarith [show (k:ℝ) < n by exact_mod_cast l])]
          simp
        constructor <;> linarith
      rw [if_neg l]
      rcases d with rfl|rfl
      · constructor <;> linarith
      rw [z (by simp only [a,show (-1:ℝ) ≠ 1 by norm_num,if_false,Y,exp_le_exp,div_le_iff₀ nh]
                linarith [show (n:ℝ) ≤ k by exact_mod_cast le_of_not_gt l])]
      simp
    rw [if_neg w,cutoff]
    unfold window at w
    have Z := mul_pos p nh
    rcases not_and_or.mp w with l|l
    · have j : k < n := by exact_mod_cast (show (k:ℝ) < n by linarith)
      rw [if_pos j,o (by rw [Y]; unfold b; split <;> rw [exp_le_exp,le_div_iff₀ nh] <;> linarith)]
      simp
    have j : ¬k < n := by exact_mod_cast (show ¬(k:ℝ) < n by linarith)
    rw [if_neg j,z (by rw [Y]; unfold a; split <;> rw [exp_le_exp,div_le_iff₀ nh] <;> linarith)]
    simp
  constructor <;> linarith [U.1,U.2,V.1,V.2]

lemma windowSize (p : 0 < δ) (n m : ℕ) :
    ((Finset.range m).filter (window δ n)).card ≤ 2*δ*(n:ℝ)+1 := by
  let S := (Finset.range m).filter (window δ n)
  by_cases h : S.Nonempty
  · have i := (Finset.mem_filter.mp (S.min'_mem h)).2
    have j := (Finset.mem_filter.mp (S.max'_mem h)).2
    have v : S ⊆ Finset.Icc (S.min' h) (S.max' h) :=
      fun _ k => Finset.mem_Icc.mpr ⟨S.min'_le _ k,S.le_max' _ k⟩
    have W := Finset.card_le_card v
    rw [Nat.card_Icc] at W
    have w : (S.card:ℝ)+S.min' h ≤ (S.max' h:ℝ)+1 := by
      exact_mod_cast (show S.card+S.min' h ≤ S.max' h+1 by have := S.min'_le _ (S.max'_mem h); omega)
    change (S.card:ℝ) ≤ _
    linarith [i.1,j.2]
  change (S.card:ℝ) ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; positivity

lemma dampingBounds (i : 0 < n) :
    damping n ∈ Ico (0:ℝ) 1 ∧ 1-damping n ≤ 1/n ∧ (1-damping n)⁻¹ ≤ 2*n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast i
  have A : 0 < 1/(n:ℝ) := by positivity
  have B := exp_neg (1/(n:ℝ))
  have J := exp_lt_one_iff.mpr (neg_neg_of_pos A)
  refine ⟨⟨(exp_pos _).le,J⟩,by unfold damping; linarith [add_one_le_exp (-(1/(n:ℝ)))],?_⟩
  rw [damping,inv_le_iff_one_le_mul₀ (sub_pos.mpr J),B]
  have v := add_one_le_exp (1/(n:ℝ))
  have w : 1 ≤ n*exp (1/(n:ℝ))-n := by
    have k := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n)
    field_simp at k; nlinarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (one_le_exp A.le))]

-- The signed approximation error is nonnegative, so only an upper bound on k times the coefficient is needed.
lemma polynomialComparison (h : Abel s L) (c : 0 < C) (b : ∀ k : ℕ, k*s k ≤ C)
    (p : 0 < δ) (q : δ ≤ 1/2) (d : σ = 1 ∨ σ = -1) :
    ∀ᶠ n in atTop, σ*(L-pref s n) ≤ δ+10*C*δ := by
  classical
  obtain ⟨Q,H,W⟩ := cutoffPolynomial p q d
  obtain ⟨F,U,V⟩ := abelPolynomial h Q
  rw [H,one_mul] at U
  have T : Tendsto damping atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_nhds_zero_nhds_one.comp (show Lim (fun n : ℕ => -(1/(n:ℝ))) 0 by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg),
      (eventually_gt_atTop 0).mono fun _ i => (dampingBounds i).1.2⟩
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp (U.comp T) _ p,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds p)] with n i j k
  rw [Real.dist_eq,Function.comp_apply,abs_lt] at j
  obtain ⟨I,A,B⟩ := dampingBounds i
  suffices σ*(F (damping n)-pref s n) ≤ 10*C*δ by
    rcases d with rfl|rfl <;> linarith [j.1,j.2]
  let r := damping n
  have R := hasSum_geometric_of_lt_one I.1 I.2
  have nn : 0 < (n:ℝ) := by positivity
  have L₁ (l : ℕ) : σ*(s l*(r^l*Q.eval (r^l))-s l*cutoff n l) ≤
      (2*δ*C/n)*r^l+(if window δ n l then 2*C/n else 0) := by
    have D := W n i l
    by_cases z : l = 0
    · subst l
      simp only [pow_zero,H,cutoff,if_pos i,mul_one,sub_self,mul_zero]
      split <;> positivity
    have ll : 0 < (l:ℝ) := by positivity
    have v : s l ≤ C/l := by rw [le_div_iff₀ ll,mul_comm]; exact b l
    rw [show σ*(s l*(r^l*Q.eval (r^l))-s l*cutoff n l) = σ*(r^l*Q.eval (r^l)-cutoff n l)*s l by ring]
    apply (mul_le_mul_of_nonneg_left v D.1).trans
    apply (mul_le_mul_of_nonneg_right D.2 (by positivity : 0 ≤ C/l)).trans
    rw [add_mul]
    apply add_le_add
    · have G := (exercise_7_3_15_1 I.1 l).trans (mul_le_mul_of_nonneg_left A ll.le)
      calc
        _ ≤ 2*δ*r^l*((l:ℝ)*(1/n))*(C/l) := by
          have R₀ : 0 ≤ r := I.1
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left G (by positivity)) (by positivity)
        _ = _ := by field_simp
    split
    · rename_i m; rw [one_mul,div_le_div_iff₀ ll nn]
      exact (show C*n ≤ C*(2*l) from mul_le_mul_of_nonneg_left
        (by nlinarith [m.1,mul_le_mul_of_nonneg_right q nn.le]) c.le).trans_eq (by ring)
    simp
  apply le_of_tendsto (((V _ I).sub_const (pref s n)).const_mul σ)
  filter_upwards [eventually_ge_atTop n] with m M
  have E : pref s n = ∑ l ∈ Finset.range m, s l*cutoff n l := by
    simp only [cutoff,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    have K : (Finset.range m).filter (fun i => i < n) = Finset.range n := by
      ext l; simp; omega
    rw [K]; rfl
  rw [E,pref,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.sum_le_sum (s := Finset.range m) (fun l _ => L₁ l)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have G := (sum_le_hasSum (Finset.range m) (fun l _ => pow_nonneg I.1 l) R).trans B
  apply (add_le_add (mul_le_mul_of_nonneg_left G (by positivity : 0 ≤ 2*δ*C/n))
    (mul_le_mul_of_nonneg_right (windowSize p n m) (by positivity : 0 ≤ 2*C/n))).trans
  have Z := (div_lt_iff₀ nn).mp k
  field_simp; nlinarith [mul_lt_mul_of_pos_left Z c]

theorem theorem_7_3_40 (h : Abel s L) (c : 0 < C) (b : ∀ k : ℕ, k*s k ≤ C) : SumTo s L := by
  apply Metric.tendsto_nhds.mpr
  intro e p
  let t := min (1/2) (e/(2+20*C))
  have u : 0 < t := by unfold t; positivity
  have v : t ≤ 1/2 := min_le_left _ _
  have w : t+10*C*t < e := by
    have k := (le_div_iff₀ (by positivity : 0 < 2+20*C)).mp (min_le_right (1/2) (e/(2+20*C)))
    unfold t; linarith
  filter_upwards [polynomialComparison h c b u v (.inl rfl),polynomialComparison h c b u v (.inr rfl)] with n i j
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

abbrev HardyLittlewoodOneSided := @theorem_7_3_40

end
end Bridger.RealAnalysisConstructive.Chapter07
