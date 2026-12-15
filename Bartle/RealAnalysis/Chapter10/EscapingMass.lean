import Bartle.RealAnalysis.Chapter10.Fractions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical

def broad (n : ℕ) := stopAt (index n) (fun _ => 1/index n)
def envelope (x : ℝ) := ⨆ n, broad n x

theorem broadBound (x : ℝ) (n : ℕ) : 0 ≤ broad n x ∧ broad n x ≤ 1/index n := by
  have := indexPos n; unfold broad stopAt; simp only [indicator]; split <;> constructor <;> first | positivity | exact le_rfl

theorem example_10_4_6_a : TendstoUniformlyOn broad (fun _ => 0) atTop (Ici 0) ∧
    (∀ n, HasRay (broad n) 0 1) ∧ HasRay (fun _ => 0) 0 0 ∧
    ¬ ∃ g, Ray g 0 ∧ ∀ n, ∀ᵐ x ∂vol (upperRay 0), broad n x ≤ g x := by
  have T : TendstoUniformlyOn broad (fun _ => 0) atTop (Ici 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr; intro e i
    filter_upwards [indexInv.eventually (gt_mem_nhds i)] with n k x _
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (broadBound x n).1]; exact (broadBound x n).2.trans_lt k
  have A (n : ℕ) : HasRay (broad n) 0 1 := by
    have W := stopped (indexPos n) (f := fun _ => 1/index n) continuousOn_const
    simpa [broad,(constG _ _ _).val (indexPos n).le,(indexPos n).ne'] using W
  have Z : HasRay (fun _ => 0) 0 0 := by simpa using (A 0).scale 0
  refine ⟨T,A,Z,?_⟩; rintro ⟨g,⟨B,U⟩,H⟩
  obtain ⟨_,K,W⟩ := theorem_10_4_5 (I := upperRay 0) (f := fun _ => 0) (u := broad) (v := fun _ => 1)
    (fun n => positiveValue.mpr (A n)) ((ae_restrict_mem measurableSet_Ici).mono fun _ j => T.tendsto_at j)
    (positiveValue.mpr Z) (positiveValue.mpr U) (fun n => (H n).mono fun _ j => ⟨(broadBound _ _).1,j⟩)
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds W).trans (K.unique (positiveValue.mpr Z)))

theorem hint_10_4_7 (n : ℕ) {x : ℝ} (i : x ∈ Ioc (n:ℝ) (index n)) : envelope x = 1/index n := by
  have h : 0 < x := (Nat.cast_nonneg n).trans_lt i.1
  have q : broad n x = 1/index n := indicator_of_mem (show x ∈ Icc 0 (index n) from ⟨h.le,i.2⟩) (fun _ => 1/index n)
  apply le_antisymm
  · apply ciSup_le; intro k; rcases le_or_gt n k with j|j
    · exact (broadBound x k).2.trans (one_div_le_one_div_of_le (indexPos n) (by unfold index; gcongr))
    have w : index k < x := lt_of_le_of_lt (by unfold index; exact_mod_cast j) i.1
    rw [broad,stopAt,indicator_of_notMem (fun m => w.not_ge m.2)]; exact (one_div_pos.mpr (indexPos _)).le
  rw [← q]; exact le_ciSup (show BddAbove (range fun n => broad n x) from
    ⟨1,by rintro _ ⟨m,rfl⟩; exact (broadBound _ m).2.trans (one_div_le_one_div_of_le zero_lt_one (indexOne m) |>.trans_eq (by norm_num))⟩) n

theorem exercise_10_4_7 : envelope 0 = 1 ∧ (∀ n : ℕ, HasG envelope 0 n (∑ k ∈ Finset.range n, 1/index k)) ∧ ¬ Ray envelope 0 := by
  have Z : envelope 0 = 1 := by
    have B (n : ℕ) : broad n 0 ≤ 1 := (broadBound _ _).2.trans (one_div_le_one_div_of_le zero_lt_one (indexOne n) |>.trans_eq (by norm_num))
    exact le_antisymm (ciSup_le B) (le_trans (by norm_num [broad,stopAt,index]) (le_ciSup (f := fun n => broad n 0)
      ⟨1,by rintro _ ⟨n,rfl⟩; exact B n⟩ 0))
  have A (n : ℕ) : HasG envelope (n:ℝ) (index n) (1/index n) := by
    have P : (n:ℝ) < index n := by simp [index]
    have H := countableG (countable_singleton (n:ℝ)) P (f := fun x => envelope x-1/index n)
      (fun x i j => sub_eq_zero.mpr (hint_10_4_7 n ⟨lt_of_le_of_ne i.1 (Ne.symm j),i.2⟩))
    simpa [index] using H.add (constG (1/index n) n (index n))
  have S (n : ℕ) : HasG envelope 0 n (∑ k ∈ Finset.range n, 1/index k) := by
    induction n with
    | zero => simp; exact selfG _ _
    | succ n ih => rw [Finset.sum_range_succ,Nat.cast_succ]; exact HasG.join (Nat.cast_nonneg n) (by simp [index]) ih (A n)
  refine ⟨Z,S,?_⟩; rintro ⟨L,K⟩
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop L
    (((theorem_10_3_2.mp K).2.comp tendsto_natCast_atTop_atTop).congr fun n => (S n).val (Nat.cast_nonneg _))

def expApprox (a : ℝ) (n : ℕ) (x : ℝ) := (1+x/index n)^(n+1)*exp (-a*x)

theorem eulerRise (x : ℝ) (h : 0 ≤ x) : Monotone fun n => (1+x/index n)^(n+1) := by
  apply monotone_nat_of_le_succ; intro n
  let k := index n; have p : 0 < k := indexPos _; have l : 1 ≤ k := indexOne _
  have Q : -2 ≤ -(x/((k+1)*(k+x))) := by field_simp; nlinarith
  have E : 1+x/(k+1) = (1+x/k)*(1+ -(x/((k+1)*(k+x)))) := by field_simp; ring
  rw [show index (n+1) = k+1 by simp [index,k],pow_succ _ (n+1),show (1+x/(k+1))^(n+1) =
    (1+x/k)^(n+1)*(1+ -(x/((k+1)*(k+x))))^(n+1) by rw [E,mul_pow],mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (one_add_mul_le_pow Q (n+1)) (by positivity))
  rw [show ((n+1:ℕ):ℝ)=k by simp [k,index]]; field_simp; nlinarith [sq_nonneg x]

theorem example_10_4_6_c {a : ℝ} (p : 1 < a) :
    (∀ x ≥ 0, Monotone fun n => stopAt (index n) (expApprox a n) x) ∧
    (∀ x ≥ 0, Tendsto (fun n => stopAt (index n) (expApprox a n) x) atTop (𝓝 (exp ((1-a)*x)))) ∧
    RayLeb (fun x => exp ((1-a)*x)) 0 ∧ Tendsto (fun n => GI (expApprox a n) 0 (index n)) atTop (𝓝 (1/(a-1))) := by
  let v n := stopAt (index n) (expApprox a n)
  have M (x : ℝ) (i : 0 ≤ x) : Monotone fun n => v n x := by
    intro n m j; have K : index n ≤ index m := by unfold index; gcongr
    have := indexPos m; dsimp only; unfold v stopAt expApprox; by_cases l : x ≤ index n
    · rw [indicator_of_mem (show x ∈ Icc 0 (index n) from ⟨i,l⟩),indicator_of_mem (show x ∈ Icc 0 (index m) from ⟨i,l.trans K⟩)]; exact mul_le_mul_of_nonneg_right (eulerRise x i j) (exp_pos _).le
    rw [indicator_of_notMem (show x ∉ Icc 0 (index n) from fun q => l q.2)]; exact indicator_nonneg (fun y k => by have := k.1; positivity) _
  have T (x : ℝ) (i : 0 ≤ x) : Tendsto (fun n => v n x) atTop (𝓝 (exp ((1-a)*x))) := by
    rw [show (1-a)*x = x+ -a*x by ring,exp_add]
    apply (((tendsto_one_add_div_pow_exp x).comp (tendsto_add_atTop_nat 1)).mul_const _).congr'
    filter_upwards [indexTop.eventually (eventually_ge_atTop x)] with n j; simp [v,stopAt,i,j,expApprox,index] at *
  have A := exercise_10_3_9_a (sub_pos.mpr p); rw [neg_sub] at A
  have H (n : ℕ) := stopped (indexPos n) (f := expApprox a n) (by unfold expApprox; fun_prop)
  exact ⟨M,T,A.1,(theorem_10_4_4 (I := upperRay 0) (u := v) (f := fun x => exp ((1-a)*x))
    (fun n => positiveValue.mpr (H n)) (.inl M) ((ae_restrict_mem measurableSet_Ici).mono T)).2 _ (positiveValue.mpr A.2)⟩

theorem exercise_10_4_5 :
    let u : ℕ → ℝ → ℝ := fun n x => index n*elementary (Icc (1/index n) (2/index n)) x
    (∀ x ∈ Icc (0:ℝ) 2, Tendsto (fun n => u n x) atTop (𝓝 0)) ∧ ∀ n, HasG (u n) 0 2 1 := by
  intro u; constructor
  · intro x i; apply tendsto_const_nhds.congr'
    rcases i.1.eq_or_lt with rfl|j
    · filter_upwards with n; have W := one_div_pos.mpr (indexPos n); simp [u,elementary,(indexPos n).not_ge]
    have K : Tendsto (fun n => 2/index n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop indexTop
    filter_upwards [K.eventually (gt_mem_nhds j)] with n h; simp [u,elementary,h.not_ge]
  intro n; have h := indexPos n
  have A := theorem_10_1_3 (by norm_num : (0:ℝ)<2) (lemma_7_2_4 (one_div_pos.mpr h).le
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) h.le) (div_le_self (by norm_num) (indexOne n)) Ioo_subset_Icc_self Subset.rfl)
  convert A.scale (index n) using 1; field_simp; ring

abbrev UniformMassEscapes := @example_10_4_6_a
abbrev TruncatedEulerLimit := @example_10_4_6_c
abbrev NonnegativeEulerPowers := @eulerRise
abbrev RetreatingUnitMass := @exercise_10_4_5
abbrev HarmonicEnvelopeDiverges := @exercise_10_4_7
abbrev HarmonicEnvelopeSteps := @hint_10_4_7

end
end Bartle.RealAnalysis.Chapter10
