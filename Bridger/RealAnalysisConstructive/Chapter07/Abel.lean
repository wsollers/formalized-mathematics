import Bridger.RealAnalysisConstructive.Chapter07.PowerAlgebra

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04 Chapter05 Chapter06
variable {s t : SeqR} {u : FS} {f : ℝ → ℝ} {S : Set ℝ} {a b x y R L M : ℝ}

theorem lemma_7_3_34_counterexample :
    let s : SeqR := fun n => if n = 0 then 1 else if n = 1 then -1 else 0
    (∀ n, pref s (n+1) ∈ Icc 0 1) ∧ s 1*1 < 0 := by
  intro s
  refine ⟨fun n => ?_,by norm_num [s]⟩
  cases n with
  | zero => simp [pref,s]
  | succ n =>
    have H (k : ℕ) : pref s (k+2) = 0 := by
      induction k with
      | zero => norm_num [pref,s,Finset.sum_range_succ]
      | succ k ih => rw [Chapter03.step,ih]; simp [s]
    rw [H]; simp

theorem lemma_7_3_34_corrected {k n : ℕ} (i : k ≤ n) (d : Antitone t) (p : ∀ j, 0 ≤ t j)
    (h : ∀ j ∈ Finset.Icc k n, (∑ l ∈ Finset.Ico k (j+1), s l) ∈ Icc a b) :
    (∑ j ∈ Finset.Ico k (n+1), s j*t j) ∈ Icc (a*t k) (b*t k) := by
  let A := fun m => ∑ j ∈ Finset.Ico k (m+1), s j
  let B := fun m => ∑ j ∈ Finset.Ico k (m+1), s j*t j
  have w (m : ℕ) (l : k ≤ m) (r : m ≤ n) :
      B m-A m*t m ∈ Icc (a*(t k-t m)) (b*(t k-t m)) := by
    induction m,l using Nat.le_induction with
    | base => simp [B,A]
    | succ m l ih =>
      have z := ih (by omega)
      have J := h m (Finset.mem_Icc.mpr ⟨l,by omega⟩)
      have v : B (m+1)-A (m+1)*t (m+1) = B m-A m*t m+A m*(t m-t (m+1)) := by
        unfold A B; rw [Finset.sum_Ico_succ_top (by omega : k ≤ m+1),
          Finset.sum_Ico_succ_top (by omega : k ≤ m+1)]; ring
      rw [v]; have P := sub_nonneg.mpr (d (Nat.le_succ m))
      change A m ∈ Icc a b at J
      constructor <;> nlinarith [z.1,z.2,mul_le_mul_of_nonneg_right J.1 P,mul_le_mul_of_nonneg_right J.2 P]
  have z := w n i le_rfl
  have j : A n ∈ Icc a b := h _ (Finset.mem_Icc.mpr ⟨i,le_rfl⟩)
  change B n ∈ _
  constructor <;> nlinarith [z.1,z.2,mul_le_mul_of_nonneg_right j.1 (p n),
    mul_le_mul_of_nonneg_right j.2 (p n)]

theorem exercise_7_3_13 (h : Conv s) (b : 0 < M) (p : ∀ n x, x ∈ S → u n x ∈ Icc 0 M)
    (d : ∀ x ∈ S, Antitone (fun n => u n x)) : US (fun n x => s n*u n x) S := by
  apply proposition_7_3_2_2.mpr
  intro e q
  let r := e/2/M
  have l : 0 < r := by unfold r; positivity
  obtain ⟨N,w⟩ := (proposition_7_3_2_1 (u := fun n _ => s n) (S := univ)).mp (fun _ _ => h) 0 trivial r l
  refine ⟨N,fun k j n i x m => ?_⟩
  have A := lemma_7_3_34_corrected (s := s) i (d x m) (fun n => (p n x m).1)
    (a := -r) (b := r) (fun a z => abs_le.mp (w k j a (Finset.mem_Icc.mp z).1).le)
  have D := mul_le_mul_of_nonneg_left (p k x m).2 l.le
  rw [show r*M = e/2 by unfold r; field_simp] at D
  rw [abs_lt]; constructor <;> nlinarith [A.1,A.2]

theorem exercise_7_3_8_hint (i : x ∈ Icc (0:ℝ) 1) :
    (∀ n : ℕ, x^n ∈ Icc (0:ℝ) 1) ∧ Antitone (fun n : ℕ => x^n) :=
  ⟨fun n => ⟨pow_nonneg i.1 _,pow_le_one₀ i.1 i.2⟩,fun _ _ j => pow_le_pow_of_le_one i.1 i.2 j⟩

theorem theorem_7_3_35 (h : SumTo s L) : ∃ f, U (sums (term s)) f (Icc 0 1) ∧
    UC f (Icc 0 1) ∧ f 1 = L ∧ Tendsto f (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨f,t⟩ := exercise_7_3_13 (u := fun n x => x^n) ⟨L,h⟩ one_pos
    (fun n _ i => (exercise_7_3_8_hint i).1 n) (fun _ i => (exercise_7_3_8_hint i).2)
  have c := theorem_7_1_13 t (fun n => compactUC (by unfold sums pref; fun_prop))
  have w : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have v : f 1 = L := tendsto_nhds_unique (point t 1 w) (by simpa [sums] using h)
  refine ⟨f,t,c,v,?_⟩
  rw [← v]
  exact (ucCont c 1 w).tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset
    (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self))

abbrev exercise_7_3_8 := @theorem_7_3_35

theorem exercise_7_3_9_hint (s : SeqR) (p : R ≠ 0) (x : ℝ) :
    terms (terms s R) (x/R) = terms s x := by
  ext n; unfold terms term; rw [div_pow]; field_simp

lemma rayU (h : Conv (terms s R)) : US (term s) (uIcc 0 R) := by
  apply proposition_7_3_2_2.mpr
  obtain ⟨_,l⟩ := h
  obtain ⟨_,u,_⟩ := theorem_7_3_35 l
  intro e p
  by_cases z : R = 0
  · subst R; refine ⟨1,fun m j n _ x i => ?_⟩
    simp at i; subst x
    rw [Finset.sum_eq_zero (fun k t => by
      have := (Finset.mem_Ico.mp t).1; simp [term,show k ≠ 0 by omega]),abs_zero]; exact p
  obtain ⟨N,t⟩ := proposition_7_3_2_2.mp ⟨_,u⟩ e p
  refine ⟨N,fun m j n k x i => ?_⟩
  have a : x/R ∈ Icc (0:ℝ) 1 := by
    rcases lt_or_gt_of_ne z with q|q
    · rw [uIcc_of_ge q.le] at i
      exact ⟨div_nonneg_of_nonpos i.2 q.le,(div_le_one_of_neg q).mpr i.1⟩
    rw [uIcc_of_le q.le] at i; exact ⟨div_nonneg i.1 q.le,(div_le_one q).mpr i.2⟩
  exact (show |∑ l ∈ Finset.Ico m (n+1), terms s x l| < e by
    rw [← exercise_7_3_9_hint s z x]; exact t m j n k _ a)

lemma joinRays (l : Conv (terms s a)) (r : Conv (terms s b)) : US (term s) (Icc a b) := by
  apply proposition_7_3_2_2.mpr
  intro e p
  obtain ⟨N,k⟩ := proposition_7_3_2_2.mp (rayU l) e p
  obtain ⟨M,t⟩ := proposition_7_3_2_2.mp (rayU r) e p
  refine ⟨max N M,fun m j n i x d => ?_⟩
  rcases le_total x 0 with w|w
  · exact k m (le_of_max_le_left j) n i x ⟨min_le_of_right_le d.1,le_max_of_le_left w⟩
  exact t m (le_of_max_le_right j) n i x ⟨min_le_of_left_le w,le_max_of_le_right d.2⟩

theorem corollary_7_3_36 (h : Conv (terms s R)) (p : 0 ≤ a) (q : a < R) :
    US (term s) (Icc (-a) R) :=
  joinRays (diskAt h (by rw [abs_neg,abs_of_nonneg p,abs_of_pos (p.trans_lt q)]; exact q)).1 h

abbrev exercise_7_3_9 := @corollary_7_3_36

theorem corollary_7_3_31 (h : Rep s f (Icc a b)) (i : x ∈ Icc a b) (j : y ∈ Icc a b) :
    SumTo (fun k => area (term s k) x y) (area f x y) ∧
    SumTo (fun k => s k/(k+1:ℝ)*(y^(k+1)-x^(k+1))) (area f x y) := by
  have o := i.1.trans i.2
  have u := identify (joinRays ⟨_,h a (left_mem_Icc.mpr o)⟩ ⟨_,h b (right_mem_Icc.mpr o)⟩) h
  have d := fun n => prefixUD (fun k => integralTerm s k a b) n
  have E (k) : area (term s k) x y = s k/(k+1:ℝ)*(y^(k+1)-x^(k+1)) := by
    rw [corollary_6_3_6 ordConnected_Icc (integralTerm s k a b) i j,integrated,integrated,mul_sub]
  have t := proposition_7_2_1_1 (fun n => proposition_6_1_11 (d n)) u i j
  have v : SumTo (fun k => s k/(k+1:ℝ)*(y^(k+1)-x^(k+1))) (area f x y) := by
    apply t.congr; intro n
    rw [corollary_6_3_6 ordConnected_Icc (d n) i j]
    simp [sums,pref,integrated,mul_sub,Finset.sum_sub_distrib]
  exact ⟨by simpa only [E] using v,v⟩

def definition_7_3_38 (s : SeqR) (L : ℝ) :=
  ∃ f, Rep s f (Ico 0 1) ∧ Tendsto f (𝓝[<] 1) (𝓝 L)
abbrev Abel := definition_7_3_38

theorem p267_l27 (h : SumTo s L) : Abel s L := by
  obtain ⟨f,u,_,_,t⟩ := theorem_7_3_35 h
  exact ⟨f,fun x i => point u x (Ico_subset_Icc_self i),t⟩

theorem exercise_7_3_14 : ¬Conv (fun n => (-1)^n) ∧ Abel (fun n => (-1)^n) (1/2) := by
  refine ⟨p130_l36.2.1,fun x => pole (-x),fun x i =>
    example_7_3_15.2.1 x ⟨by linarith [i.1],i.2⟩,?_⟩
  have c : ContinuousAt (fun x => pole (-x)) 1 := by unfold pole; fun_prop (disch := norm_num)
  simpa [pole,show (1:ℝ)- -1 = 2 by norm_num] using (c.continuousWithinAt (s := Iio 1)).tendsto

theorem exercise_7_3_10_hint (h : SumTo s L) (k : SumTo t M) (i : x ∈ Ico (0:ℝ) 1) :
    Absolute (terms s x) ∧ Absolute (terms t x) ∧
    terms (cauchyProduct s t) x = cauchyProduct (terms s x) (terms t x) := by
  have l : |x| < |(1:ℝ)| := by rw [abs_of_nonneg i.1,abs_one]; exact i.2
  exact ⟨(diskAt (s := s) ⟨L,by rw [show terms s 1 = s by funext n; simp [terms,term]]; exact h⟩ l).2,
    (diskAt (s := t) ⟨M,by rw [show terms t 1 = t by funext n; simp [terms,term]]; exact k⟩ l).2,p263_l23 _ _ _⟩

theorem exercise_7_3_10 (h : SumTo s L) (k : SumTo t M) (c : Conv (cauchyProduct s t)) :
    SumTo (cauchyProduct s t) (L*M) := by
  obtain ⟨z,w⟩ := c
  obtain ⟨F,A,l⟩ := p267_l27 h
  obtain ⟨G,B,r⟩ := p267_l27 k
  obtain ⟨H,C,d⟩ := p267_l27 w
  have u : Tendsto H (𝓝[<] 1) (𝓝 (L*M)) := by
    apply (l.mul r).congr'
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x i
    obtain ⟨a,b,v⟩ := exercise_7_3_10_hint h k i
    exact tendsto_nhds_unique (p153_l30 a b (A x i) (B x i)).2
      (by rw [← v]; exact C x i)
  rwa [← tendsto_nhds_unique d u]

abbrev AbelShiftObstruction := @lemma_7_3_34_counterexample
abbrev AbelBlockBounds := @lemma_7_3_34_corrected
abbrev GeneralAbelWeights := @exercise_7_3_13
abbrev AbelPowersHint := @exercise_7_3_8_hint
abbrev AbelSummation := @theorem_7_3_35
abbrev AbelExercise := @exercise_7_3_8
abbrev AbelScalingHint := @exercise_7_3_9_hint
abbrev AbelEndpoint := @corollary_7_3_36
abbrev AbelEndpointExercise := @exercise_7_3_9
abbrev ClosedPowerIntegral := @corollary_7_3_31
abbrev AbelSummable := @definition_7_3_38
abbrev OrdinaryToAbel := @p267_l27
abbrev GrandiAbel := @exercise_7_3_14
abbrev AbelProductHint := @exercise_7_3_10_hint
abbrev ConditionalProduct := @exercise_7_3_10

end
end Bridger.RealAnalysisConstructive.Chapter07
