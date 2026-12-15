import Bartle.RealAnalysis.Chapter10.Intervals

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology MeasureTheory
open scoped Classical ENNReal
variable {I : Region} {f g w : ℝ → ℝ} {a b A B : ℝ} {u : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

theorem p314_l21 {P : Panels} (p : Chain a b P) (h : ∀ x ∈ Icc a b, |f x-g x| ≤ A) :
    |S f P-S g P| ≤ A*(b-a) := by
  induction p with
  | @single a b t l i => rw [sOne,sOne,← sub_mul,abs_mul,abs_of_pos (sub_pos.mpr l)]; gcongr; exact h _ i
  | @join a b c P Q p q i j =>
    rw [sAppend,sAppend]; have A := i (fun t k => h t (Icc_subset_Icc_right (chainLt q).le k))
    have B := j (fun t k => h t (Icc_subset_Icc_left (chainLt p).le k))
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp A,abs_le.mp B])

theorem theorem_10_4_1 (p : a < b) (H : ∀ n, G (u n) a b) (T : TendstoUniformlyOn u f atTop (Icc a b)) :
    G f a b ∧ Tendsto (fun n => GI (u n) a b) atTop (𝓝 (GI f a b)) := by
  have W (e : ℝ) (i : 0 < e) : ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |f x-u n x| ≤ e := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp T _ i] with n m t j; simpa [Real.dist_eq] using (m _ j).le
  have Y : G f a b := by
    apply (theorem_10_1_7 p).mpr; intro e i
    let d := e/(2*(b-a)); have q := sub_pos.mpr p
    obtain ⟨n,r⟩ := (W d (by unfold d; positivity)).exists
    refine ⟨_,_,_,_,((H n).val p.le).sub (constG d a b),((H n).val p.le).add (constG d a b),
      fun x j => by constructor <;> linarith [abs_le.mp (r x j)],?_⟩
    have K : d*(2*(b-a)) = e := div_mul_cancel₀ _ (by positivity); linarith
  refine ⟨Y,Metric.tendsto_nhds.mpr fun e i => ?_⟩
  have q := sub_pos.mpr p; let d := e/(2*(b-a))
  filter_upwards [W d (by unfold d; positivity)] with n r
  have A := ((Y.val p.le).sub ((H n).val p.le))
  have K := absBound p.le (show G (fun t => f t-u n t) a b from ⟨_,A⟩) ⟨_,constG d a b⟩ r
  rw [A.val p.le,(constG d a b).val p.le] at K; rw [Real.dist_eq,abs_sub_comm]
  have X : d*(2*(b-a)) = e := div_mul_cancel₀ _ (by positivity); linarith

def definition_10_4_2 (I : Region) (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ) := (∀ n, Value I (u n) (v n)) ∧
  ∀ e : ℝ, 0 < e → ∃ δ, (∀ t ∈ I.dom, 0 < δ t) ∧ ∀ᶠ z in I.ends,
    ∀ P, Chain z.1 z.2 P → Fine δ P → ∀ k, |S (u k) P-v k| < e

theorem p315_l12 {P : Panels} (h : ∀ x ∈ I.dom, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (p : Chain a b P) (d : Icc a b ⊆ I.dom) : Tendsto (fun n => S (u n) P) atTop (𝓝 (S f P)) := by
  induction p with
  | single l i => simpa only [sOne] using (h _ (d i)).mul_const _
  | join p q i j =>
    simpa only [sAppend] using (i ((Icc_subset_Icc_right (chainLt q).le).trans d)).add
      (j ((Icc_subset_Icc_left (chainLt p).le).trans d))

theorem theorem_10_4_3 (H : definition_10_4_2 I u v) (T : ∀ x ∈ I.dom, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    ∃ A, Value I f A ∧ Tendsto v atTop (𝓝 A) := by
  have C : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr; intro e p
    obtain ⟨δ,d,U⟩ := H.2 (e/4) (by positivity); obtain ⟨z,⟨l,s⟩,W⟩ := (I.inside.and U).exists
    obtain ⟨P,q,i⟩ := theorem_5_5_5 l (δ := δ) fun _ j => d _ (s j)
    obtain ⟨N,B⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (p315_l12 T q s) (e/4) (by positivity))
    refine ⟨N,fun m j n k => ?_⟩; have A := B m j; have D := B n k
    simp only [Real.dist_eq,abs_lt] at A D ⊢; constructor <;> linarith [abs_lt.mp (W _ q i m),abs_lt.mp (W _ q i n)]
  obtain ⟨A,V⟩ := cauchySeq_tendsto_of_complete C
  refine ⟨A,fun e p => ?_,V⟩; obtain ⟨δ,d,U⟩ := H.2 e p; refine ⟨δ,d,?_⟩
  filter_upwards [I.inside,U] with z i W P q j
  exact le_of_tendsto ((p315_l12 T q i.2).sub V).abs (Eventually.of_forall fun n => (W _ q j n).le)

def SequenceMono (u : ℕ → ℝ → ℝ) (D : Set ℝ) :=
  (∀ x ∈ D, Monotone (fun n => u n x)) ∨ (∀ x ∈ D, Antitone (fun n => u n x))
abbrev AlmostLimit (I : Region) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ x ∂vol I, Tendsto (fun n => u n x) atTop (𝓝 (f x))

theorem theorem_10_4_5 (H : ∀ n, Value I (u n) (v n)) (T : AlmostLimit I u f)
    (L : Value I g A) (U : Value I w B) (b : ∀ n, ∀ᵐ x ∂vol I, g x ≤ u n x ∧ u n x ≤ w x) :
    ∃ C, Value I f C ∧ Tendsto v atTop (𝓝 C) := by
  have D := (U.sub L).positive (by filter_upwards [b 0] with x i; exact sub_nonneg.mpr (i.1.trans i.2))
  have M n := ((H n).sub L).meas
  have P n : ∀ᵐ x ∂vol I, ‖u n x-g x‖ ≤ w x-g x := by
    filter_upwards [b n] with x i; rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr i.1)]; linarith [i.2]
  have R := T.mono fun x i => i.sub_const (g x)
  have V := tendsto_integral_of_dominated_convergence _ M D P R
  have J := D.mono' (aestronglyMeasurable_of_tendsto_ae _ M R) (by
    filter_upwards [R,ae_all_iff.mpr P] with x i j; exact le_of_tendsto i.norm (Eventually.of_forall j))
  refine ⟨_,by simpa using (regionInt J).add L,(V.add_const A).congr ?_⟩
  intro n; have Y := ((H n).sub L).unique (regionInt (D.mono' (M n) (P n)))
  simp only [Y.symm,sub_add_cancel]

theorem p316_l17 (H : ∀ n, Value I (u n) (v n)) (T : AlmostLimit I u f) (L : Absolute I g) (U : Absolute I w)
    (b : ∀ n, ∀ᵐ x ∂vol I, g x ≤ u n x ∧ u n x ≤ w x) :
    (∀ n, Absolute I (u n)) ∧ Absolute I f ∧ Tendsto (fun n => ∫ x, |u n x-f x| ∂vol I) atTop (𝓝 0) := by
  have D := (absoluteIff.mp U).sub (absoluteIff.mp L)
  have P n := ((H n).sub L.1.choose_spec).positive ((b n).mono fun _ i => sub_nonneg.mpr i.1)
  have Q := (ae_all_iff.mpr b).and T
  have V : ∀ᵐ x ∂vol I, g x ≤ f x ∧ f x ≤ w x := Q.mono fun x i =>
    ⟨ge_of_tendsto i.2 (Eventually.of_forall fun n => (i.1 n).1),le_of_tendsto i.2 (Eventually.of_forall fun n => (i.1 n).2)⟩
  obtain ⟨_,K,_⟩ := theorem_10_4_5 H T L.1.choose_spec U.1.choose_spec b
  have N := (K.sub L.1.choose_spec).positive (V.mono fun _ i => sub_nonneg.mpr i.1)
  refine ⟨fun n => absoluteIff.mpr (by simpa [← Pi.sub_def,sub_add_cancel] using (P n).add (absoluteIff.mp L)),
    absoluteIff.mpr (by simpa [← Pi.sub_def,sub_add_cancel] using N.add (absoluteIff.mp L)),?_⟩
  have Z := tendsto_integral_of_dominated_convergence (fun x => w x-g x)
    (fun n => continuous_abs.comp_aestronglyMeasurable ((H n).meas.sub K.meas)) D (by
      intro n; filter_upwards [V,b n] with x i j; rw [Real.norm_eq_abs,abs_abs]; exact abs_le.mpr (by simp only [Pi.sub_apply]; constructor <;> linarith [i.1,i.2,j.1,j.2]))
    (T.mono fun x i => show Tendsto (fun n => |u n x-f x|) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) x)) by simpa using (i.sub_const (f x)).abs)
  simpa using Z

theorem p316_l21 (L : Absolute I g) (U : Absolute I w) (b : ∀ n, ∀ᵐ x ∂vol I, g x ≤ u n x ∧ u n x ≤ w x) :
    Absolute I (fun x => max |g x| |w x|) ∧ ∀ n, ∀ᵐ x ∂vol I, |u n x| ≤ max |g x| |w x| := by
  refine ⟨absoluteIff.mpr ((absoluteIff.mp L).abs.sup (absoluteIff.mp U).abs),fun n => ?_⟩
  filter_upwards [b n] with x i; exact abs_le.mpr (by constructor <;> linarith [le_max_left |g x| |w x|,le_max_right |g x| |w x|,le_abs_self (w x),neg_le_abs (g x)])

theorem monoUp (H : ∀ n, Value I (u n) (v n)) (m : ∀ x ∈ I.dom, Monotone (fun n => u n x))
    (T : AlmostLimit I u f) : (ExistsG I f ↔ ∃ M, ∀ n, |v n| ≤ M) ∧
    (∀ C, Value I f C → Tendsto v atTop (𝓝 C)) := by
  have B n := (ae_restrict_mem (μ := volume) I.measurable).mono fun x i => m x i (Nat.zero_le n)
  have U n : ∀ᵐ x ∂vol I, u 0 x ≤ u n x ∧ u n x ≤ f x := by
    filter_upwards [T,ae_restrict_mem I.measurable,B n] with x j i k
    exact ⟨k,ge_of_tendsto j ((eventually_ge_atTop n).mono fun _ p => m _ i p)⟩
  have V (C) (k : Value I f C) : Tendsto v atTop (𝓝 C) := by
    obtain ⟨_,a,t⟩ := theorem_10_4_5 H T (H 0) k U; rwa [← a.unique k]
  refine ⟨⟨fun ⟨_,k⟩ => ?_,?_⟩,V⟩
  · obtain ⟨M,W⟩ := (V _ k).bddAbove_range
    refine ⟨max |v 0| |M|,fun n => ?_⟩
    have R := ((H n).sub (H 0)).positive ((B n).mono fun _ i => sub_nonneg.mpr i)
    have S := integral_nonneg_of_ae (μ := vol I) ((B n).mono fun _ i => sub_nonneg.mpr i)
    rw [← ((H n).sub (H 0)).unique (regionInt R)] at S
    exact abs_le.mpr (by constructor <;> linarith [neg_le_abs (v 0),le_abs_self M,W (mem_range_self n),le_max_left |v 0| |M|,le_max_right |v 0| |M|])
  rintro ⟨M,Q⟩
  have P n := ((H n).sub (H 0)).positive ((B n).mono fun _ i => sub_nonneg.mpr i)
  have R : Integrable (fun x => f x-u 0 x) (vol I) := by
    apply integrable_of_tendsto (G := fun n t => u n t-u 0 t) (T.mono fun x j => j.sub_const _) (fun n => (P n).1)
    apply ne_of_lt; refine lt_of_le_of_lt ?_ (show ENNReal.ofReal (M-v 0) < ∞ from ENNReal.ofReal_lt_top)
    apply liminf_le_of_le (by isBoundedDefault); intro y hy
    obtain ⟨n,i⟩ := hy.exists
    apply i.trans
    rw [← ofReal_integral_norm_eq_lintegral_enorm (P n),integral_congr_ae (f := fun t => ‖u n t-u 0 t‖)
      (g := fun t => u n t-u 0 t) ((B n).mono fun t k => by simp [abs_of_nonneg (sub_nonneg.mpr k)])]
    exact ENNReal.ofReal_le_ofReal (by rw [← ((H n).sub (H 0)).unique (regionInt (P n))]; linarith [le_abs_self (v n),Q n])
  exact ⟨_,by simpa using (regionInt R).add (H 0)⟩

theorem theorem_10_4_4 (H : ∀ n, Value I (u n) (v n)) (m : SequenceMono u I.dom)
    (T : AlmostLimit I u f) : (ExistsG I f ↔ ∃ M, ∀ n, |v n| ≤ M) ∧
    (∀ C, Value I f C → Tendsto v atTop (𝓝 C)) := by
  rcases m with m|m
  · exact monoUp H m T
  have R := monoUp (u := fun n x => -u n x) (v := fun n => -v n) (f := fun x => -f x)
    (fun n => by simpa using (H n).scale (-1)) (fun x i => (m x i).neg) (T.mono fun _ h => h.neg)
  refine ⟨?_,fun C k => by simpa using (R.2 (-C) (by simpa using k.scale (-1))).neg⟩
  rw [show ExistsG I f ↔ ExistsG I (fun t => -f t) from
    ⟨fun ⟨A,k⟩ => ⟨-A,by simpa using k.scale (-1)⟩,fun ⟨A,k⟩ => ⟨-A,by simpa using k.scale (-1)⟩⟩,R.1]; simp

abbrev GaugeUniformConvergence := @theorem_10_4_1
abbrev UniformTaggedSumError := @p314_l21
abbrev EquiGaugeIntegrability := @definition_10_4_2
abbrev EquiGaugeLimit := @theorem_10_4_3
abbrev PointwiseFixedTaggedSum := @p315_l12
abbrev CommonSequenceDirection := @SequenceMono
abbrev GaugeMonotoneConvergence := @theorem_10_4_4
abbrev GaugeDominatedConvergence := @theorem_10_4_5
abbrev DominatedMeanLimit := @p316_l17
abbrev AbsoluteSymmetricEnvelope := @p316_l21

end
end Bartle.RealAnalysis.Chapter10
