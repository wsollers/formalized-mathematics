import Bartle.RealAnalysis.Chapter10.Absolute
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b : ℝ} {f g h : ℝ → ℝ} {u : ℕ → ℝ → ℝ}

abbrev definition_10_2_9_a := mass
abbrev definition_10_2_9_b := gap

theorem theorem_10_2_10_i (l : a ≤ b) (H : Leb f a b) : 0 ≤ mass f a b :=
  H.2.pos l fun _ _ => abs_nonneg _
theorem theorem_10_2_10_ii (l : a ≤ b) (z : ∀ x ∈ Icc a b, f x = 0) : mass f a b = 0 := by
  simpa using ((constG 0 a b).congr (g := fun t => |f t|) (fun t i => by simp [z t i])).val l
theorem theorem_10_2_10_iii (l : a ≤ b) (H : Leb f a b) (c : ℝ) : mass (fun x => c*f x) a b = |c| * mass f a b := by
  simpa [mass,abs_mul] using ((H.2.val l).scale |c|).val l
theorem theorem_10_2_10_iv (l : a < b) (H : Leb f a b) (K : Leb g a b) :
    mass (fun t => f t+g t) a b ≤ mass f a b+mass g a b := (theorem_10_2_5 l H K 1).2.2.2

theorem theorem_10_2_11_j (l : a < b) (H : Leb f a b) (K : Leb g a b) : 0 ≤ gap f g a b :=
  theorem_10_2_10_i l.le (H.sub K l)
theorem theorem_10_2_11_jj (l : a ≤ b) (z : EqOn f g (Icc a b)) : gap f g a b = 0 :=
  theorem_10_2_10_ii l fun _ i => sub_eq_zero.mpr (z i)
theorem theorem_10_2_11_jjj (f g : ℝ → ℝ) (a b : ℝ) : gap f g a b = gap g f a b := by
  unfold gap mass; congr 1; funext; apply abs_sub_comm
theorem theorem_10_2_11_jv (l : a < b) (H : Leb f a b) (K : Leb g a b) (M : Leb h a b) :
    gap f h a b ≤ gap f g a b + gap g h a b := by
  simpa [gap,sub_add_sub_cancel] using theorem_10_2_10_iv l (H.sub K l) (K.sub M l)

theorem exercise_10_2_13 (l : a < b) (H : Leb f a b) (K : Leb g a b) (M : Leb h a b) :
    0 ≤ gap f g a b ∧ (EqOn f g (Icc a b) → gap f g a b = 0) ∧ gap f g a b = gap g f a b ∧
    gap f h a b ≤ gap f g a b+gap g h a b := ⟨theorem_10_2_11_j l H K,theorem_10_2_11_jj l.le,
      theorem_10_2_11_jjj ..,theorem_10_2_11_jv l H K M⟩

theorem zeroL (l : a < b) : Leb (fun _ => 0) a b := (p302_l35 l).mpr (integrable_zero ..)
theorem exercise_10_2_14 (l : a < b) : ∃ f, Leb f a b ∧ f a ≠ 0 ∧ mass f a b = 0 := by
  let F x := if x = a then (1:ℝ) else 0
  have Z : HasG F a b 0 := countableG (countable_singleton a) l (by simp [F])
  exact ⟨F,p302_l40 ⟨_,Z⟩ (fun x _ => by unfold F; split <;> norm_num),by simp [F],(Z.congr (by intro t _; by_cases h : t = a <;> simp [F,h])).val l.le⟩

theorem exercise_10_2_15 (l : a < b) (H : Leb f a b) (K : Leb g a b) :
    |mass f a b-mass g a b| ≤ gap f g a b ∧ |mass f a b-mass g a b| ≤ mass (fun x => f x+g x) a b := by
  have T {v} (h : Leb v a b) : |mass f a b-mass v a b| ≤ gap f v a b := by
    have A := theorem_10_2_11_jv l H h (zeroL l); have B := theorem_10_2_11_jv l h H (zeroL l)
    rw [theorem_10_2_11_jjj v f] at B; simp only [gap,sub_zero] at *; exact abs_le.mpr (by constructor <;> linarith)
  exact ⟨T K,by simpa [theorem_10_2_10_iii l.le K,gap,mass] using T (K.scale (-1))⟩

def InMean (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ N : ℕ, ∀ n ≥ N, gap (u n) f a b < ε
def MeanCauchy (u : ℕ → ℝ → ℝ) (a b : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ m ≥ N, ∀ n ≥ N, gap (u m) (u n) a b < ε

theorem exercise_10_2_16 (l : a < b) (H : ∀ n, Leb (u n) a b) (K : Leb f a b) (T : InMean u f a b) :
    MeanCauchy u a b := by
  intro e p; obtain ⟨N,h⟩ := T _ (half_pos p); refine ⟨N,fun m i n j => ?_⟩
  have A := theorem_10_2_11_jv l (H m) K (H n); rw [theorem_10_2_11_jjj f] at A
  linarith [h m i,h n j]

def rep (l : a < b) (h : Leb f a b) := ((p302_l35 l).mp h).toL1 f

theorem gapRep (l : a < b) (H : Leb f a b) (K : Leb g a b) :
    gap f g a b = dist (rep l H) (rep l K) := by
  have A := (p302_l35 l).mp H; have B := (p302_l35 l).mp K
  unfold gap mass rep
  rw [dist_eq_norm,← Integrable.toL1_sub f g A B,L1.norm_eq_integral_norm]
  change GI (fun x => |(f-g) x|) a b = _
  rw [(fromBochner l (A.sub B).abs).val l.le]
  exact integral_congr_ae (by filter_upwards [(A.sub B).coeFn_toL1] with x hx; change |(f-g) x| = ‖(A.sub B).toL1 (f-g) x‖; rw [hx,Real.norm_eq_abs])

theorem theorem_10_2_12 (l : a < b) (H : ∀ n, Leb (u n) a b) :
    (∃ f, Leb f a b ∧ InMean u f a b) ↔ MeanCauchy u a b := by
  refine ⟨fun ⟨_,K,T⟩ => exercise_10_2_16 l H K T,fun C => ?_⟩
  have Q : CauchySeq (fun n => rep l (H n)) := by
    apply Metric.cauchySeq_iff.mpr; intro e p; obtain ⟨N,h⟩ := C e p
    exact ⟨N,fun m i n j => by rw [← gapRep]; exact h m i n j⟩
  obtain ⟨v,V⟩ := cauchySeq_tendsto_of_complete Q
  have K := (p302_l35 l).mpr (L1.integrable_coeFn v)
  have E : rep l K = v := Integrable.toL1_coeFn _ _
  refine ⟨v,K,fun e p => ?_⟩; obtain ⟨N,h⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp V e p)
  exact ⟨N,fun n i => by rw [gapRep l (H n) K,E]; exact h n i⟩

def telescoped (u : ℕ → ℝ → ℝ) (x : ℝ) := if Summable (fun i => |u (i+1) x-u i x|) then
  u 0 x + ∑' i, (u (i+1) x-u i x) else 0

theorem p305_l15 (l : a < b) (H : ∀ n, Leb (u n) a b) (C : MeanCauchy u a b) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ n, gap (u (σ (n+1))) (u (σ n)) a b < 1/2^(n+1)) ∧
    Leb (telescoped (u ∘ σ)) a b ∧ InMean u (telescoped (u ∘ σ)) a b := by
  obtain ⟨f,K,T⟩ := (theorem_10_2_12 l H).mpr C
  have V : Tendsto (fun n => rep l (H n)) atTop (𝓝 (rep l K)) := by
    apply Metric.tendsto_nhds.mpr; intro e p; obtain ⟨N,h⟩ := T e p
    exact eventually_atTop.mpr ⟨N,fun n i => by rw [← gapRep]; exact h n i⟩
  obtain ⟨φ,m,Q⟩ := (tendstoInMeasure_of_tendsto_Lp V).exists_seq_tendsto_ae
  choose N B using fun n : ℕ => C _ (show (0:ℝ) < 1/2^(n+1) by positivity)
  let s : ℕ → ℕ := Nat.rec (N 0) (fun n i => max (i+1) (N (n+1)))
  have sm : StrictMono s := strictMono_nat_of_lt_succ (fun n => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..))
  let σ := φ ∘ s
  have d : StrictMono σ := m.comp sm
  have i (n) : N n ≤ σ n := by apply le_trans _ (m.id_le _); cases n; exact le_rfl; exact le_max_right ..
  have W (n) := B n _ ((i n).trans (d (Nat.lt_succ_self n)).le) _ (i n)
  let v n := rep l (H (σ (n+1)))-rep l (H (σ n))
  have S : Summable fun n => ‖v n‖ := (summable_geometric_two' 1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [← dist_eq_norm,← gapRep]; simpa [pow_succ,div_eq_mul_inv,mul_comm] using (W n).le
  have A := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl (fun n => Lp.aestronglyMeasurable (v n))
    (by simpa [Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr S)
  have D : telescoped (u ∘ σ) =ᵐ[localVol a b] f := by
    filter_upwards [A,Q,((p302_l35 l).mp K).coeFn_toL1,ae_all_iff.mpr fun n => ((p302_l35 l).mp (H n)).coeFn_toL1,
      ae_all_iff.mpr fun n => Lp.coeFn_sub (rep l (H (σ (n+1)))) (rep l (H (σ n)))] with x r q y z j
    have R : Summable (fun n => |u (σ (n+1)) x-u (σ n) x|) := r.congr fun n => by
      rw [show v n x = _ from j n]
      change |rep l (H (σ (n+1))) x - rep l (H (σ n)) x| = _
      rw [show rep l (H (σ (n+1))) x = _ from z _,show rep l (H (σ n)) x = _ from z _]
    have Y : Tendsto (fun n => u (σ n) x) atTop (𝓝 (f x)) := by
      have q' : Tendsto (fun i => rep l (H (φ i)) x) atTop (𝓝 (rep l K x)) := q
      rw [show rep l K x = f x from y] at q'
      exact (q'.comp sm.tendsto_atTop).congr (fun n => z (σ n))
    have A' : Summable (fun n => u (σ (n+1)) x-u (σ n) x) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs] using R
    have U := A'.tendsto_sum_tsum_nat
    change Tendsto (fun n => ∑ i ∈ Finset.range n, (u (σ (i+1)) x - u (σ i) x)) _ _ at U
    simp only [Finset.sum_range_sub (fun i => u (σ i) x)] at U
    simp [telescoped,R,tendsto_nhds_unique U (Y.sub_const (u (σ 0) x))]
  have I := (p302_l35 l).mpr (((p302_l35 l).mp K).congr D.symm)
  have E : rep l I = rep l K := Lp.ext (((p302_l35 l).mp I).coeFn_toL1.trans (D.trans ((p302_l35 l).mp K).coeFn_toL1.symm))
  refine ⟨σ,d,W,I,fun e p => ?_⟩; obtain ⟨N,h⟩ := T e p
  exact ⟨N,fun n i => by rw [gapRep l (H n) I,E,← gapRep]; exact h n i⟩

abbrev IntegralSeminorm := @definition_10_2_9_a
abbrev IntegralPseudodistance := @definition_10_2_9_b
abbrev MassNonnegative := @theorem_10_2_10_i
abbrev MassOfZero := @theorem_10_2_10_ii
abbrev MassHomogeneous := @theorem_10_2_10_iii
abbrev MassTriangle := @theorem_10_2_10_iv
abbrev GapNonnegative := @theorem_10_2_11_j
abbrev GapOfEquals := @theorem_10_2_11_jj
abbrev GapSymmetric := @theorem_10_2_11_jjj
abbrev GapTriangle := @theorem_10_2_11_jv
abbrev MeanConvergence := @InMean
abbrev RieszFischerGauge := @theorem_10_2_12
abbrev GeometricMeanRepresentative := @p305_l15
abbrev AllGapRules := @exercise_10_2_13
abbrev SingletonZeroMass := @exercise_10_2_14
abbrev ReverseMassTriangles := @exercise_10_2_15
abbrev MeanLimitIsCauchy := @exercise_10_2_16

end
end Bartle.RealAnalysis.Chapter10
