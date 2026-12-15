import Bridger.RealAnalysisConstructive.Chapter03.Alternation

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology

variable {a b : SeqR} {B x : ℝ}
def diffs (a b : SeqR) (i : ℕ) := pref b (i+1)*(a i-a (i+1))
def boundedPrefixes (b : SeqR) (B : ℝ) := ∀ i, |pref b (i+1)| ≤ B

theorem exercise_3_3_12_a (a b : SeqR) (n : ℕ) :
    pref (fun i => a i*b i) (n+1) = pref (diffs a b) n+a n*pref b (n+1) := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    rw [step _ (n+1),ih,step (diffs a b),diffs,step b (n+1)]; ring

theorem p146_l47_counterexample :
    let a : SeqR := fun _ => 1
    let b : SeqR := fun i => if i = 0 then 1 else 0
    a 1*b 1 ≠ a 1*pref b 2 := by norm_num [pref,sum_range_succ]

theorem p146_l47_corrected (a b : SeqR) (n : ℕ) :
    pref (fun i => a i*b i) (n+2)-a 0*b 0 =
      (pref (diffs a b) (n+1)-diffs a b 0)+a (n+1)*pref b (n+2)-a 1*b 0 := by
  rw [exercise_3_3_12_a,diffs,step b 0,pref_zero]; ring

theorem exercise_3_3_12_b (d : Antitone a) (t : Lim a 0) (h : boundedPrefixes b B) :
    (∀ n, pref (fun i => |diffs a b i|) n ≤ B*(a 0-a n)) ∧ Absolute (diffs a b) := by
  let m : SeqR := fun i => B*(a i-a (i+1))
  have e (n : ℕ) : pref m n = B*(a 0-a n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [step,ih]; unfold m; ring
  have k (i : ℕ) : |diffs a b i| ≤ m i := by
    have p := sub_nonneg.mpr (d (Nat.le_succ i))
    rw [diffs,abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_right (h i) p
  exact ⟨fun n => (prefLe k n).trans_eq (e n),theorem_3_3_17_1
    (Eventually.of_forall fun i => by rw [abs_abs]; exact k i)
    ⟨_,((t.const_sub (a 0)).const_mul B).congr fun n => (e n).symm⟩⟩

theorem exercise_3_3_12_c (p : ∀ i, 0 ≤ a i) (t : Lim a 0) (h : boundedPrefixes b B) :
    Lim (fun n => a n*pref b (n+1)) 0 := by
  have u := t.mul_const B
  rw [zero_mul] at u
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u (fun i => norm_nonneg _) ?_
  intro i
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p i)]
  exact mul_le_mul_of_nonneg_left (h i) (p i)

theorem theorem_3_3_38 (p : ∀ i, 0 ≤ a i) (d : Antitone a) (t : Lim a 0)
    (h : boundedPrefixes b B) : Conv (fun i => a i*b i) := by
  obtain ⟨S,k⟩ := proposition_3_3_27 (exercise_3_3_12_b d t h).2
  exact ⟨_,ordered.mp ((k.add (exercise_3_3_12_c p t h)).congr fun n =>
    (exercise_3_3_12_a a b n).symm)⟩

theorem exercise_3_3_12_d (p : ∀ i, 0 ≤ a i) (d : Antitone a) (t : Lim a 0)
    (h : boundedPrefixes b B) : Conv (tail (fun i => a i*b i) 1) :=
  (proposition_3_3_11_1 _ _).mp (theorem_3_3_38 p d t h)

theorem exercise_3_3_14 (p : ∀ i, 0 ≤ a i) (d : Antitone a) (t : Lim a 0) :
    Conv (signed a) := by
  have h : boundedPrefixes (fun n => (-1)^n) 1 := by
    intro i
    rcases Nat.even_or_odd (i+1) with ⟨k,h⟩|⟨k,h⟩
    · rw [h,← two_mul,(p130_l36.1 k).1]; norm_num
    · rw [h,(p130_l36.1 k).2]; norm_num
  unfold signed
  simpa only [mul_comm] using theorem_3_3_38 p d t h

lemma convCombine (h : Conv a) (k : Conv b) (c d : ℝ) :
    Conv (fun i => c*a i+d*b i) := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := k
  exact ⟨_,proposition_3_3_3 u v c d⟩

theorem corollary_3_3_40 (_p : ∀ i, 0 ≤ a i) (d : Antitone a ∨ Monotone a)
    (t : Lim a x) (h : Conv b) : Conv (fun i => a i*b i) := by
  obtain ⟨y,u⟩ := h
  obtain ⟨B,k⟩ := exercise_3_1_12 u.cauchySeq
  have r : boundedPrefixes b B := fun i => (k _).le
  rcases d with d|d
  · have v : Lim (fun i => a i-x) 0 := by simpa using t.sub_const x
    have l := theorem_3_3_38 (a := fun i => a i-x) (fun i => sub_nonneg.mpr (le_of_tendsto t
      ((eventually_ge_atTop i).mono fun _ e => d e))) (fun _ _ e => sub_le_sub_right (d e) x) v r
    convert convCombine l ⟨y,u⟩ 1 x using 1
    ext i; ring
  · have v : Lim (fun i => x-a i) 0 := by simpa using t.const_sub x
    have l := theorem_3_3_38 (a := fun i => x-a i) (fun i => sub_nonneg.mpr (ge_of_tendsto t
      ((eventually_ge_atTop i).mono fun _ e => d e))) (fun _ _ e => sub_le_sub_left (d e) x) v r
    convert convCombine l ⟨y,u⟩ (-1) x using 1
    ext i; ring

def loss (a : SeqR) (i : ℕ) := 1-ratio a i
def logLoss (a : SeqR) (i : ℕ) := -log (1-loss a i)

theorem p143_l79 (p : ∀ i, 0 < a i) (n : ℕ) :
    a (1+n) = a 1*∏ i ∈ range n, (1-loss a (1+i)) := by
  simpa [loss] using p135_l38 (M := 1) (fun i _ => (p i).ne') n

theorem p143_l80_counterexample : log 2 ≠ ∑ _i ∈ range 1, log (1:ℝ) := by
  simpa using (log_pos (show (1:ℝ) < 2 by norm_num)).ne'

theorem p143_l80_corrected (p : ∀ i, 0 < a i) (n : ℕ) :
    pref (logLoss a) n = log (a 0)-log (a n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,ih,logLoss,loss,sub_sub_cancel,ratio,log_div (p _).ne' (p _).ne']; ring

lemma lossBounds (p : ∀ i, 0 < a i) (d : Antitone a) (i : ℕ) :
    0 ≤ loss a i ∧ 0 < 1-loss a i ∧ loss a i ≤ logLoss a i ∧
      logLoss a i ≤ loss a i/(1-loss a i) := by
  have u : 0 ≤ loss a i := sub_nonneg.mpr ((div_le_one (p i)).mpr (d (Nat.le_succ i)))
  have v : 0 < 1-loss a i := by rw [loss,sub_sub_cancel]; exact div_pos (p _) (p _)
  have w := log_le_sub_one_of_pos (inv_pos.mpr v)
  rw [log_inv,show (1-loss a i)⁻¹-1 = loss a i/(1-loss a i) by field_simp; ring] at w
  exact ⟨u,v,by unfold logLoss; linarith [log_le_sub_one_of_pos v],w⟩

theorem p143_l86_counterexample : (fun _ : ℕ => (2:ℝ)) 0 > 0 ∧
    loss (fun _ => 2) 0 = 0 ∧ -log (1-(0:ℝ))/0 ≠ 1 := by norm_num [loss,ratio]

theorem p143_l86_corrected (p : ∀ i, 0 < a i) (d : Antitone a)
    (v : Lim (loss a) 0) (u : ∀ᶠ i in atTop, 0 < loss a i) :
    Lim (fun i => logLoss a i/loss a i) 1 := by
  have w := (v.const_sub 1).inv₀ (by norm_num)
  norm_num at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
  · filter_upwards [u] with i r using (le_div_iff₀ r).mpr (by simpa using (lossBounds p d i).2.2.1)
  · filter_upwards [u] with i r
    rw [div_le_iff₀ r,inv_mul_eq_div]
    exact (lossBounds p d i).2.2.2

theorem proposition_3_3_41 (p : ∀ i, 0 < a i) (d : Antitone a) (v : Lim (loss a) 0) :
    Lim a 0 ↔ Tendsto (pref (loss a)) atTop atTop := by
  have w := lossBounds p d
  constructor
  · intro t
    have k : Tendsto (pref (logLoss a)) atTop atTop := by
      have v₀ : Tendsto a atTop (𝓝[≠] (0:ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall fun i => (p i).ne'⟩
      have e := Real.tendsto_log_nhdsNE_zero.comp v₀
      refine tendsto_atTop.2 fun c => ?_
      filter_upwards [e.eventually (eventually_le_atBot (log (a 0)-c))] with i h
      rw [p143_l80_corrected p]; exact le_sub_comm.mpr h
    apply (escapesUp (fun i => (w i).1)).mp
    rintro ⟨S,l⟩
    apply (escapesUp (fun i => (w i).1.trans (w i).2.2.1)).mpr k
    apply theorem_3_3_17_1 _ ⟨_,SumTo.scale l 2⟩
    filter_upwards [v.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i r
    obtain ⟨q,b,g,f⟩ := w i
    rw [abs_of_nonneg (q.trans g)]
    exact f.trans ((div_le_iff₀ b).mpr (by nlinarith))
  · intro t
    have h := tendsto_atTop_mono (prefLe (fun i => (w i).2.2.1)) t
    have u : Tendsto (fun i => log (a i)) atTop atBot := by
      refine tendsto_atBot.2 fun c => ?_
      filter_upwards [h.eventually (eventually_ge_atTop (log (a 0)-c))] with i r
      rw [p143_l80_corrected p] at r; linarith
    exact (Real.tendsto_exp_atBot.comp u).congr fun i => Real.exp_log (p i)

abbrev DirichletTest := @theorem_3_3_38
abbrev AbelTest := @corollary_3_3_40
abbrev RelativeLossCriterion := @proposition_3_3_41
abbrev RecoverFromLoss := @p143_l79
abbrev MissingInitialLog := @p143_l80_counterexample
abbrev TelescopingLog := @p143_l80_corrected
abbrev VanishingLoss := @p143_l86_counterexample
abbrev LogLossRatio := @p143_l86_corrected
abbrev MissingLowerBoundary := @p146_l47_counterexample
abbrev PartialSummationFromOne := @p146_l47_corrected
abbrev PartialSummation := @exercise_3_3_12_a
abbrev VariationSeries := @exercise_3_3_12_b
abbrev VanishingBoundary := @exercise_3_3_12_c
abbrev DirichletFromOne := @exercise_3_3_12_d
abbrev AlternatingByDirichlet := @exercise_3_3_14

end
end Bridger.RealAnalysisConstructive.Chapter03
