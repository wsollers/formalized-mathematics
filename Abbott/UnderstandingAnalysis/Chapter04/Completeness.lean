import Abbott.UnderstandingAnalysis.Chapter04.Images
import Abbott.UnderstandingAnalysis.Chapter03.Compact

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

variable {a b : ℝ} {f : ℝ → ℝ}

theorem exercise_4_5_5_a (h : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    let c := sSup (f ⁻¹' Iic 0 ∩ Icc a b)
    c ∈ Ioo a b ∧ f c = 0 := by
  let K := f ⁻¹' Iic 0 ∩ Icc a b
  let c := sSup K
  obtain ⟨u,hu,e⟩ := continuousOn_iff_isClosed.mp hf _ isClosed_Iic
  have hk : IsCompact K := by unfold K; rw [e]; exact isCompact_Icc.inter_left hu
  have hc : c ∈ K := hk.sSup_mem ⟨a,ha.le,left_mem_Icc.mpr h⟩
  have hn : f c ≤ 0 := hc.1
  have hcb := hc.2.2.lt_of_ne (fun eq => by rw [eq] at hn; linarith)
  have hz : f c = 0 := by
    by_contra ne
    obtain ⟨δ,hd,ht⟩ := theorem_4_3_2_i.mp (hf c hc.2) (-f c) (neg_pos.mpr (hn.lt_of_ne ne))
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hcb (show c < c+δ by linarith))
    obtain ⟨hx1,hx2⟩ := lt_min_iff.mp hx'
    have hxm : x ∈ Icc a b := ⟨hc.2.1.trans hx.le,hx1.le⟩
    have hv := ht hxm (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at hv
    exact hx.not_ge (le_csSup hk.bddAbove (show x ∈ K from ⟨show f x ≤ 0 by linarith,hxm⟩))
  exact ⟨⟨hc.2.1.lt_of_ne (by intro e; rw [e] at ha; linarith),hcb⟩,hz⟩
abbrev SupremumProof := @exercise_4_5_5_a

noncomputable def halve (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1+p.2)/2
  if f m < 0 then (m,p.2) else (p.1,m)
theorem halveStep (f : ℝ → ℝ) (p : ℝ × ℝ)
    (h : p.1 ≤ p.2 ∧ f p.1 ≤ 0 ∧ 0 ≤ f p.2) :
    let q := halve f p
    (q.1 ≤ q.2 ∧ f q.1 ≤ 0 ∧ 0 ≤ f q.2) ∧
    Icc q.1 q.2 ⊆ Icc p.1 p.2 ∧ q.2-q.1 = (p.2-p.1)/2 := by
  dsimp [halve]
  split <;> dsimp <;>
    refine ⟨⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩,
      Icc_subset_Icc (by linarith [h.1]) (by linarith [h.1]),by ring⟩

theorem exercise_4_5_5_b (h : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Ioo a b, f c = 0 := by
  let p := fun n : ℕ => (halve f)^[n] (a,b)
  let K := fun n => Icc (p n).1 (p n).2
  have step (n : ℕ) : p (n+1) = halve f (p n) := Function.iterate_succ_apply' _ _ _
  have hp (n : ℕ) : (p n).1 ≤ (p n).2 ∧ f (p n).1 ≤ 0 ∧ 0 ≤ f (p n).2 := by
    induction n with
    | zero => exact ⟨h,ha.le,hb.le⟩
    | succ n ih => rw [step]; exact (halveStep f _ ih).1
  have hm : Antitone K := antitone_nat_of_succ_le fun n => by
    unfold K; rw [step]; exact (halveStep f _ (hp n)).2.1
  have width (n : ℕ) : (p n).2-(p n).1 = (b-a)*(1/2)^n := by
    induction n with
    | zero => simp [p]
    | succ n ih => rw [step,(halveStep f _ (hp n)).2.2,ih,pow_succ]; ring
  obtain ⟨c,hc⟩ := Chapter03.theorem_3_3_5 K hm (fun n => nonempty_Icc.mpr (hp n).1)
    (fun _ => isCompact_Icc)
  have hc' := mem_iInter.mp hc
  have hc0 : c ∈ Icc a b := hc' 0
  have w : Tendsto (fun n => (p n).2-(p n).1) atTop (𝓝 0) := by
    simp_rw [width]
    simpa using (tendsto_const_nhds (x := b-a)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have aux (u : ℕ → ℝ) (hu : ∀ n, u n ∈ K n) : Tendsto (f ∘ u) atTop (𝓝 (f c)) := by
    apply (hf c hc0).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε he => ?_,
      Eventually.of_forall fun n => hm (Nat.zero_le n) (hu n)⟩
    filter_upwards [w.eventually (gt_mem_nhds he)] with n hn
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(hu n).1,(hu n).2,(hc' n).1,(hc' n).2]
  have hz := le_antisymm
    (le_of_tendsto (aux (fun n => (p n).1) (fun n => left_mem_Icc.mpr (hp n).1))
      (Eventually.of_forall fun n => (hp n).2.1))
    (ge_of_tendsto (aux (fun n => (p n).2) (fun n => right_mem_Icc.mpr (hp n).1))
      (Eventually.of_forall fun n => (hp n).2.2))
  exact ⟨c,⟨hc0.1.lt_of_ne (by intro e; rw [e] at ha; linarith),
    hc0.2.lt_of_ne (by intro e; rw [← e] at hb; linarith)⟩,hz⟩
abbrev NestedProof := @exercise_4_5_5_b

end Abbott.UnderstandingAnalysis.Chapter04
