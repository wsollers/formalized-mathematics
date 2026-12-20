import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Potentials
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.WithTop

import Mathlib.Topology.EMetricSpace.Paracompact

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Bornology InnerProductSpace
open scoped Topology
variable {U : Set ℂ} {u v : ℂ → Value} {c : ℕ → ℝ} {F : ℕ → ℂ → Value}

private lemma splitBound {x y : Value} {b : ℝ} (h : x + y < ↑b) :
    ∃ r : ℝ, x < ↑r ∧ y < ↑(b-r) := by
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => exact ⟨0,by simp⟩
    | coe y => exact ⟨b-y-1,by simp,WithBot.coe_lt_coe.mpr (by linarith)⟩
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot => exact ⟨x+1,WithBot.coe_lt_coe.mpr (by linarith),by simp⟩
    | coe y =>
      rw [← WithBot.coe_add,WithBot.coe_lt_coe] at h
      exact ⟨(x+b-y)/2,WithBot.coe_lt_coe.mpr (by linarith),WithBot.coe_lt_coe.mpr (by linarith)⟩

private lemma sumUSC (a : UpperSemicontinuousOn u U) (b : UpperSemicontinuousOn v U) :
    UpperSemicontinuousOn (u+v) U := by
  intro z hz l h
  cases l using WithBot.recBotCoe with
  | bot => exact False.elim (not_lt_bot h)
  | coe l =>
    obtain ⟨r,j,k⟩ := splitBound (x := u z) (y := v z) h
    filter_upwards [a z hz _ j,b z hz _ k] with w p q
    change u w + v w < ↑l
    cases e : u w using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      cases d : v w using WithBot.recBotCoe with
      | bot => simp
      | coe y =>
        rw [e,WithBot.coe_lt_coe] at p
        rw [d,WithBot.coe_lt_coe] at q
        rw [← WithBot.coe_add,WithBot.coe_lt_coe]; linarith

private lemma continuousSplit (a : UpperSemicontinuousOn u U) (b : UpperSemicontinuousOn v U)
    {g : ℂ → ℝ} (k : ContinuousOn g U) (h : ∀ z ∈ U, u z + v z < ↑(g z)) :
    ∃ w : ℂ → ℝ, ContinuousOn w U ∧ ∀ z ∈ U, u z ≤ ↑(w z) ∧ v z ≤ ↑(g z-w z) := by
  classical
  let T := fun z : U => {r : ℝ | u z < ↑r ∧ v z < ↑(g z-r)}
  have C (z : U) : Convex ℝ (T z) := by
    rw [convex_iff_ordConnected,ordConnected_iff]
    intro x hx y hy _ r hr
    exact ⟨hx.1.trans_le (WithBot.coe_le_coe.mpr hr.1),
      hy.2.trans_le (WithBot.coe_le_coe.mpr (sub_le_sub_left hr.2 _))⟩
  have L (z : U) : ∃ r, ∀ᶠ y in 𝓝 z, r ∈ T y := by
    obtain ⟨r,j,q⟩ := splitBound (h z z.property)
    have V : shift v (-g) z < ↑(-r) := by
      unfold shift
      cases e : v z using WithBot.recBotCoe with
      | bot => simp
      | coe x =>
        rw [e,WithBot.coe_lt_coe] at q
        rw [Pi.neg_apply,← WithBot.coe_add,WithBot.coe_lt_coe]; linarith
    have t := (a _ z.property _ j).and (uscShift b k.neg _ z.property _ V)
    rw [nhdsWithin_eq_map_subtype_coe z.property,eventually_map] at t
    refine ⟨r,t.mono fun y l => ⟨l.1,?_⟩⟩
    have s : v y + ↑(-g y) < (↑(-r) : Value) := l.2
    cases e : v y using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      rw [e,← WithBot.coe_add,WithBot.coe_lt_coe] at s
      exact WithBot.coe_lt_coe.mpr (by linarith)
  obtain ⟨W,t⟩ := exists_continuous_forall_mem_convex_of_local_const C L
  let w := fun z => if hz : z ∈ U then W ⟨z,hz⟩ else 0
  refine ⟨w,continuousOn_iff_continuous_restrict.mpr ?_,fun z hz => ?_⟩
  · convert W.continuous using 1
    ext z; simp [w,z.property]
  simp only [w,dif_pos hz]
  exact ⟨(t ⟨z,hz⟩).1.le,(t ⟨z,hz⟩).2.le⟩

private lemma sumSub (a : Subharmonic u U) (b : Subharmonic v U) : Subharmonic (u+v) U := by
  refine ⟨sumUSC a.1 b.1,fun p r d s g k l t z hz => ?_⟩
  by_contra! m
  cases e : (u+v) z using WithBot.recBotCoe with
  | bot => rw [e] at m; exact not_lt_bot m
  | coe x =>
    rw [e,WithBot.coe_lt_coe] at m
    obtain ⟨y,j,q⟩ := exists_between m
    let ε := y-g z
    let G := g + fun _ => ε
    have S := sphere_subset_closedBall.trans s
    obtain ⟨w,c,E⟩ := continuousSplit (a.1.mono S) (b.1.mono S)
      ((k.add (continuousOn_const (c := ε))).mono sphere_subset_closedBall)
      (fun i hi => (t i hi).trans_lt (WithBot.coe_lt_coe.mpr
        (lt_add_of_pos_right _ (sub_pos.mpr j))))
    obtain ⟨D,K,B⟩ := corollary_7_2_4 d c
    have A := a.2 _ _ d s _ K D (fun i hi => by rw [B hi]; exact (E i hi).1) z hz
    have J := b.2 _ _ d s (G-extension p r w) ((k.add continuousOn_const).sub K)
      ((l.add (hc ε)).sub D) (fun i hi => by
        rw [Pi.sub_apply,B hi]; exact (E i hi).2) z hz
    have Y := add_le_add A J
    rw [← Pi.add_apply,e,← WithBot.coe_add,WithBot.coe_le_coe,Pi.sub_apply] at Y
    unfold G ε at Y
    simp only [Pi.add_apply] at Y
    linarith

private lemma affineSub (h : Subharmonic u U) {a : ℝ} (d : 0 < a) (M : ℝ) :
    Subharmonic (fun z => WithBot.map (fun t => a*(t-M)) (u z)) U := by
  have L (x : Value) (y : ℝ) : WithBot.map (fun t => a*(t-M)) x ≤ (↑y : Value) ↔
      x ≤ ↑(a⁻¹*y+M) := by
    cases x using WithBot.recBotCoe with
    | bot => simp
    | coe x => simp only [WithBot.map_coe,WithBot.coe_le_coe,← sub_le_iff_le_add,le_inv_mul_iff₀ d]
  refine ⟨?_,fun p r b s g k l t z hz => ?_⟩
  · intro z hz x j
    cases x using WithBot.recBotCoe with
    | bot => exact False.elim (not_lt_bot j)
    | coe x =>
      have T (y : Value) : WithBot.map (fun t => a*(t-M)) y < (↑x : Value) ↔
          y < ↑(a⁻¹*x+M) := by
        cases y using WithBot.recBotCoe with
        | bot => exact iff_of_true (WithBot.bot_lt_coe _) (WithBot.bot_lt_coe _)
        | coe y => simp only [WithBot.map_coe,WithBot.coe_lt_coe,← sub_lt_iff_lt_add,lt_inv_mul_iff₀ d]
      exact (h.1 z hz _ ((T _).mp j)).mono fun _ i => (T _).mpr i
  exact (L _ _).mpr (h.2 _ _ b s (a⁻¹ • g + fun _ => M)
    ((k.const_smul _).add continuousOn_const) (l.const_smul.add (hc M))
    (fun i hi => (L _ _).mp (t i hi)) z hz)

def p192_l47 (c : ℕ → ℝ) (F : ℕ → ℂ → Value) (z : ℂ) : Value := by
  classical
  let t := fun i => c i * WithBot.unbotD 0 (F i z)
  exact if (∀ i, F i z ≠ ⊥) ∧ Summable t then ↑(∑' i, t i) else ⊥
abbrev WeightedSum := p192_l47

private def capSum (c : ℕ → ℝ) (F : ℕ → ℂ → Value) (M : ℝ) (n : ℕ) (z : ℂ) : Value :=
  ↑((∑' i, c i)*M) + ∑ i ∈ Finset.range n, WithBot.map (fun x => c i*(x-M)) (F i z)

private lemma capStep (a : ∀ i, 0 < c i) {M : ℝ} {z : ℂ} (b : ∀ i, F i z ≤ ↑M) (n : ℕ) :
    capSum c F M (n+1) z ≤ capSum c F M n z := by
  rw [capSum,Finset.sum_range_succ,← add_assoc]
  apply add_le_of_nonpos_right
  cases e : F n z using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    have j := b n
    rw [e,WithBot.coe_le_coe] at j
    exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos (a n).le (sub_nonpos.mpr j))

private lemma capLimit (a : ∀ i, 0 < c i) (s : Summable c) {M : ℝ} {z : ℂ}
    (b : ∀ i, F i z ≤ ↑M) :
    IsGLB (range fun n => capSum c F M n z) (WeightedSum c F z) := by
  classical
  let t := fun i => c i * WithBot.unbotD 0 (F i z)
  let A := (∑' i, c i)*M
  let D := fun i => c i*M-t i
  unfold WeightedSum p192_l47
  change IsGLB _ (if (∀ i, F i z ≠ ⊥) ∧ Summable t then (↑(∑' i, t i) : Value) else ⊥)
  by_cases N : ∀ i, F i z ≠ ⊥
  · have k (i) : F i z = ↑(WithBot.unbotD 0 (F i z)) := by
      cases e : F i z using WithBot.recBotCoe with
      | bot => exact False.elim (N i e)
      | coe x => simp
    have d (i) : 0 ≤ D i := sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (WithBot.coe_le_coe.mp ((k i).ge.trans (b i))) (a i).le)
    have E (n) : capSum c F M n z = ↑(A - ∑ i ∈ Finset.range n, D i) := by
      have j (i) : WithBot.map (fun x => c i*(x-M)) (F i z) = ↑(-D i) := by
        rw [k i,WithBot.map_coe]
        congr 1
        unfold D t
        ring
      simp only [capSum,j,← WithBot.coe_sum,← WithBot.coe_add,Finset.sum_neg_distrib,
        A]
      rw [sub_eq_add_neg]
    by_cases H : Summable t
    · rw [if_pos ⟨N,H⟩]
      have L : Summable D := (s.mul_right M).sub H
      have T : ∑' i, t i = A - ∑' i, D i := by
        unfold D
        rw [(s.mul_right M).tsum_sub H,
          tsum_mul_right]; unfold A; ring
      rw [T]
      constructor
      · rintro _ ⟨n,rfl⟩
        dsimp only
        rw [E,WithBot.coe_le_coe]
        exact sub_le_sub_left (L.sum_le_tsum _ (fun i _ => d i)) _
      intro x hx
      cases x using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe x =>
        apply WithBot.coe_le_coe.mpr
        apply ge_of_tendsto (tendsto_const_nhds.sub L.hasSum.tendsto_sum_nat)
        exact Eventually.of_forall fun n => WithBot.coe_le_coe.mp
          ((hx (mem_range_self n)).trans_eq (E n))
    rw [if_neg (fun h => H h.2)]
    refine ⟨fun _ _ => bot_le,?_⟩
    intro x hx
    cases x using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe x =>
      have L : Summable D := summable_of_sum_range_le d (c := A-x) fun n => by
        have J := WithBot.coe_le_coe.mp ((hx (mem_range_self n)).trans_eq (E n))
        linarith
      exact False.elim (H (by simpa [D] using (s.mul_right M).sub L))
  rw [if_neg (fun h => N h.1)]
  push_neg at N
  obtain ⟨i,hi⟩ := N
  have e : capSum c F M (i+1) z = ⊥ := by simp [capSum,Finset.sum_range_succ,hi]
  exact ⟨fun _ _ => bot_le,fun _ h => (h (mem_range_self (i+1))).trans_eq e⟩

private lemma capSub (a : ∀ i, 0 < c i) (h : ∀ i, Subharmonic (F i) U)
    (M : ℝ) (n : ℕ) : Subharmonic (capSum c F M n) U := by
  induction n with
  | zero =>
    obtain ⟨k,t⟩ := p190_l79 isOpen_univ (hc ((∑' i, c i)*M))
    unfold capSum
    refine ⟨by simpa [capSum] using k.mono (subset_univ U),fun p r b _ => ?_⟩
    simpa [capSum] using t p r b (subset_univ _)
  | succ n ih =>
    unfold capSum
    simpa only [capSum,Finset.sum_range_succ,← add_assoc,Pi.add_def] using
      sumSub ih (affineSub (h n) (a n) M)

theorem exercise_7_4_12 (o : IsOpen U) (a : ∀ i, 0 < c i) (s : Summable c)
    (h : ∀ i, Subharmonic (F i) U)
    (b : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, ∀ i, F i z ≤ ↑M) :
    Subharmonic (WeightedSum c F) U := by
  refine ⟨?_,fun p r d S g k l t z hz => ?_⟩
  · intro z hz x j
    obtain ⟨r,d,S⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
    obtain ⟨M,m⟩ := b _ S (isCompact_closedBall _ _)
    obtain ⟨n,q⟩ : ∃ n, capSum c F M n z < x := by
      by_contra! H
      exact j.not_ge ((capLimit a s (m z (mem_closedBall_self d.le))).2
        (by rintro _ ⟨n,rfl⟩; exact H n))
    filter_upwards [(capSub a h M n).1 z hz _ q,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z d)] with y hy w
    exact ((capLimit a s (m y w)).1 (mem_range_self n)).trans_lt hy
  obtain ⟨M,m⟩ := b _ S (isCompact_closedBall _ _)
  by_contra! j
  obtain ⟨x,u,v⟩ := exists_between j
  cases x using WithBot.recBotCoe with
  | bot => exact not_lt_bot u
  | coe x =>
    let ε := x-g z
    have e : 0 < ε := sub_pos.mpr (WithBot.coe_lt_coe.mp u)
    let A := fun n => sphere p r ∩ shift (capSum c F M n) (-g) ⁻¹' Ici (↑ε)
    have K (n) : IsCompact (A n) := (uscShift
      ((capSub a h M n).1.mono (sphere_subset_closedBall.trans S))
      (k.neg.mono sphere_subset_closedBall)).isCompact_inter_preimage_Ici (isCompact_sphere _ _) _
    have L (n) : A (n+1) ⊆ A n := fun y hy => ⟨hy.1,le_trans hy.2
      (add_le_add_left (capStep a (m y (sphere_subset_closedBall hy.1)) n) _)⟩
    have H (n) : (A n).Nonempty := by
      by_contra w
      have B (y) (hy : y ∈ sphere p r) : capSum c F M n y ≤ ↑(g y+ε) := by
        have T : shift (capSum c F M n) (-g) y ≤ ↑ε :=
          (lt_of_not_ge (fun i => w ⟨y,hy,i⟩)).le
        change capSum c F M n y + ↑(-g y) ≤ ↑ε at T
        simpa only [sub_neg_eq_add,add_comm] using shiftBound.mp T
      have T := (capSub a h M n).2 _ _ d S (g+fun _ => ε) (k.add continuousOn_const)
        (l.add (hc ε)) B z hz
      exact v.not_ge (((capLimit a s (m _ hz)).1 (mem_range_self n)).trans
        (T.trans (WithBot.coe_le_coe.mpr (by simp [ε]))))
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A L H (K 0) (fun n => (K n).isClosed)
    have Y := mem_iInter.mp hy
    have J := (Y 0).1
    have T : ↑(g y + ε) ≤ WeightedSum c F y := by
      apply (capLimit a s (m _ (sphere_subset_closedBall J))).2
      rintro _ ⟨n,rfl⟩
      have Q : (↑ε : Value) ≤ capSum c F M n y + ↑(-g y) := (Y n).2
      dsimp only
      cases e : capSum c F M n y using WithBot.recBotCoe with
      | bot => simp [e] at Q
      | coe x =>
        rw [e,← WithBot.coe_add,WithBot.coe_le_coe] at Q
        exact WithBot.coe_le_coe.mpr (show g y + ε ≤ x by linarith)
    exact (lt_add_of_pos_right _ e).not_ge (WithBot.coe_le_coe.mp (T.trans (t y J)))
abbrev SummableSubharmonicMixture := @exercise_7_4_12

theorem exercise_7_4_13_a {p : ℕ → ℂ} (o : IsOpen U) (b : IsBounded U)
    (a : ∀ n, p n ∈ U) : Subharmonic (LogPotential p) U := by
  classical
  let F := fun n => logValue (fun z => z-p n)
  let c := fun n : ℕ => (1/2:ℝ)^(n+1)
  have h (n) : Subharmonic (F n) U :=
    p193_l32 o (by fun_prop) (fun _ _ => differentiableAt_id.sub_const _)
  have E : LogPotential p = WeightedSum c F := by
    funext z
    have k (n) : F n z ≠ ⊥ ↔ z ≠ p n := by simp [F,logValue,sub_eq_zero]
    have j (n) : c n * WithBot.unbotD 0 (F n z) = logTerm p z n := by
      by_cases q : z = p n <;> simp [F,logValue,q,c,logTerm,sub_eq_zero]
    simp only [LogPotential,p192_l50,WeightedSum,p192_l47,k,j]
  rw [E]
  have s : Summable c := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  apply exercise_7_4_12 o (fun i => by unfold c; positivity) s h
  intro K S _
  obtain ⟨M,m⟩ := Metric.isBounded_iff.mp b
  refine ⟨M,fun z hz n => ?_⟩
  by_cases e : z-p n = 0
  · simp [F,logValue,e]
  have t := m (S hz) (a n)
  rw [dist_eq_norm] at t
  simp only [F,logValue,if_neg e,WithBot.coe_le_coe]
  linarith [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr e)]
abbrev SubharmonicLogPotential := @exercise_7_4_13_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
