import Tao.Analysis1.Chapter11.Monotone
import Tao.Analysis1.Chapter05.Bounds
import Tao.Analysis1.Chapter09.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter09
open scoped Classical
variable {I J : Set ℝ} {α f : ℝ → ℝ} {a b : ℝ}

theorem fullOscillation (i : Box I) (w : PositiveOn α I)
    (u : ∀ x ∈ I, a ≤ f x ∧ f x ≤ b)
    (h : ∀ J, Box J → J ⊆ I → inc α J ≠ 0 →
      (∃ x ∈ J, f x = a) ∧ (∃ y ∈ J, f y = b)) :
    lower α I f = a * inc α I ∧ upper α I f = b * inc α I := by
  have B := Sandwich.bd (f := f) (l := fun _ => a) (r := fun _ => b)
    ⟨pcC i a,pcC i b,fun x m => (u x m).1,fun x m => (u x m).2⟩
  obtain ⟨l,r,_⟩ := envelopes i w B
  constructor
  · refine le_antisymm (l.2 ?_) (l.1 ⟨_,pcC i a,fun x m => (u x m).1,pcC_eq i α a⟩)
    rintro _ ⟨g,⟨P,p,v⟩,e,rfl⟩
    rw [pc_eq p v,lemma_11_8_4 p α,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J j
    by_cases z : inc α J = 0
    · simp [z]
    obtain ⟨x,m,k⟩ := (h J (p.cell J j) (p.sub J j) z).1
    obtain ⟨c,t⟩ := v J j
    rw [cellValue α t,← t x m]
    exact mul_le_mul_of_nonneg_right ((e x (p.sub J j m)).trans_eq k) (w J (p.cell J j) (p.sub J j))
  refine le_antisymm (r.1 ⟨_,pcC i b,fun x m => (u x m).2,pcC_eq i α b⟩) (r.2 ?_)
  rintro _ ⟨g,⟨P,p,v⟩,e,rfl⟩
  rw [pc_eq p v,lemma_11_8_4 p α,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J j
  by_cases z : inc α J = 0
  · simp [z]
  obtain ⟨x,m,k⟩ := (h J (p.cell J j) (p.sub J j) z).2
  obtain ⟨c,t⟩ := v J j
  rw [cellValue α t,← t x m]
  exact mul_le_mul_of_nonneg_right (k.symm.trans_le (e x (p.sub J j m))) (w J (p.cell J j) (p.sub J j))

theorem p308_l23 (j : Box J) (t : width J ≠ 0) :
    (∃ x ∈ J, RationalIndicator x = 0) ∧ (∃ y ∈ J, RationalIndicator y = 1) := by
  rcases j.cases with s|⟨a,b,u,e⟩
  · exfalso; apply t
    rcases J.eq_empty_or_nonempty with rfl|m
    · exact inc_empty _
    rw [s.eq_singleton_of_mem m.some_mem]; exact inc_pt _ _
  obtain ⟨q,l,r⟩ := Chapter05.proposition_5_4_14 a b u
  obtain ⟨x,k,v,w⟩ := exists_irrational_btwn u
  exact ⟨⟨x,e.2.1 ⟨v,w⟩,if_neg (show x ∉ Qset from k)⟩,
    ⟨q,e.2.1 ⟨l,r⟩,if_pos (show (q:ℝ) ∈ Qset from ⟨q,rfl⟩)⟩⟩
abbrev BothIndicatorValuesPerCell := @p308_l23

theorem indicatorBounds (x : ℝ) : 0 ≤ RationalIndicator x ∧ RationalIndicator x ≤ 1 := by
  unfold RationalIndicator p235_l08; split <;> norm_num

theorem p308_l37 {P : Finset (Set ℝ)} (p : Part (Icc 0 1) P) :
    definition_11_3_9 P RationalIndicator = (0,1) := by
  have A (J : Set ℝ) (j : J ∈ P) : lowCell RationalIndicator J * inc id J = 0 ∧
      highCell RationalIndicator J * inc id J = inc id J := by
    by_cases z : inc id J = 0
    · simp [z]
    obtain ⟨u,v⟩ := p308_l23 (p.cell J j) z
    have l : IsLeast (RationalIndicator '' J) 0 :=
      ⟨u,by rintro _ ⟨x,_,rfl⟩; exact (indicatorBounds x).1⟩
    have r : IsGreatest (RationalIndicator '' J) 1 :=
      ⟨v,by rintro _ ⟨x,_,rfl⟩; exact (indicatorBounds x).2⟩
    simp [lowCell,highCell,l.csInf_eq,r.csSup_eq]
  rw [definition_11_3_9,weighted_all,weighted_all,Finset.sum_eq_zero (fun J j => (A J j).1),
    Finset.sum_congr rfl (fun J j => (A J j).2),← lemma_11_8_4 p id,(edgeCC zero_le_one).value]
  norm_num
abbrev EveryIndicatorSum := @p308_l37

theorem proposition_11_7_1 :
    Bound (Icc 0 1) RationalIndicator ∧ lower id (Icc 0 1) RationalIndicator = 0 ∧
    upper id (Icc 0 1) RationalIndicator = 1 ∧ ¬ RiemannIntegrable (Icc 0 1) RationalIndicator := by
  obtain ⟨l,r⟩ := fullOscillation (boxCC (a := 0) (b := 1)) (positiveId _)
    (fun x _ => indicatorBounds x) (fun _ j _ => p308_l23 j)
  rw [(edgeCC zero_le_one).value] at l r
  norm_num at l r
  refine ⟨⟨1,fun x _ => by rw [abs_of_nonneg (indicatorBounds x).1]; exact (indicatorBounds x).2⟩,
    l,r,?_⟩
  rintro ⟨t,h⟩; linarith [h.low,h.high]
abbrev RationalIndicatorNotIntegrable := proposition_11_7_1

def jump (x : ℝ) : ℝ := if 0 < x then 1 else 0
def wave (x : ℝ) := Real.cos x⁻¹

theorem jumpMono : Monotone jump := by
  intro x y h; unfold jump; split_ifs <;> linarith

theorem waveHits (d : ℝ) (h : 0 < d) :
    (∃ x ∈ Ioo 0 d, wave x = -1) ∧ (∃ x ∈ Ioo 0 d, wave x = 1) := by
  obtain ⟨n,t⟩ := exists_nat_gt (d⁻¹ / (2*Real.pi))
  have v := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp t
  have m (z : ℝ) (l : d⁻¹ < z) : z⁻¹ ∈ Ioo 0 d := by
    have p := (inv_pos.mpr h).trans l
    exact ⟨inv_pos.mpr p,by simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr h) l)⟩
  exact ⟨⟨_,m _ (v.trans (lt_add_of_pos_right _ Real.pi_pos)),by
    simp [wave,Real.cos_nat_mul_two_pi_add_pi]⟩,⟨_,m _ v,by simp [wave,Real.cos_nat_mul_two_pi]⟩⟩

theorem p312_l16_continuous :
    Monotone jump ∧ ¬ ContinuousAt jump 0 ∧ Bound (Ioc 0 1) wave ∧
    ContinuousOn wave (Ioc 0 1) ∧ ¬ StieltjesIntegrable jump (Ioc 0 1) wave := by
  have w := p311_l33 (jumpMono.monotoneOn _) (boxOC (a := 0) (b := 1))
  refine ⟨jumpMono,?_,⟨1,fun x _ => Real.abs_cos_le_one _⟩,
    Real.continuous_cos.comp_continuousOn (continuousOn_id.inv₀ fun x m => m.1.ne'),?_⟩
  · intro k
    obtain ⟨d,t,z⟩ := Metric.continuousAt_iff.mp k 1 one_pos
    have v := z (show dist (d/2) (0:ℝ) < d by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos t)]; linarith)
    norm_num [jump,half_pos t,Real.dist_eq] at v
  have e := fullOscillation boxOC w (a := -1) (b := 1) (f := wave)
    (fun x _ => abs_le.mp (Real.abs_cos_le_one _)) (by
      intro J j s z
      rcases J.eq_empty_or_nonempty with rfl|n
      · simp at z
      have k := exercise_11_1_1_hint j n
      have u : 0 ≤ sInf J := le_csInf n fun _ m => (s m).1.le
      have v : 0 < sSup J := (s n.some_mem).1.trans_le (j.bounds n.some_mem).2
      have a : sInf J = 0 := by
        by_contra t
        exact z (by simp [inc,definition_11_8_1,jump,v,lt_of_le_of_ne u (Ne.symm t)])
      rw [a] at k
      obtain ⟨⟨x,m,l⟩,⟨y,q,r⟩⟩ := waveHits _ v
      exact ⟨⟨x,k.2.1 m,l⟩,⟨y,k.2.1 q,r⟩⟩)
  rw [(edgeOC zero_le_one).value] at e
  norm_num [jump] at e
  rintro ⟨t,h⟩; linarith [e.1,e.2,h.low,h.high]
abbrev EndpointJumpBlocksContinuous := p312_l16_continuous

theorem p312_l17_piecewise :
    Bound (Icc 0 1) wave ∧ PiecewiseContinuous (Icc 0 1) wave ∧
    ¬ StieltjesIntegrable jump (Icc 0 1) wave := by
  have p := Part.two boxCC (boxPt (a := 0)) (boxOC (a := 0) (b := 1))
    (show {(0:ℝ)} ∪ Ioc 0 1 = Icc 0 1 by ext; simp <;> grind) (by rw [disjoint_left]; simp)
  refine ⟨⟨1,fun _ _ => Real.abs_cos_le_one _⟩,⟨_,p,?_⟩,?_⟩
  · simp only [Finset.forall_mem_insert,Finset.mem_singleton, forall_eq]
    exact ⟨continuousOn_singleton _ _,p312_l16_continuous.2.2.2.1⟩
  rintro ⟨_,h⟩
  exact p312_l16_continuous.2.2.2.2 ⟨_,h.restrict boxOC Ioc_subset_Icc_self⟩
abbrev EndpointJumpBlocksPiecewiseContinuous := p312_l17_piecewise

end Tao.Analysis1.Chapter11
