import Tao.Analysis1.Chapter11.Fundamental
import Tao.Analysis1.Chapter11.Stieltjes
import Tao.Analysis1.Chapter10.Monotonicity

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter10
variable {I J : Set ℝ} {P : Finset (Set ℝ)} {f g F G α D : ℝ → ℝ} {a b t u : ℝ}

theorem exercise_11_10_1_hint (p : Antiderivative (Icc a b) f F)
    (q : Antiderivative (Icc a b) g G) (h : RI (Icc a b) f t) (k : RI (Icc a b) g u) :
    RiemannIntegrable (Icc a b) (F*g) ∧ RiemannIntegrable (Icc a b) (f*G) ∧
    Antiderivative (Icc a b) (f*G + F*g) (F*G) := by
  obtain ⟨_,v⟩ := corollary_11_5_2 p.cont
  obtain ⟨_,w⟩ := corollary_11_5_2 q.cont
  exact ⟨v.mul k,h.mul w,fun x m => theorem_10_1_13_d (p x m) (q x m)⟩
abbrev ProductPrimitiveAndBothTerms := @exercise_11_10_1_hint

theorem proposition_11_10_1 (l : a ≤ b) (p : Antiderivative (Icc a b) f F)
    (q : Antiderivative (Icc a b) g G) (h : RI (Icc a b) f t) (k : RI (Icc a b) g u) :
    ∃ v, RI (Icc a b) (f*G) v ∧ RI (Icc a b) (F*g) (F b*G b - F a*G a - v) := by
  obtain ⟨⟨w,r⟩,⟨v,s⟩,d⟩ := exercise_11_10_1_hint p q h k
  have e := endDifference l (s.add r) d
  simp only [Pi.mul_apply] at e
  refine ⟨v,s,?_⟩
  rw [← e,add_sub_cancel_left]; exact r
abbrev IntegrationByParts := @proposition_11_10_1
abbrev exercise_11_10_1 := @proposition_11_10_1
abbrev IntegrateProductRule := @exercise_11_10_1

theorem RI.dropBoth (h : RI (Icc a b) f t) : RI (Ioo a b) f t := by
  rcases lt_or_ge a b with d|d
  · have p := h.restrict boxOO Ioo_subset_Icc_self
    have k := p.join (remark_11_3_8 (subsingleton_singleton (a := b)) f) boxOC (positiveId _)
      (show Ioo a b ∪ {b} = Ioc a b by ext; simp; grind) (by rw [disjoint_left]; simp <;> grind)
    rw [(RI.dropLeft h).unique k,add_zero]; exact p
  rw [Ioo_eq_empty d.not_gt]
  have k := RI.dropLeft h
  rw [Ioc_eq_empty d.not_gt] at k; exact k

theorem p318_l42 (d : Antiderivative (Icc a b) D α) (h : RI (Icc a b) D u)
    (j : Box J) (s : J ⊆ Icc a b) : RI J D (inc α J) := by
  rcases J.eq_empty_or_nonempty with rfl|n
  · rw [inc_empty]; exact remark_11_3_8 subsingleton_empty D
  have e := exercise_11_1_1_hint j n
  rcases e.1.eq_or_lt with u|u
  · have t := e.2.2
    rw [u,Icc_self] at t
    rw [e.value,u,sub_self]; exact remark_11_3_8 (subsingleton_singleton.anti t) _
  have l := hullInside j n s
  have k := h.restrict boxCC l
  have r : RI (Icc (sInf J) (sSup J)) D (α (sSup J) - α (sInf J)) := by
    rw [← theorem_11_9_4 u k (d.segment u l)]; exact k
  rw [e.value]
  rcases e.forms with a|a|a|a
  · exact (congrArg (fun K => RI K D (α (sSup J) - α (sInf J))) a).mpr r
  · exact (congrArg (fun K => RI K D (α (sSup J) - α (sInf J))) a).mpr (RI.dropRight r)
  · exact (congrArg (fun K => RI K D (α (sSup J) - α (sInf J))) a).mpr (RI.dropLeft r)
  exact (congrArg (fun K => RI K D (α (sSup J) - α (sInf J))) a).mpr (RI.dropBoth r)
abbrev IntegralOnOpenOrClosedCell := @p318_l42

theorem productCell (d : Antiderivative (Icc a b) D α) (h : RI (Icc a b) D u)
    (p : Part (Icc a b) P) (q : Flat P f) :
    ∀ J ∈ P, lower id J (f*D) = f (tag J) * inc α J := by
  intro J j
  obtain ⟨c,v⟩ := q J j
  have l := p318_l42 d h (p.cell J j) (p.sub J j)
  rw [cellValue α v]
  exact ((l.scale c).congr (show EqOn (fun x => c*D x) (f*D) J from
    fun x m => by rw [Pi.mul_apply,v x m])).low

theorem p318_l21 (d : Antiderivative (Icc a b) D α) (h : RI (Icc a b) D u)
    (p : Part (Icc a b) P) (q : Flat P f) (k : RI (Icc a b) (f*D) t) :
    t = ∑ J ∈ P, lower id J (f*D) ∧ t = ∑ J ∈ P, f (tag J) * inc α J :=
  ⟨k.sum p,(k.sum p).trans (Finset.sum_congr rfl (productCell d h p q))⟩
abbrev IntegrateEachProductCell := @p318_l21

theorem positiveCC (m : MonotoneOn α (Icc a b)) : PositiveOn α (Icc a b) := by
  intro J j s
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  have v := hullInside j n s
  have e := csInf_le_csSup n j.lo j.hi
  exact sub_nonneg.mpr (m (v (left_mem_Icc.mpr e)) (v (right_mem_Icc.mpr e)) e)

theorem theorem_11_10_2 (m : MonotoneOn α (Icc a b)) (d : Antiderivative (Icc a b) D α)
    (h : RI (Icc a b) D u) (s : PC (Icc a b) f) :
    Has α (Icc a b) f (pc α (Icc a b) f) ∧ RI (Icc a b) (f*D) (pc α (Icc a b) f) := by
  refine ⟨Has.step (positiveCC m) s,?_⟩
  obtain ⟨v,k⟩ := (lemma_11_3_7 s).mul h
  obtain ⟨P,p,q⟩ := s
  have e : v = pc α (Icc a b) f := by
    rw [pc_eq p q]
    exact (p318_l21 d h p q k).2
  rwa [← e]
abbrev StepStieltjesAsDensity := @theorem_11_10_2

theorem p318_l57 (v : Bound I f) (w : Bound I D) : Bound I (f*D) := by
  obtain ⟨M,l,A⟩ := v.pos
  obtain ⟨N,_,B⟩ := w.pos
  refine ⟨M*N,fun x m => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (A x m) (B x m) (abs_nonneg _) l.le
abbrev BoundedDensityProduct := @p318_l57

theorem p319_l09 (m : MonotoneOn α (Icc a b)) (d : Antiderivative (Icc a b) D α)
    (h : RI (Icc a b) D u) (v : Bound (Icc a b) f) {l r : ℝ → ℝ}
    (s : Sandwich (Icc a b) f l r) :
    pc α (Icc a b) l ≤ lower id (Icc a b) (f*D) ∧
    upper id (Icc a b) (f*D) ≤ pc α (Icc a b) r := by
  have w := p318_l57 v h.bound
  have p (x) (j : x ∈ Icc a b) := proposition_10_3_1_inc m (d x j)
  exact ⟨(theorem_11_10_2 m d h s.left).2.le_lower w
    (fun x j => mul_le_mul_of_nonneg_right (s.lo x j) (p x j)),
    (theorem_11_10_2 m d h s.right).2.upper_le w
    (fun x j => mul_le_mul_of_nonneg_right (s.hi x j) (p x j))⟩
abbrev DensityComparisonBeforeIntegrability := @p319_l09

theorem corollary_11_10_3 (m : MonotoneOn α (Icc a b)) (d : Antiderivative (Icc a b) D α)
    (h : RI (Icc a b) D u) (k : Has α (Icc a b) f t) : RI (Icc a b) (f*D) t := by
  have v := p318_l57 k.bound h.bound
  have o := (envelopes boxCC (positiveId _) v).2.2
  have l : t ≤ lower id (Icc a b) (f*D) := by
    apply closeOrder
    intro ε e
    obtain ⟨_,_,s,A,_⟩ := k.approx e
    linarith [(p319_l09 m d h k.bound s).1]
  have r : upper id (Icc a b) (f*D) ≤ t := by
    apply closeOrder
    intro ε e
    obtain ⟨_,_,s,_,B⟩ := k.approx e
    exact (p319_l09 m d h k.bound s).2.trans_lt B
  exact ⟨boxCC,positiveId _,v,le_antisymm (o.trans r) l,le_antisymm r (l.trans o)⟩
abbrev StieltjesAsDensity := @corollary_11_10_3

theorem remark_11_10_4 :
    StieltjesIntegrable jump (Icc (-1) 1) jump ∧ ¬ DifferentiableHere (Icc (-1) 1) jump 0 := by
  refine ⟨p312_l18.2,?_⟩
  rintro ⟨_,h⟩
  exact p312_l18.1 ((withinD h).continuousWithinAt.continuousAt
    (Icc_mem_nhds (by norm_num) zero_lt_one))
abbrev JumpWeightNeedsNoDerivative := remark_11_10_4

end Tao.Analysis1.Chapter11
