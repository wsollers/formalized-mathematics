import Bartle.RealAnalysis.Chapter05.GaugeExercises

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03
variable {a b c : ℝ} {δ : ℝ → ℝ}

abbrev reachable (δ : ℝ → ℝ) (a b : ℝ) := {x ∈ Icc a b | Admits δ a x}
theorem p159_l15_counterexample :
    let δ : ℝ → ℝ := fun _ => 1
    Gauge δ 0 1 ∧ 0 ∈ Icc 0 (min 1 (0+δ 0)) ∧ ¬ Admits δ 0 0 := by
  refine ⟨fun _ _ => zero_lt_one,by norm_num,?_⟩
  rintro ⟨P,q,_⟩
  exact lt_irrefl _ (chainLt q)

theorem p159_l15_corrected (l : a < b) (h : Gauge δ a b) :
    (∀ x ∈ Ioc a (min b (a+δ a)), Admits δ a x) ∧
    (reachable δ a b).Nonempty ∧ BddAbove (reachable δ a b) ∧ sSup (reachable δ a b) ∈ Ioc a b := by
  have d := h a (left_mem_Icc.mpr l.le)
  have p (x : ℝ) (hx : x ∈ Ioc a (min b (a+δ a))) : Admits δ a x :=
    singleAdmits hx.1 (left_mem_Icc.mpr hx.1.le) (Icc_subset_Icc (by linarith) (le_min_iff.mp hx.2).2)
  have L := lt_min l (lt_add_of_pos_right a d)
  have m : min b (a+δ a) ∈ reachable δ a b := ⟨⟨L.le,min_le_left _ _⟩,p _ ⟨L,le_rfl⟩⟩
  have t : b ∈ upperBounds (reachable δ a b) := fun _ hx => hx.1.2
  exact ⟨p,⟨_,m⟩,⟨_,t⟩,L.trans_le (le_csSup ⟨_,t⟩ m),csSup_le ⟨_,m⟩ t⟩
theorem p159_l20 (l : a < b) (h : Gauge δ a b) : sSup (reachable δ a b) ∈ reachable δ a b := by
  obtain ⟨_,ne,bd,m⟩ := p159_l15_corrected l h
  let u := sSup (reachable δ a b)
  have e : u ∈ Icc a b := ⟨m.1.le,m.2⟩
  have d := h u e
  obtain ⟨v,hv,r⟩ := exists_lt_of_lt_csSup ne (sub_lt_self u d)
  rcases (le_csSup bd hv).eq_or_lt with t|t
  · exact t ▸ hv
  exact ⟨e,glueAdmits hv.2 (singleAdmits t (right_mem_Icc.mpr t.le)
    (Icc_subset_Icc r.le (le_add_of_nonneg_right d.le)))⟩
theorem theorem_5_5_5 (l : a < b) (h : Gauge δ a b) : Admits δ a b := by
  let u := sSup (reachable δ a b)
  have e : u ∈ reachable δ a b := p159_l20 l h
  rcases e.1.2.eq_or_lt with t|t
  · exact t ▸ e.2
  have d := h u e.1
  let w := min b (u+δ u)
  have k : u < w := lt_min t (lt_add_of_pos_right u d)
  have m : w ∈ reachable δ a b :=
    ⟨⟨e.1.1.trans k.le,min_le_left _ _⟩,glueAdmits e.2 (singleAdmits k (left_mem_Icc.mpr k.le)
      (Icc_subset_Icc (sub_le_self u d.le) (min_le_right _ _)))⟩
  exact (k.not_ge (le_csSup (p159_l15_corrected l h).2.2.1 m)).elim

theorem exercise_5_5_8_a (h : ¬ Admits δ a b) :
    ¬ Admits δ a ((a+b)/2) ∨ ¬ Admits δ ((a+b)/2) b :=
  or_iff_not_imp_left.mpr fun p q => h (glueAdmits (not_not.mp p) q)
abbrev Bad (δ : ℝ → ℝ) := {p : ℝ × ℝ // p.1 < p.2 ∧ ¬ Admits δ p.1 p.2}
theorem halveBad (p : Bad δ) : ∃ q : Bad δ, Icc q.val.1 q.val.2 ⊆ Icc p.val.1 p.val.2 ∧
    q.val.2-q.val.1 = (p.val.2-p.val.1)/2 := by
  rcases p with ⟨⟨x,y⟩,h,e⟩
  change x < y at h
  rcases exercise_5_5_8_a (a := x) (b := y) e with r|r
  · exact ⟨⟨(x,(x+y)/2),by dsimp; linarith,r⟩,Icc_subset_Icc le_rfl (by dsimp; linarith),by dsimp; ring⟩
  · exact ⟨⟨((x+y)/2,y),by dsimp; linarith,r⟩,Icc_subset_Icc (by dsimp; linarith) le_rfl,by dsimp; ring⟩
theorem exercise_5_5_8_b (l : a < b) (h : ¬ Admits δ a b) :
    ∃ u v : SeqR, u 0 = a ∧ v 0 = b ∧ (Antitone fun n => Icc (u n) (v n)) ∧
      ∀ n, u n < v n ∧ v n-u n = (b-a)/2^n ∧ ¬ Admits δ (u n) (v n) := by
  choose F S W using (halveBad (δ := δ))
  let z : ℕ → Bad δ := fun n => F^[n] ⟨(a,b),l,h⟩
  have Z (n : ℕ) : z (n+1) = F (z n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n => (z n).val.1,fun n => (z n).val.2,rfl,rfl,antitone_nat_of_succ_le
    (fun n => by dsimp only; rw [Z]; exact S _),fun n => ⟨(z n).property.1,?_,(z n).property.2⟩⟩
  induction n with
  | zero => simp [z]
  | succ n ih => dsimp only at ih ⊢; rw [Z,W,ih,pow_succ]; ring
theorem exercise_5_5_8_c {u v : SeqR} (p : ℕ) (l : u p < v p) (h : ∀ n, c ∈ Icc (u n) (v n))
    (e : v p-u p = (b-a)/2^p) (d : (b-a)/2^p < δ c) :
    Icc (u p) (v p) ⊆ window δ c ∧ Chain (u p) (v p) [⟨u p,v p,c⟩] ∧ Fine δ [⟨u p,v p,c⟩] := by
  have m : Icc (u p) (v p) ⊆ window δ c := Icc_subset_Icc (by linarith [(h p).2]) (by linarith [(h p).1])
  exact ⟨m,.single l (h p),oneFine.mpr m⟩
theorem p159_l09 (l : a < b) (h : Gauge δ a b) : Admits δ a b := by
  by_contra k
  obtain ⟨u,v,L,R,s,W⟩ := exercise_5_5_8_b l k
  obtain ⟨c,_,C⟩ := Chapter02.theorem_2_5_2 u v (fun n => (W n).1.le) s
  have d := h c (by simpa [L,R] using C 0)
  have t : Lim (fun n => (b-a)/2^n) 0 := by
    simpa [div_eq_mul_inv,inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (b-a)
  obtain ⟨p,hp⟩ := (t.eventually (gt_mem_nhds d)).exists
  have q := exercise_5_5_8_c p (W p).1 C (W p).2.1 hp
  exact (W p).2.2 ⟨_,q.2⟩

abbrev DegeneratePrefix := @p159_l15_counterexample
abbrev ReachablePrefix := @p159_l15_corrected
abbrev SupremumReached := @p159_l20
abbrev FinePartitionExistence := @theorem_5_5_5
abbrev BadHalf := @exercise_5_5_8_a
abbrev NestedFailures := @exercise_5_5_8_b
abbrev SingleCommonTag := @exercise_5_5_8_c
abbrev NestedPartitionProof := @p159_l09

end
end Bartle.RealAnalysis.Chapter05
