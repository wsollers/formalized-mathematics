import Bridger.RealAnalysisConstructive.Chapter08.Coefficients

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
open scoped ComplexConjugate

variable {f : ℝ → ℝ} {a b v : ℝ}

lemma negLocal {J} (h : Chapter05.LocalUC f J) : Chapter05.LocalUC (fun x => -f x) J :=
  fun _ i _ j => contUC (ucCont (h i j)).neg
lemma negArea (p : a ≤ b) (h : UC f (Icc a b)) :
    area (fun t => -f t) a b = -area f a b := by
  simpa using areaScale p (ucCont h) (-1)
lemma negStarts (o : a < b) (h : Chapter05.LocalUC f (Ioc a b)) (s : Starts f a b v) :
    Starts (fun x => -f x) a b (-v) := by
  apply s.neg.congr'
  filter_upwards [Ioc_mem_nhdsGT o] with t i
  exact (negArea i.2 (h i ⟨o,le_rfl⟩)).symm
lemma negEnds (o : a < b) (h : Chapter05.LocalUC f (Ico a b)) (s : Ends f a b v) :
    Ends (fun x => -f x) a b (-v) := by
  apply s.neg.congr'
  filter_upwards [Ico_mem_nhdsLT o] with t i
  exact (negArea i.1 (h ⟨le_rfl,o⟩ i)).symm
lemma negCell (p : a ≤ b) (h : CellValue f a b v) : CellValue (fun x => -f x) a b (-v) := by
  rcases h with ⟨u,rfl⟩|⟨o,u,t⟩|⟨o,u,t⟩|⟨c,l,r,u,w,x,y,s,t,e⟩|⟨u,c,i,x,y,s,t,e⟩
  · exact .inl ⟨contUC (ucCont u).neg,(negArea p u).symm⟩
  · exact .inr (.inl ⟨o,negLocal u,negStarts o u t⟩)
  · exact .inr (.inr (.inl ⟨o,negLocal u,negEnds o u t⟩))
  · exact .inr (.inr (.inr (.inl ⟨c,l,r,negLocal u,negLocal w,-x,-y,negEnds l u s,
      negStarts r w t,by linarith⟩)))
  exact .inr (.inr (.inr (.inr ⟨negLocal u,c,i,-x,-y,
    negStarts i.1 (localRestrict u (fun _ j => ⟨j.1,j.2.trans_lt i.2⟩)) s,
    negEnds i.2 (localRestrict u (fun _ j => ⟨i.1.trans_le j.1,j.2⟩)) t,by linarith⟩)))

lemma negWitness (h : RiemannValue f a b v) : RiemannValue (fun x => -f x) a b (-v) := by
  obtain ⟨n,p,w,k,m,rfl⟩ := h
  exact ⟨n,p,fun j => -w j,k,fun j i => negCell (k.2.2 j i) (m j i),
    (Finset.sum_neg_distrib ..).symm⟩

def p297_l03 (f : CF) (k : ℤ) (z : ℂ) :=
  ∃ w, definition_8_2_8 (fun t => f t*E (-k) t) (-π) π w ∧ z = w/(2*π:ℂ)
theorem proposition_8_2_16_cells (f : CF) (k : ℤ) (z : ℂ) :
    p297_l03 f k z ↔ ∃ w, definition_8_2_8 (fun t => f t*conj (E k t)) (-π) π w ∧
      z = w/(2*π:ℂ) := by
  have e (t : ℝ) : E (-k) t = conj (E k t) := by
    simp only [E,Int.cast_neg,neg_mul,corollary_8_2_4,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]; ring
  simp only [p297_l03,e]
theorem p297_l42_cells {n : ℕ} {u v : ℝ}
    (h : RiemannValue (fun t => f t*C n t) (-π) π u)
    (j : RiemannValue (fun t => f t*S n t) (-π) π v) :
    p297_l03 (liftR f) n ((↑(u/π)-↑(v/π)*Complex.I)/2) ∧
    p297_l03 (liftR f) (-(n:ℤ)) ((↑(u/π)+↑(v/π)*Complex.I)/2) := by
  refine ⟨⟨(u:ℂ)-v*Complex.I,?_,by push_cast; ring⟩,
    ⟨(u:ℂ)+v*Complex.I,?_,by push_cast; ring⟩⟩
  · simpa only [definition_8_2_8,Function.comp_def,liftR,E,Int.cast_neg,Int.cast_natCast,
      neg_mul,corollary_8_2_4,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.mul_re,
      Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_sub,neg_zero,mul_neg,C,S]
      using And.intro h (negWitness j)
  simpa only [definition_8_2_8,Function.comp_def,liftR,E,neg_neg,Int.cast_natCast,
    corollary_8_2_4,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,
    zero_add,add_zero,sub_zero,C,S] using And.intro h j
theorem proposition_8_2_11_cells {n : ℕ} {u v : ℝ}
    (h : RiemannValue (fun t => f t*C n t) (-π) π u)
    (j : RiemannValue (fun t => f t*S n t) (-π) π v) :
    ∃ z w, p297_l03 (liftR f) n z ∧ p297_l03 (liftR f) (-(n:ℤ)) w ∧
      ∀ x, z*E n x + w*E (-(n:ℤ)) x = ↑(u/π*C n x + v/π*S n x) := by
  obtain ⟨l,r⟩ := p297_l42_cells h j
  refine ⟨_,_,l,r,fun x => ?_⟩
  simp only [E,Int.cast_neg,Int.cast_natCast,neg_mul,corollary_8_2_4,cos_neg,sin_neg,C,S]
  push_cast; ring_nf; simp [Complex.I_sq] <;> ring

abbrev WitnessedCoefficient := @p297_l03
abbrev PairedCellValues := @p297_l42_cells
abbrev FormalCellPair := @proposition_8_2_11_cells

abbrev WitnessedCharacterProjection := @proposition_8_2_16_cells

end
end Bridger.RealAnalysisConstructive.Chapter08
