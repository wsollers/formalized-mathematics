import Lebl.BasicAnalysis1.Chapter04.Peano

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Chapter03
open scoped Topology
variable {a b c D : ℝ} {f F : ℝ → ℝ} {n : ℕ}

def p174_l07 (f : ℝ → ℝ) (c : ℝ) :=
  ∃ δ > 0, ∀ x ∈ Ioo (c-δ) (c+δ) \ {c}, f c < f x
abbrev StrictRelativeMin := p174_l07

def p174_l09 (f : ℝ → ℝ) (c : ℝ) :=
  ∃ δ > 0, ∀ x ∈ Ioo (c-δ) (c+δ) \ {c}, f x < f c
abbrev StrictRelativeMax := p174_l09

theorem p175_l29 (hc : c ∈ Ioo a b) (df : HasDerivWithinAt F D (Ioo a b) c)
    (z : F c = 0) (p : 0 < D) :
    ∃ δ > 0, Ioo (c-δ) (c+δ) ⊆ Ioo a b ∧
      ∀ x ∈ Ioo (c-δ) (c+δ) \ {c}, 0 < F x*(x-c) := by
  obtain ⟨δ,k,m,l,r⟩ := exercise_4_1_16 hc df z p
  refine ⟨δ,k,m,fun x hx => ?_⟩
  rcases (show x ≠ c from hx.2).lt_or_gt with lt|lt
  · exact mul_pos_of_neg_of_neg (l x ⟨hx.1.1,lt⟩) (sub_neg.mpr lt)
  exact mul_pos (r x ⟨lt,hx.1.2⟩) (sub_pos.mpr lt)
abbrev SecondSlopeFromDifferenceLimit := @p175_l29

theorem exercise_4_3_11 (hc : c ∈ Ioo a b) (d : DerivativesOn f F (Ioo a b))
    (z : F c = 0) (df : HasDerivWithinAt F D (Ioo a b) c) (p : 0 < D) :
    StrictRelativeMin f c := by
  obtain ⟨δ,h,m,w⟩ := p175_l29 hc df z p
  have u : c ∈ Ioo (c-δ) (c+δ) := ⟨sub_lt_self _ h,lt_add_of_pos_right _ h⟩
  refine ⟨δ,h,fun x hx => ?_⟩
  rcases (show x ≠ c from hx.2).lt_or_gt with lt|lt
  · obtain ⟨y,t,_,e⟩ := segmentIncrement ordConnected_Ioo d (m hx.1) hc lt
    have s := w y ⟨ordConnected_Ioo.out hx.1 u (Ioo_subset_Icc_self t),t.2.ne⟩
    have q : F y < 0 := by nlinarith [t.2]
    linarith [mul_neg_of_neg_of_pos q (sub_pos.mpr lt)]
  · obtain ⟨y,t,_,e⟩ := segmentIncrement ordConnected_Ioo d hc (m hx.1) lt
    have s := w y ⟨ordConnected_Ioo.out u hx.1 (Ioo_subset_Icc_self t),t.1.ne'⟩
    have q : 0 < F y := by nlinarith [t.1]
    linarith [mul_pos q (sub_pos.mpr lt)]
abbrev SecondDerivativeOnlyAtCenter := @exercise_4_3_11

private theorem leadingSign (hn : 0 < n) (hc : c ∈ Ioo a b)
    (d : ContDiffOn ℝ n f (Ioo a b))
    (z : ∀ k : ℕ, 0 < k → k < n → iteratedDerivWithin k f (Ioo a b) c = 0)
    (e : iteratedDerivWithin n f (Ioo a b) c = D) (nz : D ≠ 0) :
    ∃ δ > 0, ∀ x ∈ Ioo (c-δ) (c+δ) \ {c}, 0 < D*(f x-f c)*(x-c)^n := by
  cases n with
  | zero => omega
  | succ n =>
    have t := coefficientLimit (n := n) (f := f) ordConnected_Ioo hc
      ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
        isOpen_Ioo.uniqueDiffOn).mp d).2
    have flat (x) : taylorWithinEval f n (Ioo a b) c x = f c := by
      rw [definition_4_3_1,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
      · simp
      intro k hk u
      simp [z k (Nat.pos_of_ne_zero u) (Finset.mem_range.mp hk)]
    simp only [Remainder,p172_l19,flat,e] at t
    have q := (tendsto_const_nhds (x := D)).mul t
    have pos : 0 < D*(D/((n+1).factorial:ℝ)) := by
      rw [← mul_div_assoc,← sq]; positivity
    have r := eventually_nhdsWithin_iff.mp (q.eventually (lt_mem_nhds pos))
    obtain ⟨δ,k,s⟩ := Metric.eventually_nhds_iff.mp (r.and (isOpen_Ioo.eventually_mem hc))
    refine ⟨δ,k,fun x hx => ?_⟩
    obtain ⟨u,v⟩ := s (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;>
      linarith [hx.1.1,hx.1.2])
    have w : 0 < D*((f x-f c)/(x-c)^(n+1)) := u ⟨v,hx.2⟩
    rw [← mul_div_assoc,div_pos_iff] at w
    exact w.elim (fun p => mul_pos p.1 p.2) (fun p => mul_pos_of_neg_of_neg p.1 p.2)

theorem exercise_4_3_10_a (odd : Odd n) (hc : c ∈ Ioo a b)
    (d : ContDiffOn ℝ n f (Ioo a b))
    (z : ∀ k : ℕ, 0 < k → k < n → iteratedDerivWithin k f (Ioo a b) c = 0)
    (nz : iteratedDerivWithin n f (Ioo a b) c ≠ 0) :
    ¬ IsLocalMinOn f (Ioo a b) c ∧ ¬ IsLocalMaxOn f (Ioo a b) c := by
  obtain ⟨δ,k,s⟩ := leadingSign (show 0 < n by obtain ⟨k,rfl⟩ := odd; omega) hc d z rfl nz
  have both (ε : ℝ) (hε : 0 < ε) :
      ∃ l r, l ∈ Ioo a b ∧ r ∈ Ioo a b ∧ |l-c| < ε ∧ |r-c| < ε ∧
        (f l < f c ∧ f c < f r ∨ f r < f c ∧ f c < f l) := by
    obtain ⟨u,v,m,_,_⟩ := p162_l40 hc (lt_min k hε)
    obtain ⟨⟨hu,l,r⟩,⟨hv,o,p⟩⟩ := m 0
    have a₁ := min_le_left δ ε
    have a₂ := min_le_right δ ε
    have s₁ := s (u 0) ⟨⟨by linarith,by linarith⟩,l.ne'⟩
    have s₂ := s (v 0) ⟨⟨by linarith,by linarith⟩,p.ne⟩
    have pl := pow_pos (sub_pos.mpr l) n
    have pr := odd.pow_neg_iff.mpr (sub_neg.mpr p)
    refine ⟨v 0,u 0,hv,hu,abs_lt.mpr ⟨by linarith,by linarith⟩,
      abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
    have h₁ := (mul_pos_iff.mp s₁).resolve_right (fun v => pl.not_gt v.2)
    have h₂ := (mul_pos_iff.mp s₂).resolve_left (fun v => pr.not_gt v.2)
    rcases nz.lt_or_gt with hn|hn
    · right; constructor <;> nlinarith [h₁.1,h₂.1]
    · left; constructor <;> nlinarith [h₁.1,h₂.1]
  constructor
  · intro m
    obtain ⟨ε,h,w⟩ := (definition_4_2_1 hc).2.mp m
    obtain ⟨l,r,ml,mr,sl,sr,e⟩ := both ε h
    exact e.elim (fun v => v.1.not_ge (w l ml sl)) (fun v => v.1.not_ge (w r mr sr))
  · intro m
    obtain ⟨ε,h,w⟩ := (definition_4_2_1 hc).1.mp m
    obtain ⟨l,r,ml,mr,sl,sr,e⟩ := both ε h
    exact e.elim (fun v => v.2.not_ge (w r mr sr)) (fun v => v.2.not_ge (w l ml sl))
abbrev OddLeadingDerivativeCrosses := @exercise_4_3_10_a

theorem exercise_4_3_10_b (hn : 0 < n) (even : Even n) (hc : c ∈ Ioo a b)
    (d : ContDiffOn ℝ n f (Ioo a b))
    (z : ∀ k : ℕ, 0 < k → k < n → iteratedDerivWithin k f (Ioo a b) c = 0) :
    (0 < iteratedDerivWithin n f (Ioo a b) c → StrictRelativeMin f c) ∧
    (iteratedDerivWithin n f (Ioo a b) c < 0 → StrictRelativeMax f c) := by
  constructor
  · intro h
    obtain ⟨δ,k,s⟩ := leadingSign hn hc d z rfl h.ne'
    refine ⟨δ,k,fun x m => ?_⟩
    have w := (mul_pos_iff.mp (s x m)).resolve_right
      (fun u => (even.pow_nonneg (x-c)).not_gt u.2)
    exact sub_pos.mp ((mul_pos_iff.mp w.1).resolve_right (fun u => h.not_gt u.1)).2
  · intro h
    obtain ⟨δ,k,s⟩ := leadingSign hn hc d z rfl h.ne
    refine ⟨δ,k,fun x m => ?_⟩
    have w := (mul_pos_iff.mp (s x m)).resolve_right
      (fun u => (even.pow_nonneg (x-c)).not_gt u.2)
    exact sub_neg.mp ((mul_pos_iff.mp w.1).resolve_left (fun u => h.not_gt u.1)).2
abbrev EvenLeadingDerivativeExtrema := @exercise_4_3_10_b

theorem p174_l15 (hc : c ∈ Ioo a b) (h : ContDiffOn ℝ 2 f (Ioo a b))
    (z : iteratedDerivWithin 1 f (Ioo a b) c = 0)
    (p : 0 < iteratedDerivWithin 2 f (Ioo a b) c) :
    ∃ δ > 0, Ioo (c-δ) (c+δ) ⊆ Ioo a b ∧
      ∀ x ∈ Ioo (c-δ) (c+δ) \ {c}, ∃ y, Between c x y ∧
        0 < iteratedDerivWithin 2 f (Ioo a b) y ∧
        f x = f c + iteratedDerivWithin 2 f (Ioo a b) y / 2 * (x-c)^2 := by
  obtain ⟨t,d⟩ := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (n := 2) isOpen_Ioo.uniqueDiffOn).mp h
  have u := ((t 2 le_rfl c hc).continuousAt (isOpen_Ioo.mem_nhds hc)).eventually (lt_mem_nhds p)
  obtain ⟨δ,hδ,r⟩ := Metric.eventually_nhds_iff.mp (u.and (isOpen_Ioo.eventually_mem hc))
  have s (x) (m : x ∈ Ioo (c-δ) (c+δ)) :=
    r (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [m.1,m.2])
  refine ⟨δ,hδ,fun x m => (s x m).2,fun x m => ?_⟩
  have ne : x ≠ c := m.2
  obtain ⟨y,k,e⟩ := lagrange (n := 1) (f := f) ordConnected_Ioo
    (fun i hi => d i (by omega)) (t 1 (by decide)) ((d 1 (by decide)).mono interior_subset)
    hc (show x ∈ Ioo a b \ {c} from ⟨(s x m.1).2,ne⟩)
  have yc := k.inside ordConnected_Ioo
    (show c ∈ Ioo (c-δ) (c+δ) from ⟨sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩) m.1
  refine ⟨y,k,(s y yc).1,?_⟩
  have w := (div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr ne))).mp e
  have flat : taylorWithinEval f 1 (Ioo a b) c x = f c := by
    rw [taylorStep f 0]; simp [z]
  simp only [Remainder,p172_l19,flat] at w
  norm_num [Nat.factorial] at w
  linarith
abbrev PositiveCurvatureTaylorWitness := @p174_l15

theorem proposition_4_3_3 (hc : c ∈ Ioo a b) (h : ContDiffOn ℝ 2 f (Ioo a b))
    (z : iteratedDerivWithin 1 f (Ioo a b) c = 0)
    (p : 0 < iteratedDerivWithin 2 f (Ioo a b) c) : StrictRelativeMin f c := by
  obtain ⟨δ,hδ,_,w⟩ := p174_l15 hc h z p
  refine ⟨δ,hδ,fun x m => ?_⟩
  obtain ⟨y,_,k,e⟩ := w x m
  rw [e]
  exact lt_add_of_pos_right _ (mul_pos (half_pos k)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (show x ≠ c from m.2))))
abbrev PositiveSecondDerivativeTest := @proposition_4_3_3

end Lebl.BasicAnalysis1.Chapter04
