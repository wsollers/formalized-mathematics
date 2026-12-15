import Zorich.MathematicalAnalysis1.Chapter06.PanelErrors

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set MeasureTheory intervalIntegral
variable {a b h : ℝ} {f u v w g : ℝ → ℝ} {n : ℕ}

def grid (a h : ℝ) (i : ℕ) := a+i*h

lemma common_sample (C : ContinuousOn g (Icc a b)) (N : 0 < n) (x : ℕ → ℝ)
    (M : ∀ i < n, x i ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, (∑ i ∈ Finset.range n, g (x i)) = n*g ξ := by
  have K := isCompact_Icc.image_of_continuousOn C
  have U : (g '' Icc a b).Nonempty := ⟨_,mem_image_of_mem _ (M 0 N)⟩
  let S := ∑ i ∈ Finset.range n, g (x i)
  have P : 0 < (n:ℝ) := by exact_mod_cast N
  have E : S/n ∈ Icc (sInf (g '' Icc a b)) (sSup (g '' Icc a b)) := by
    constructor
    · rw [le_div_iff₀ P,mul_comm]
      simpa [S] using (Finset.sum_le_sum (s := Finset.range n)
        (fun i hi => csInf_le K.bddBelow (mem_image_of_mem g (M i (Finset.mem_range.mp hi)))))
    rw [div_le_iff₀ P,mul_comm]
    simpa [S] using (Finset.sum_le_sum (s := Finset.range n)
      (fun i hi => le_csSup K.bddAbove (mem_image_of_mem g (M i (Finset.mem_range.mp hi)))))
  obtain ⟨ξ,q,r⟩ := (isPreconnected_Icc.image g C).Icc_subset (K.sInf_mem U) (K.sSup_mem U) E
  exact ⟨ξ,q,by rw [r,mul_div_cancel₀ _ P.ne']⟩

lemma panel_sum (C : ContinuousOn f (Icc a b)) (G : ContinuousOn g (Icc a b))
    (N : 0 < n) (H : 0 < h) (Z : grid a h n = b) (rule : ℝ → ℝ → ℝ) (k : ℝ)
    (P : ∀ s t, a ≤ s → s < t → t ≤ b → t-s = h →
      ∃ ξ ∈ Icc s t, (∫ x in s..t, f x) = rule s t+k*g ξ) :
    ∃ ξ ∈ Icc a b, (∫ x in a..b, f x) =
      (∑ i ∈ Finset.range n, rule (grid a h i) (grid a h (i+1))) + n*k*g ξ := by
  let X := grid a h
  have L (i : ℕ) : a ≤ X i := le_add_of_nonneg_right (by positivity)
  have U (i : ℕ) (hi : i < n) : X (i+1) ≤ b := by
    rw [← Z]; exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show i+1 ≤ n from hi)) H.le) _
  have D (i : ℕ) : X (i+1)-X i = h := by unfold X grid; push_cast; ring
  have V (i : ℕ) : X i < X (i+1) := sub_pos.mp (by rw [D]; exact H)
  choose! x M E using fun i (hi : i < n) => P _ _ (L i) (V i) (U i hi) (D i)
  obtain ⟨ξ,q,F⟩ := common_sample G N x
    (fun i hi => Icc_subset_Icc (L i) (U i hi) (M i hi))
  have T : (∑ i ∈ Finset.range n, ∫ t in X i..X (i+1), f t) = ∫ t in a..b, f t := by
    rw [sum_integral_adjacent_intervals (fun i hi =>
      (C.mono (Icc_subset_Icc (L i) (U i hi))).intervalIntegrable_of_Icc (V i).le)]
    rw [show X n = b from Z,show X 0 = a by simp [X,grid]]
  refine ⟨ξ,q,?_⟩
  rw [← T,Finset.sum_congr rfl (fun i hi => E i (Finset.mem_range.mp hi)),
    Finset.sum_add_distrib,← Finset.mul_sum,F]
  unfold X; ring

lemma left_panel (p : a < b) (D : JetStep f u a b) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) = (b-a)*f a+(b-a)^2/2*u ξ := by
  have C := D.1
  obtain ⟨ξ,q,Z⟩ := kernel_mean p C D.2.1 (fun t => (t-b)*f t) (fun t => (t-b)^2/2)
    (fun t => t-b) (by fun_prop) (by fun_prop) (.inr fun t ht => sub_nonpos.mpr ht.2)
    (fun t ht => by convert ((hasDerivAt_id' t).sub_const b).mul (D.2.2 t ht) using 1 <;> first | rfl | ring)
    (fun t => by convert (((hasDerivAt_id' t).sub_const b).pow 2).div_const 2 using 1 <;> first | rfl | ring)
  exact ⟨ξ,q,by rw [Z]; ring⟩

lemma grid_end (p : a < b) (N : 0 < n) :
    0 < (b-a)/n ∧ grid a ((b-a)/n) n = b ∧ (n:ℝ)*((b-a)/n) = b-a := by
  have k : 0 < (n:ℝ) := by exact_mod_cast N
  have Z := mul_div_cancel₀ (b-a) k.ne'
  exact ⟨div_pos (sub_pos.mpr p) k,by unfold grid; rw [Z]; ring,Z⟩

-- 394:22-29 exercise CompositeLeft | Here the rectangle uses the left endpoint. Average the first derivatives supplied by the triangular kernels.
theorem exercise_6_3_9_e (p : a < b) (N : 0 < n) (D : JetStep f u a b) :
    let h := (b-a)/n
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      h*(∑ i ∈ Finset.range n, f (grid a h i))+u ξ/2*(b-a)*h := by
  intro h
  obtain ⟨H,Z,V⟩ := grid_end p N
  obtain ⟨ξ,q,E⟩ := panel_sum D.1 D.2.1 N H Z (fun s _ => h*f s) (h^2/2)
    (fun s t l m r e => by simpa only [e] using left_panel m (D.restrict l r))
  refine ⟨ξ,q,?_⟩
  rw [E,← Finset.mul_sum]
  change (n:ℝ)*h = b-a at V
  linear_combination (u ξ*h/2)*V

-- 394:30-40 exercise CompositeTrapezoid | Keep the two neighboring copies of each interior ordinate together as a sum of panel pairs. Endpoints occur once.
theorem exercise_6_3_9_f (p : a < b) (N : 0 < n) (D : JetStep f u a b) (A : JetStep u v a b) :
    let h := (b-a)/n
    let y := f ∘ grid a h
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      h/2*(∑ i ∈ Finset.range n, (y i+y (i+1)))-v ξ/12*(b-a)*h^2 := by
  intro h y
  obtain ⟨H,Z,V⟩ := grid_end p N
  obtain ⟨ξ,q,E⟩ := panel_sum D.1 A.2.1 N H Z (fun s t => h/2*(f s+f t)) (-(h^3)/12)
    (by
      intro s t l m r e
      obtain ⟨ξ,q,K⟩ := exercise_6_3_9_c_2 m (D.restrict l r) (A.restrict l r)
      exact ⟨ξ,q,by rw [K,e]; ring⟩)
  refine ⟨ξ,q,?_⟩
  rw [E,← Finset.mul_sum]
  change (n:ℝ)*h = b-a at V
  dsimp only [y,Function.comp_apply,h] at *
  linear_combination -(v ξ*((b-a)/n)^2/12)*V

-- 394:41-55 exercise CompositeSimpson | Write the positive even panel count as 2n. Adjacent pairs give weight four on odd indices and two on interior even indices.
theorem exercise_6_3_9_g (p : a < b) (N : 0 < n) (D : JetStep f u a b)
    (A : JetStep u v a b) (B : JetStep v w a b) (G : JetStep w g a b) :
    let h := (b-a)/(2*n)
    let y := f ∘ grid a h
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) =
      h/3*(∑ i ∈ Finset.range n, (y (2*i)+4*y (2*i+1)+y (2*i+2)))-g ξ/180*(b-a)*h^4 := by
  intro h y
  have k : 0 < (n:ℝ) := by exact_mod_cast N
  have H : 0 < h := div_pos (sub_pos.mpr p) (by positivity)
  have V : (n:ℝ)*(2*h) = b-a := by unfold h; field_simp
  have Z : grid a (2*h) n = b := by unfold grid; rw [V]; ring
  obtain ⟨ξ,q,E⟩ := panel_sum D.1 G.2.1 N (by positivity) Z
    (fun s t => h/3*(f s+4*f ((s+t)/2)+f t)) (-((2*h)^5)/2880)
    (by
      intro s t l m r e
      obtain ⟨ξ,q,K⟩ := exercise_6_3_9_c_3 m (D.restrict l r) (A.restrict l r)
        (B.restrict l r) (G.restrict l r)
      exact ⟨ξ,q,by rw [K,e]; ring⟩)
  have M (i : ℕ) : f (grid a (2*h) i)+4*f ((grid a (2*h) i+grid a (2*h) (i+1))/2)+
      f (grid a (2*h) (i+1)) = y (2*i)+4*y (2*i+1)+y (2*i+2) := by
    dsimp [grid,y]; push_cast; ring_nf
  refine ⟨ξ,q,?_⟩
  simp only [E,M,← Finset.mul_sum]
  linear_combination -(g ξ*h^4/180)*V

abbrev CompositeLeft := @exercise_6_3_9_e
abbrev CompositeTrapezoid := @exercise_6_3_9_f
abbrev CompositeSimpson := @exercise_6_3_9_g
end
end Zorich.MathematicalAnalysis1.Chapter06
