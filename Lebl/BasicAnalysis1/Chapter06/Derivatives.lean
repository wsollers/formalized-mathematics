import Lebl.BasicAnalysis1.Chapter06.Interchange
import Lebl.BasicAnalysis1.Chapter04.Oscillation

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter04 Chapter05
open scoped Topology
variable {I : Set ℝ} {F D : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b c x y d : ℝ}

theorem derivativeControl (s : I.OrdConnected) (h : DerivativesOn f g I)
    (p : 0 ≤ d) (w : ∀ z ∈ I, |g z| ≤ d) : Chapter03.SlopeBound f I d := by
  have u (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (e : x < y) :
      |f y-f x| ≤ d*|y-x| := by
    obtain ⟨z,_,hz,k⟩ := segmentIncrement s h hx hy e
    rw [k,abs_mul]
    exact mul_le_mul_of_nonneg_right (w z hz) (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with i|rfl|i
  · rw [abs_sub_comm,abs_sub_comm x]; exact u x y hx hy i
  · simp
  · exact u y x hy hx i

theorem derivativeTails (s : I.OrdConnected) (h : ∀ n, DerivativesOn (F n) (D n) I)
    (t : UC D g I) (p : 0 < d) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, Chapter03.SlopeBound (fun x => F n x-F m x) I d := by
  obtain ⟨N,w⟩ := p229_l35.mp t _ (half_pos p)
  refine ⟨N,fun n hn m hm => derivativeControl (g := fun x => D n x-D m x) s
    (fun x hx => (h n x hx).sub (h m x hx)) p.le (fun z hz => ?_)⟩
  have q := abs_sub_le (D n z) (g z) (D m z)
  rw [abs_sub_comm (g z)] at q
  linarith [w n hn z hz,w m hm z hz]

theorem anchoredTail (s : I.OrdConnected) (h : ∀ n, DerivativesOn (F n) (D n) I)
    (t : UC D g I) (hc : c ∈ I) (k : conv (fun n => F n c)) {ε R : ℝ} (p : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ I, |x-c| ≤ R → |F n x-F m x| ≤ ε := by
  obtain ⟨d,hd,q⟩ := smallProduct R (half_pos p)
  obtain ⟨N,w⟩ := derivativeTails s h t hd
  obtain ⟨M,z⟩ := definition_2_4_1.mp (theorem_2_4_5.mpr k) _ (half_pos p)
  refine ⟨max N M,fun n hn m hm x hx i => ?_⟩
  obtain ⟨l,r⟩ := max_le_iff.mp hn
  obtain ⟨j,u⟩ := max_le_iff.mp hm
  have v := abs_sub_le (F n x-F m x) (F n c-F m c) 0
  simp only [sub_zero] at v
  linarith [w n l m j x hx c hc,z n r m u,mul_le_mul_of_nonneg_left i hd.le]

theorem passDeriv (s : I.OrdConnected) (h : ∀ n, DerivativesOn (F n) (D n) I)
    (t : UC D g I) (k : PW F f I) : DerivativesOn f g I := by
  intro x hx
  apply Chapter04.definition_4_1_1.mpr
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨N,w⟩ := derivativeTails s h t (show 0 < ε/4 by positivity)
  obtain ⟨M,z⟩ := p229_l35.mp t (ε/4) (by positivity)
  let n := max N M
  have a := Chapter04.definition_4_1_1.mp (h n x hx)
  filter_upwards [eventually_mem_nhdsWithin,
    Metric.tendsto_nhds.mp a (ε/4) (by positivity)] with y hy iy
  have u : |(F n y-f y)-(F n x-f x)| ≤ ε/4*|y-x| := by
    apply le_of_tendsto (((tendsto_const_nhds.sub (k y hy.1)).sub
      (tendsto_const_nhds.sub (k x hx))).abs)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact w n (le_max_left ..) m hm y hy.1 x hx
  have j : y ≠ x := hy.2
  have r : |(F n y-F n x)/(y-x)-(f y-f x)/(y-x)| ≤ ε/4 := by
    rw [← sub_div,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr j))]
    rw [show F n y - F n x - (f y - f x) = F n y - f y - (F n x - f x) by ring]
    exact u
  rw [Real.dist_eq] at iy ⊢
  have m := abs_lt.mp (z n (le_max_right ..) x hx)
  obtain ⟨l,b⟩ := abs_le.mp r
  obtain ⟨v,o⟩ := abs_lt.mp iy
  exact abs_lt.mpr ⟨by linarith [m.1],by linarith [m.2]⟩

theorem p239_l24_counterexample :
    ∃ (F D : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, DerivativesOn (F n) (D n) (Icc (-1) 1)) ∧
      conv (fun n => F n 0) ∧ UC D g (Icc (-1) 1) ∧
      ¬∃ f, UC F f (Icc (-1) 1) ∧ COne f g (-1) 1 := by
  refine ⟨fun _ => Chapter04.ripple,fun _ => deriv Chapter04.ripple,deriv Chapter04.ripple,
    fun _ x _ => (example_4_2_12.1 x).hasDerivAt.hasDerivWithinAt,
    ⟨_,tendsto_const_nhds⟩,p229_l35.mpr ?_,?_⟩
  · exact fun _ p => ⟨0,fun _ _ _ _ => by simpa using p⟩
  · rintro ⟨_,_,k⟩
    exact p169_l43.1 (k.2 0 (by norm_num))
abbrev DerivativeContinuityCannotBeDropped := p239_l24_counterexample

theorem p239_l24_corrected (s : I.OrdConnected) (h : ∀ n, DerivativesOn (F n) (D n) I)
    (t : UC D g I) (hc : c ∈ I) (k : conv (fun n => F n c)) :
    ∃ f, PW F f I ∧ DerivativesOn f g I ∧
      ∀ a b, UC F f (I ∩ Icc a b) := by
  have e : ∀ x, ∃ v, x ∈ I → Lim (fun n => F n x) v := by
    intro x
    by_cases hx : x ∈ I
    · have q : CauchySeq (fun n => F n x) := by
        refine definition_2_4_1.mpr fun ε p => ?_
        obtain ⟨N,w⟩ := anchoredTail s h t hc k (R := |x-c|) (half_pos p)
        exact ⟨N,fun n hn m hm => (w n hn m hm x hx le_rfl).trans_lt (half_lt_self p)⟩
      obtain ⟨v,r⟩ := theorem_2_4_5.mp q
      exact ⟨v,fun _ => r⟩
    exact ⟨0,fun j => (hx j).elim⟩
  choose f hf using e
  have l : PW F f I := fun x hx => hf x hx
  refine ⟨f,l,passDeriv s h t l,fun a b => p229_l35.mpr fun ε p => ?_⟩
  obtain ⟨N,w⟩ := anchoredTail s h t hc k (R := max (c-a) (b-c)) (half_pos p)
  refine ⟨N,fun n hn x hx => lt_of_le_of_lt ?_ (half_lt_self p)⟩
  apply le_of_tendsto (tendsto_const_nhds.sub (l x hx.1)).abs
  filter_upwards [eventually_ge_atTop N] with m hm
  exact w n hn m hm x hx.1 (abs_le.mpr
    ⟨by linarith [hx.2.1,le_max_left (c-a) (b-c)],by linarith [hx.2.2,le_max_right (c-a) (b-c)]⟩)
abbrev DerivativeLimitWithoutContinuity := @p239_l24_corrected

theorem p240_l03 (s : I.OrdConnected) (h : DerivativesOn f g I) (k : ContinuousOn g I)
    (hc : c ∈ I) (hx : x ∈ I) : f x = f c + area g c x := by
  have v {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (e : u ≤ v) : area g u v = f v-f u :=
    theorem_5_3_1 (onSegment h (s.out hu hv)).1 (onSegment h (s.out hu hv)).2
      (lemma_5_2_7 e (k.mono (s.out hu hv)))
  rcases le_total c x with e|e
  · rw [v hc hx e]; ring
  · rw [(p188_l49 g c x).1,v hx hc e]; ring
abbrev AnchoredPrimitiveFormula := @p240_l03

theorem p240_l15 (s : I.OrdConnected) (t : UC D g I) (w : ∀ n, ContinuousOn (D n) I)
    (hc : c ∈ I) (hx : x ∈ I) : Lim (fun n => area (D n) c x) (area g c x) := by
  rcases le_total c x with e|e
  · have j := s.out hc hx
    exact (theorem_6_2_4 (fun n => lemma_5_2_7 e ((w n).mono j)) (t.mono j)).2
  have j := s.out hx hc
  have l := (theorem_6_2_4 (fun n => lemma_5_2_7 e ((w n).mono j)) (t.mono j)).2.neg
  rw [(p188_l49 g c x).1]
  exact l.congr' (Eventually.of_forall fun n => (p188_l49 (D n) c x).1.symm)
abbrev OrientedPrimitiveConvergence := @p240_l15

theorem p240_l32 (s : I.OrdConnected) (bnd : I ⊆ Icc a b)
    {u v : ℝ → ℝ} (h : DerivativesOn f g I) (k : DerivativesOn u v I)
    (hc : c ∈ I) (hx : x ∈ I) (p : 0 ≤ d) (t : ∀ z ∈ I, |g z-v z| ≤ d) :
    |f x-u x| ≤ |f c-u c| + d*(b-a) := by
  have l := derivativeControl s (f := fun x => f x-u x) (g := fun x => g x-v x)
    (fun z hz => (h z hz).sub (k z hz)) p t x hx c hc
  have m : |x-c| ≤ b-a := abs_le.mpr
    ⟨by linarith [(bnd hx).1,(bnd hc).2],by linarith [(bnd hx).2,(bnd hc).1]⟩
  have q := abs_sub_le (f x-u x) (f c-u c) 0
  simp only [sub_zero] at q
  linarith [mul_le_mul_of_nonneg_left m p]
abbrev AnchorPlusDerivativeError := @p240_l32

theorem p240_l135 (s : I.OrdConnected) (h : ∀ n, DerivativesOn (F n) (D n) I)
    (w : ∀ n, ContinuousOn (D n) I) (t : UC D g I) (hc : c ∈ I) (k : conv (fun n => F n c)) :
    ∃ f, PW F f I ∧ DerivativesOn f g I ∧ ContinuousOn g I ∧
      ∀ x ∈ I, f x = f c + area g c x := by
  obtain ⟨f,v,d,_⟩ := p239_l24_corrected s h t hc k
  have j := theorem_6_2_2 w t
  exact ⟨f,v,d,j,fun _ hx => p240_l03 s d j hc hx⟩
abbrev UnboundedIntervalDerivativeLimit := @p240_l135

theorem theorem_6_2_10 (s : I.OrdConnected) (bnd : I ⊆ Icc a b)
    (h : ∀ n, DerivativesOn (F n) (D n) I) (w : ∀ n, ContinuousOn (D n) I)
    (t : UC D g I) (hc : c ∈ I) (k : conv (fun n => F n c)) :
    ∃ f, UC F f I ∧ DerivativesOn f g I ∧ ContinuousOn g I := by
  obtain ⟨f,_,d,u⟩ := p239_l24_corrected s h t hc k
  exact ⟨f,(u a b).mono (fun _ hx => ⟨hx,bnd hx⟩),d,theorem_6_2_2 w t⟩
abbrev AnchoredUniformDerivativeLimit := @theorem_6_2_10

theorem p240_l136 :
    (∀ n x, HasDerivAt (fun x : ℝ => x / idx n) (reciprocal n) x) ∧
    UC (fun n _ => reciprocal n) (fun _ => 0) (univ : Set ℝ) ∧
    PW (fun n x => x / idx n) (fun _ => 0) (univ : Set ℝ) ∧
    ¬UC (fun n x => x / idx n) (fun _ => 0) (univ : Set ℝ) := by
  refine ⟨fun n x => (hasDerivAt_id' x).div_const _,uniformMajorant example_2_1_4
    (fun n _ _ => by simp [abs_of_pos (recPos n), abs_of_pos (idxPos n)]),fun x _ => ?_,?_⟩
  · simpa [div_eq_mul_inv,reciprocal] using example_2_1_4.const_mul x
  · intro h
    obtain ⟨n,w⟩ := p229_l35.mp h 1 one_pos
    simpa [(idxPos n).ne'] using w n le_rfl (idx n) trivial
abbrev LinearEscapeAtInfinity := p240_l136

def p243_l41 (a b : ℝ) (f g : ℝ → ℝ) := supN (Icc a b) f + supN (Icc a b) g
abbrev COneNorm := p243_l41
theorem exercise_6_2_7 (e : a ≤ b) (h : ∀ n, COne (F n) (D n) a b)
    (k : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, ∀ m ≥ M,
      p243_l41 a b (fun x => F n x-F m x) (fun x => D n x-D m x) < ε) :
    ∃ f g, UC F f (Icc a b) ∧ COne f g a b := by
  have i (n) := boundRI (lemma_5_2_7 e (h n).cont)
  have j (n) := boundRI (lemma_5_2_7 e (h n).2)
  have u : definition_6_1_12 F (Icc a b) := by
    intro ε p; obtain ⟨M,w⟩ := k ε p
    exact ⟨M,fun n hn m hm => (le_add_of_nonneg_right (normNonneg ((j n).sub (j m)))).trans_lt
      (w n hn m hm)⟩
  have v : definition_6_1_12 D (Icc a b) := by
    intro ε p; obtain ⟨M,w⟩ := k ε p
    exact ⟨M,fun n hn m hm => (le_add_of_nonneg_left (normNonneg ((i n).sub (i m)))).trans_lt
      (w n hn m hm)⟩
  obtain ⟨f,t⟩ := (proposition_6_1_13 i).mp u
  obtain ⟨g,z⟩ := (proposition_6_1_13 j).mp v
  exact ⟨f,g,t,passDeriv ordConnected_Icc (fun n => (h n).1) z (proposition_6_1_7 t),
    theorem_6_2_2 (fun n => (h n).2) z⟩
abbrev COneCauchyLimit := @exercise_6_2_7

end Lebl.BasicAnalysis1.Chapter06
