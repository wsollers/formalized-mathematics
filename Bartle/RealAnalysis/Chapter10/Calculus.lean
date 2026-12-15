import Bartle.RealAnalysis.Chapter10.Oscillation
import Bartle.RealAnalysis.Chapter05.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Filter Topology
open scoped Classical
variable {a b c d x y L K : ℝ} {f g F H φ v : ℝ → ℝ} {E U : Set ℝ}

theorem onOrdered (l : a ≤ b) (h : E.Countable) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x) : HasG f a b (F b-F a) := by
  rcases l.eq_or_lt with rfl|l
  · simpa using selfG f a
  exact theorem_10_1_9 l h C D

theorem ftcPair (h : E.Countable) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x)
    (i : x ∈ Icc a b) (j : y ∈ Icc a b) : GO f x y ∧ GI f x y = F y-F x := by
  have m : min x y ≤ max x y := min_le_max
  have z := Icc_subset_Icc (le_min i.1 j.1) (max_le i.2 j.2)
  have A := onOrdered m h (C.mono z) (f := f) fun t ht n => (D t (z ht) n).mono z
  refine ⟨⟨_,A⟩,?_⟩
  rcases le_total x y with l|l
  · simpa [min_eq_left l,max_eq_right l] using A.val m
  rw [giRev]; simpa [min_eq_right l,max_eq_left l] using congrArg Neg.neg (A.val m)

theorem theorem_10_1_12 (l : c < d) (C : ContinuousOn F (Icc a b)) (P : ContinuousOn φ (Icc c d))
    (m : MapsTo φ (Icc c d) (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x)
    (Q : ∀ t ∈ Icc c d, t ∉ U → HasDerivWithinAt φ (v t) (Icc c d) t)
    (h : ((Icc c d ∩ φ ⁻¹' E) ∪ U).Countable) :
    (∀ x ∈ φ '' Icc c d, ∀ y ∈ φ '' Icc c d, GO f x y ∧ GI f x y = F y-F x) ∧
    HasG (fun t => f (φ t)*v t) c d (F (φ d)-F (φ c)) ∧
    GI (fun t => f (φ t)*v t) c d = GI f (φ c) (φ d) := by
  have A : HasG (fun t => f (φ t)*v t) c d (F (φ d)-F (φ c)) := by
    apply theorem_10_1_9 l h (C.comp P m)
    intro t i j
    exact theorem_6_1_6 m (Q t i (fun n => j (.inr n))) (D _ (m i) fun n => j (.inl ⟨i,n⟩))
  have T : (E ∩ φ '' Icc c d).Countable := by
    apply (h.image φ).mono; rintro _ ⟨e,t,i,rfl⟩; exact ⟨t,.inl ⟨i,e⟩,rfl⟩
  have O := (isPreconnected_Icc.image φ P).ordConnected
  have B (x) (i : x ∈ φ '' Icc c d) (y) (j : y ∈ φ '' Icc c d) : GO f x y ∧ GI f x y = F y-F x := by
    have s : Icc (min x y) (max x y) ⊆ φ '' Icc c d := O.uIcc_subset i j
    have w := s.trans m.image_subset
    exact ftcPair T (C.mono w) (fun t k n => (D _ (w k) fun e => n ⟨e,s k⟩).mono w)
      (left_mem_uIcc) (right_mem_uIcc)
  exact ⟨B,A,(A.val l.le).trans (B _ (mem_image_of_mem _ (left_mem_Icc.mpr l.le)) _
    (mem_image_of_mem _ (right_mem_Icc.mpr l.le))).2.symm⟩

theorem p295_l57 (l : c < d) (m : MapsTo φ (Icc c d) (Icc a b)) (D : Relative F f (Icc a b))
    (Q : Relative φ v (Icc c d)) : HasG (fun t => f (φ t)*v t) c d (GI f (φ c) (φ d)) := by
  obtain ⟨_,A,B⟩ := theorem_10_1_12 (U := ∅) (E := ∅) l
    (fun t i => (D t i).continuousWithinAt) (fun t i => (Q t i).continuousWithinAt) m
    (fun t i _ => D t i) (fun t i _ => Q t i) (by simp)
  rwa [← B,A.val l.le]

theorem HasG.cancelLeft (h : HasG (fun x => f x+g x) a b L) (k : HasG f a b K) :
    HasG g a b (L-K) := by simpa using h.sub k

theorem HasG.cancelRight (h : HasG (fun x => f x+g x) a b L) (k : HasG g a b K) :
    HasG f a b (L-K) := by simpa using h.sub k

theorem theorem_10_1_15 (l : a < b) (D : Relative F f (Icc a b)) (Q : Relative H g (Icc a b)) :
    (G (fun t => f t*H t) a b ↔ G (fun t => F t*g t) a b) ∧
    (G (fun t => F t*g t) a b → HasG (fun t => f t*H t) a b
      (F b*H b-F a*H a-GI (fun t => F t*g t) a b)) := by
  have A : HasG (fun t => f t*H t+F t*g t) a b (F b*H b-F a*H a) :=
    theorem_10_1_9 (F := fun t => F t*H t) l countable_empty
      (fun t i => ((D t i).mul (Q t i)).continuousWithinAt) (fun t i _ => (D t i).mul (Q t i))
  exact ⟨⟨fun ⟨_,h⟩ => ⟨_,A.cancelLeft h⟩,fun ⟨_,h⟩ => ⟨_,A.cancelRight h⟩⟩,
    fun h => A.cancelRight (h.val l.le)⟩

theorem theorem_10_1_16 (l : a < b) {D : Jet} {n : ℕ} (h : p196_l03 D (n+1) (Icc a b)) :
    G (fun x => D (n+1) x*(b-x)^n) a b ∧
    D 0 b = p196_l21 D n a b + 1/n.factorial*GI (fun x => D (n+1) x*(b-x)^n) a b := by
  induction n with
  | zero =>
    have A := theorem_10_1_9 (f := D 1) (F := D 0) l countable_empty
      (fun x i => (h 0 (by decide) x i).continuousWithinAt) (fun x i _ => h 0 (by decide) x i)
    exact ⟨by simpa using (show G (D 1) a b from ⟨_,A⟩),by simp [p196_l21,A.val l.le]⟩
  | succ n ih =>
    obtain ⟨C,k⟩ := ih (fun i hi => h i (by omega))
    let g x := -((n:ℝ)+1)*(b-x)^n
    have V := ((C.val l.le).scale (-((n:ℝ)+1))).congr (g := fun x => D (n+1) x*g x)
      (fun x _ => by unfold g; ring)
    have H := (theorem_10_1_15 l (h (n+1) (by omega)) (H := fun x => (b-x)^(n+1)) (g := g)
      (fun x _ => (p229_l24_corrected n b x).hasDerivWithinAt)).2 ⟨_,V⟩
    refine ⟨⟨_,H⟩,?_⟩
    rw [H.val l.le,V.val l.le,k,p196_l21,p196_l21,Finset.sum_range_succ (n := n+1),Nat.factorial_succ,
      sub_self,zero_pow (Nat.succ_ne_zero n)]
    push_cast; field_simp; ring

/-- Summation by parts on the tagged chain, with the variation telescoped. -/
theorem weighted {P : Panels} (p : Chain a b P) (m : MonotoneOn g (Icc a b))
    (M r : ℝ) (h : ∀ t ∈ Icc a b, |g t| ≤ M) (q : ∀ t ∈ Icc a b, |F t| ≤ r)
    {B : ℝ → ℝ} (w : ∀ I ∈ P, |f I.tag*(I.r-I.l)-(F I.r-F I.l)| ≤ B I.r-B I.l) :
    |S (fun t => f t*g t) P-(F b*g b-F a*g a)| ≤ M*(B b-B a)+r*(g b-g a) := by
  have u := payPanels (f := fun t => f t*g t) (F := fun t => F t*g t)
    (B := fun t => M*B t+r*g t) p
  rw [show M*(B b-B a)+r*(g b-g a) = M*B b+r*g b-(M*B a+r*g a) by ring]
  apply u; intro I i
  obtain ⟨l,t,s⟩ := panelIn p I i
  have L := s (left_mem_Icc.mpr l.le); have R := s (right_mem_Icc.mpr l.le)
  have A := mul_le_mul (w I i) (h _ (s t)) (abs_nonneg _) ((abs_nonneg _).trans (w I i))
  have U := mul_le_mul_of_nonneg_right (q _ L) (sub_nonneg.mpr (m L (s t) t.1))
  have V := mul_le_mul_of_nonneg_right (q _ R) (sub_nonneg.mpr (m (s t) R t.2))
  rw [← abs_mul] at A
  rw [← abs_of_nonneg (sub_nonneg.mpr (m L (s t) t.1)),← abs_mul] at U
  rw [← abs_of_nonneg (sub_nonneg.mpr (m (s t) R t.2)),← abs_mul] at V
  simp only [abs_of_nonneg (sub_nonneg.mpr (m L (s t) t.1)),abs_of_nonneg (sub_nonneg.mpr (m (s t) R t.2))] at U V
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp A,abs_le.mp U,abs_le.mp V])

theorem monoProduct (l : a < b) (h : G f a b) (m : MonotoneOn g (Icc a b)) : G (fun t => f t*g t) a b := by
  have Rg := theorem_7_2_7 l (Or.inl m)
  obtain ⟨M,p,H⟩ := theorem_7_1_5 l Rg
  apply (theorem_10_1_6 l).mpr; intro e he
  let r := e/(20*M)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨P,T⟩ := theorem_5_4_14 (theorem_10_1_11_a l h) hr
  let w t := P.derivative.eval t
  let F t := GI f a t-P.eval t
  have V : G (fun t => f t-w t) a b := ⟨_,(h.val l.le).sub (ofR l (theorem_7_2_6 l P.derivative.continuous.continuousOn))⟩
  have eq {t} (i : t ∈ Icc a b) : GI (fun t => f t-w t) a t = F t+P.eval a := by
    have A := onOrdered (f := w) (F := fun x => P.eval x) i.1 countable_empty P.continuous.continuousOn
      (fun x _ _ => (P.hasDerivAt x).hasDerivWithinAt)
    rw [(((h.subinterval le_rfl i.1 i.2).val i.1).sub A).val i.1]; unfold F; ring
  obtain ⟨B,⟨bM,C⟩,z⟩ := V.control l hr
  obtain ⟨δ,d,D⟩ := localGauge C
  obtain ⟨γ,k,K⟩ := (strictG l).mp (ofR l (theorem_7_3_16 l
    (theorem_7_2_6 l (f := w) P.derivative.continuous.continuousOn) Rg)) _ (show 0 < e/8 by positivity)
  obtain ⟨j,J⟩ := example_5_5_4_b d k
  have A (Q) (q : Chain a b Q) (i : Fine (fun t => min (δ t) (γ t)) Q) :
      |S (fun t => f t*g t) Q - (F b*g b-F a*g a+Chapter07.J (fun t => w t*g t) a b)| < e/2 := by
    obtain ⟨u,v⟩ := J _ q i
    have W := weighted (f := fun t => f t-w t) (F := F) (B := B) q m M r H (fun x hx => (T x hx).le)
    have L := W (by
      intro I y; obtain ⟨o,t,s⟩ := panelIn q I y
      have x := left_mem_Icc.mpr o.le; have y' := right_mem_Icc.mpr o.le
      have Z := D _ (s t)
      have Y := p294_l15 (f := fun t => f t-w t) (F := GI (fun t => f t-w t) a) t.1 t.2 (bM (s x) (s t) t.1) (bM (s t) (s y') t.2)
        (Z _ (s x) (inWindow.mp (u I y x))) (Z _ (s y') (inWindow.mp (u I y y')))
      simpa [eq (s x),eq (s y')] using Y)
    have E := sAdd (fun t => (f t-w t)*g t) (fun t => w t*g t) Q
    simp only [sub_mul,sub_add_cancel] at E
    simp only [sub_mul] at L
    have Y := mul_le_mul_of_nonneg_left (show g b-g a ≤ 2*M by
      linarith [(abs_le.mp (H a (left_mem_Icc.mpr l.le))).1,(abs_le.mp (H b (right_mem_Icc.mpr l.le))).2]) hr.le
    have X : r*(20*M) = e := div_mul_cancel₀ _ (by positivity)
    exact abs_lt.mpr (by constructor <;> linarith [abs_le.mp L,abs_lt.mp (K Q q v),mul_lt_mul_of_pos_left z p])
  exact ⟨_,j,fun P Q p q i k => abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (A P p i),abs_lt.mp (A Q q k)])⟩

theorem theorem_10_1_14 (l : a < b) (h : G f a b) (m : p161_l32 g (Icc a b)) : G (fun t => f t*g t) a b := by
  rcases m with m|m
  · exact monoProduct l h m
  obtain ⟨_,H⟩ := monoProduct l h m.neg
  exact ⟨_,by simpa using H.scale (-1)⟩

abbrev NoExceptionalSubstitution := @p295_l57
abbrev GaugeSubstitution := @theorem_10_1_12
abbrev GaugeMonotoneMultiplier := @theorem_10_1_14
abbrev GaugePartsEquivalence := @theorem_10_1_15
abbrev GaugeTaylorRemainder := @theorem_10_1_16

end
end Bartle.RealAnalysis.Chapter10
