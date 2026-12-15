import Bartle.RealAnalysis.Chapter07.PowerTags
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b c d e u v x L K : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

def CloseSums (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ ε > 0, ∃ d > 0, ∀ P Q, Chain a b P → Chain a b Q →
    mesh P < d → mesh Q < d → |S f P-S f Q| < ε

theorem shrink (l : a < b) : ∃ T, Shrinking a b T := by
  choose T t H using fun n : ℕ => small l (show (0:ℝ) < 1/(n+1:ℝ) by positivity)
  exact ⟨T,t,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => mpos _) (fun n => (H n).le)⟩

theorem theorem_7_2_1 (l : a < b) : R f a b ↔ CloseSums f a b := by
  constructor
  · rintro ⟨L,h⟩ ε he
    obtain ⟨d,hd,D⟩ := h (ε/2) (by positivity)
    refine ⟨d,hd,fun P Q p q m n => ?_⟩
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp (D P p m),abs_lt.mp (D Q q n)]
  intro h
  obtain ⟨T,p,m⟩ := shrink l
  have C : CauchySeq (fun n => S f (T n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨d,hd,D⟩ := h ε he
    obtain ⟨N,H⟩ := eventually_atTop.1 (m.eventually (gt_mem_nhds hd))
    exact ⟨N,fun i hi j hj => by rw [Real.dist_eq]; exact D _ _ (p i) (p j) (H i hi) (H j hj)⟩
  obtain ⟨L,H⟩ := cauchySeq_tendsto_of_complete C
  refine ⟨L,fun ε he => ?_⟩
  obtain ⟨d,hd,D⟩ := h (ε/2) (by positivity)
  obtain ⟨n,hn,u⟩ := ((m.eventually (gt_mem_nhds hd)).and
    (Metric.tendsto_nhds.mp H (ε/2) (by positivity))).exists
  rw [Real.dist_eq] at u
  refine ⟨d,hd,fun P q w => ?_⟩
  rw [abs_lt]; constructor <;> linarith [abs_lt.mp (D P _ q (p n) w hn),abs_lt.mp u]

theorem example_7_2_2_a (he : 0 < e) (p : Chain 0 3 P) (q : Chain 0 3 Q)
    (m : mesh P < e/20) (n : mesh Q < e/20) : |S jump P-S jump Q| ≤ 10*(e/20) ∧
    |S jump P-S jump Q| < e := by
  obtain ⟨A,B,C,D,E⟩ := p209_l31 p m
  obtain ⟨F,G,H,I,J⟩ := p209_l31 q n
  rw [abs_le,abs_lt]; split_ands <;> linarith

def Apart (f : ℝ → ℝ) (a b e d : ℝ) :=
  ∃ P Q, Chain a b P ∧ Chain a b Q ∧ mesh P < d ∧ mesh Q < d ∧ e ≤ |S f P-S f Q|

theorem p216_l06 (l : a < b) : ¬ R f a b ↔ ∃ e > 0, ∀ d > 0, Apart f a b e d := by
  rw [theorem_7_2_1 l]; unfold CloseSums Apart; push Not; rfl

theorem example_7_2_2_b (hd : 0 < d) : Apart dirichlet 0 1 (1/2) d := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  obtain ⟨P,Q,p,q,m,r,_,_,_,A,B⟩ := hint_7_1_12 n
  exact ⟨P,Q,p,q,m.trans_lt hn,r.trans_lt (m.trans_lt hn),by norm_num [A,B]⟩

theorem theorem_7_2_3 (l : a < b) : R f a b ↔
    ∀ ε > 0, ∃ g h A B, HasR g a b A ∧ HasR h a b B ∧
      (∀ x ∈ Icc a b, g x ≤ f x ∧ f x ≤ h x) ∧ B-A < ε := by
  constructor
  · rintro ⟨L,H⟩ ε he
    exact ⟨f,f,L,L,H,H,fun _ _ => ⟨le_rfl,le_rfl⟩,by linarith⟩
  intro H
  apply (theorem_7_2_1 l).2
  intro ε he
  obtain ⟨g,h,A,B,G,F,o,w⟩ := H (ε/3) (by positivity)
  obtain ⟨d,hd,D⟩ := p211_l41 G F (show 0 < ε/3 by positivity)
  have V (P) (p : Chain a b P) (m : mesh P < d) : A-ε/3 < S f P ∧ S f P < B+ε/3 := by
    obtain ⟨U,V⟩ := D P p m
    constructor <;> linarith [(abs_lt.mp U).1,(abs_lt.mp V).2,
      sMono p (fun _ i => (o _ (tagIn p i)).1),sMono p (fun _ i => (o _ (tagIn p i)).2)]
  refine ⟨d,hd,fun P Q p q m n => ?_⟩
  rw [abs_lt]; constructor <;> linarith [V P p m,V Q q n]

/- Use half-open cells only for the measurable representative. Tags always
   range over the entire closed cell, including the omitted endpoint. -/
def sample (f : ℝ → ℝ) (P : Panels) (x : ℝ) :=
  (P.map fun I => (Ioc I.l I.r).indicator (fun _ => f I.tag) x).sum

theorem sampleAppend (f : ℝ → ℝ) (P Q : Panels) :
    sample f (P++Q) = sample f P + sample f Q := by funext x; simp [sample]

theorem sampleOff (p : Chain a b P) (hx : x ∉ Ioc a b) : sample f P x = 0 := by
  induction p with
  | single _ _ => simp [sample,hx]
  | join p q L R =>
    rw [sampleAppend,Pi.add_apply,L (by have := chainLt q; simp [mem_Ioc] at *; grind),
      R (by have := chainLt p; simp [mem_Ioc] at *; grind),add_zero]

theorem sampleAt (p : Chain a b P) (hx : x ∈ Ioc a b) :
    ∃ I ∈ P, x ∈ Ioc I.l I.r ∧ sample f P x = f I.tag := by
  induction p with
  | single _ _ => exact ⟨_,List.mem_cons_self,hx,by simp [sample,hx]⟩
  | @join a b c P Q p q L R =>
    rw [sampleAppend,Pi.add_apply]
    rcases le_or_gt x c with h|h
    · obtain ⟨I,i,s,t⟩ := L ⟨hx.1,h⟩
      exact ⟨I,List.mem_append_left _ i,s,by rw [sampleOff q (fun z => h.not_gt z.1),add_zero,t]⟩
    obtain ⟨I,i,s,t⟩ := R ⟨h,hx.2⟩
    exact ⟨I,List.mem_append_right _ i,s,by rw [sampleOff p (fun z => h.not_ge z.2),zero_add,t]⟩

theorem onlyCell (p : Chain a b P) {I J : Panel} (i : I ∈ P) (j : J ∈ P)
    (h : x ∈ Ioc I.l I.r) (k : x ∈ Ioc J.l J.r) : I = J := by
  induction p with
  | single _ _ => simp at i j; exact i.trans j.symm
  | join p q L R =>
    rcases List.mem_append.mp i with i|i <;> rcases List.mem_append.mp j with j|j
    · exact L i j
    · have A := (panelIn p I i).2.2 (Ioc_subset_Icc_self h)
      have B := (panelIn q J j).2.2 (left_mem_Icc.mpr (panelIn q J j).1.le)
      linarith [A.2,B.1,k.1]
    · have A := (panelIn p J j).2.2 (Ioc_subset_Icc_self k)
      have B := (panelIn q I i).2.2 (left_mem_Icc.mpr (panelIn q I i).1.le)
      linarith [A.2,B.1,h.1]
    exact R i j

theorem sampleIntegral (f : ℝ → ℝ) (p : Chain a b P) :
    Integrable (sample f P) ∧ (∫ x, sample f P x) = S f P := by
  induction p with
  | @single a b t h _ =>
    have E : sample f [⟨a,b,t⟩] = (Ioc a b).indicator (fun _ => f t) := by funext x; simp [sample]
    rw [E]
    exact ⟨(integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc,
      by rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le h.le,
        smul_eq_mul,sOne,mul_comm]⟩
  | join _ _ L R =>
    rw [sampleAppend,sAppend]
    exact ⟨L.1.add R.1,by simp only [Pi.add_apply]; rw [integral_add L.1 R.1,L.2,R.2]⟩

abbrev Regular (f : ℝ → ℝ) (a b : ℝ) :=
  Bnd f a b ∧ ∀ᵐ x : ℝ, x ∈ Ioo a b → ContinuousAt f x

def bad (f : ℝ → ℝ) (a b t : ℝ) := {x ∈ Ioo a b | ∀ δ > 0, ∃ y, dist y x < δ ∧ t ≤ |f y-f x|}

theorem badNull (l : a < b) (H : R f a b) (he : 0 < e) : volume (bad f a b e) = 0 := by
  have fin : volume (bad f a b e) ≠ ⊤ := measure_ne_top_of_subset (fun x h => h.1) measure_Ioo_lt_top.ne
  rw [← measureReal_eq_zero_iff fin]
  by_contra ne
  have pos := lt_of_le_of_ne (measureReal_nonneg (μ := volume) (s := bad f a b e)) (Ne.symm ne)
  obtain ⟨d,hd,D⟩ := (theorem_7_2_1 l).1 H (e*volume.real (bad f a b e)) (by positivity)
  obtain ⟨P,p,m⟩ := small l hd
  have pick (I : Panel) (i : I ∈ P) :
      ∃ u v, u ∈ I.span ∧ v ∈ I.span ∧ f v ≤ f u ∧
        ((∃ x ∈ Ioo I.l I.r, x ∈ bad f a b e) → e ≤ f u-f v) := by
    by_cases h : ∃ x ∈ Ioo I.l I.r, x ∈ bad f a b e
    · obtain ⟨x,hx,w⟩ := h
      obtain ⟨y,r,s⟩ := w.2 (min (x-I.l) (I.r-x)) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      rw [Real.dist_eq,abs_lt] at r
      have hy : y ∈ I.span := ⟨by linarith [min_le_left (x-I.l) (I.r-x)],
        by linarith [min_le_right (x-I.l) (I.r-x)]⟩
      rcases le_abs.mp s with z|z
      · exact ⟨y,x,hy,Ioo_subset_Icc_self hx,by linarith,fun _ => z⟩
      exact ⟨x,y,Ioo_subset_Icc_self hx,hy,by linarith,fun _ => by linarith⟩
    exact ⟨I.tag,I.tag,(panelIn p I i).2.1,(panelIn p I i).2.1,le_rfl,fun w => (h w).elim⟩
  choose! U V u v o A using pick
  obtain ⟨r,M⟩ := retagged p U u
  obtain ⟨s,N⟩ := retagged p V v
  let G := sample f (retag U P) - sample f (retag V P)
  have cell (x) (h : x ∈ Ioc a b) : ∃ I ∈ P, x ∈ Ioc I.l I.r ∧ G x = f (U I)-f (V I) := by
    obtain ⟨J,j,hj,E⟩ := sampleAt (f := f) r h
    obtain ⟨K,k,hk,F⟩ := sampleAt (f := f) s h
    obtain ⟨I,i,rfl⟩ := List.mem_map.mp j
    obtain ⟨L,t,rfl⟩ := List.mem_map.mp k
    change x ∈ Ioc I.l I.r at hj
    change x ∈ Ioc L.l L.r at hk
    have eq := onlyCell p i t hj hk
    subst L
    exact ⟨I,i,hj,by simp [G,E,F]⟩
  have nn : 0 ≤ᵐ[volume] G := by
    apply Eventually.of_forall; intro x
    by_cases h : x ∈ Ioc a b
    · obtain ⟨I,i,_,w⟩ := cell x h
      exact w.symm ▸ sub_nonneg.mpr (o I i)
    simp [G,sampleOff r h,sampleOff s h]
  have cmp : bad f a b e ≤ᵐ[volume] {x | e ≤ G x} := by
    filter_upwards [show ∀ᵐ x : ℝ, x ∉ (P.map Panel.r).toFinset from
      ae_iff.mpr (by simpa using (P.map Panel.r).toFinset.finite_toSet.measure_zero volume)] with x hx w
    obtain ⟨I,i,h,E⟩ := cell x (Ioo_subset_Ioc_self w.1)
    have z : x ≠ I.r := by rintro rfl; exact hx (by simp; exact ⟨I,i,rfl⟩)
    change e ≤ G x
    rw [E]
    exact A I i ⟨x,⟨h.1,lt_of_le_of_ne h.2 z⟩,w⟩
  obtain ⟨rI,rE⟩ := sampleIntegral f r
  obtain ⟨sI,sE⟩ := sampleIntegral f s
  have B := mul_meas_ge_le_integral_of_nonneg nn (rI.sub sI) e
  have F : volume {x | e ≤ G x} ≠ ⊤ := by
    apply measure_ne_top_of_subset (s := Ioc a b) _ measure_Ioc_lt_top.ne
    intro x hx
    by_contra z
    have w : G x = 0 := by simp [G,sampleOff r z,sampleOff s z]
    exact he.not_ge ((show e ≤ G x from hx).trans w.le)
  have C := ENNReal.toReal_mono F (measure_mono_ae cmp)
  change volume.real (bad f a b e) ≤ volume.real {x | e ≤ G x} at C
  simp only [G,Pi.sub_apply,integral_sub rI sI,rE,sE] at B
  exact (abs_lt.mp (D _ _ r s (M.trans_lt m) (N.trans_lt m))).2.not_ge
    ((mul_le_mul_of_nonneg_left C he.le).trans B)

theorem regular (l : a < b) (H : R f a b) : Regular f a b := by
  refine ⟨theorem_7_1_5 l H,?_⟩
  have N : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∉ bad f a b (1/(n+1:ℝ)) :=
    ae_all_iff.mpr fun n => ae_iff.mpr (by simpa using badNull l H (show (0:ℝ) < 1/(n+1:ℝ) by positivity))
  filter_upwards [N] with x hx h
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  by_contra! no
  apply hx n
  refine ⟨h,fun d hd => ?_⟩
  obtain ⟨y,r,s⟩ := no d hd
  exact ⟨y,r,by rw [← Real.dist_eq]; exact hn.le.trans s⟩

theorem regularAE (h : Regular f a b) : ∀ᵐ x ∂volume.restrict (Ioc a b), ContinuousAt f x := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h.2,volume.ae_ne b] with x H n hx
  exact H ⟨hx.1,lt_of_le_of_ne hx.2 n⟩

theorem regularII (l : a ≤ b) (h : Regular f a b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le l]
  obtain ⟨M,_,B⟩ := h.1
  have u := (continuousOn_of_forall_continuousAt (f := f) (s := {x | ContinuousAt f x})
    (fun _ hx => hx)).aestronglyMeasurable (μ := volume.restrict (Ioc a b)) (measurableSet_of_continuousAt f)
  have A : AEStronglyMeasurable f (volume.restrict (Ioc a b)) := by
    rwa [Measure.restrict_eq_self_of_ae_mem (s := {x | ContinuousAt f x}) (regularAE h)] at u
  exact (integrable_const M).mono' A (ae_restrict_of_forall_mem measurableSet_Ioc
    fun x hx => by rw [Real.norm_eq_abs]; exact B x (Ioc_subset_Icc_self hx))

theorem regularHasR (l : a < b) (h : Regular f a b) : HasR f a b (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le l.le]
  obtain ⟨M,_,B⟩ := h.1
  intro ε he
  by_contra! no
  choose P p m w using fun n : ℕ => no (1/(n+1:ℝ)) (by positivity)
  have U (n) := (sampleIntegral f (p n)).1
  have T : Tendsto (fun n => ∫ x in Ioc a b, sample f (P n) x) atTop
      (𝓝 (∫ x in Ioc a b, f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (U n).aestronglyMeasurable.restrict) (integrable_const M)
    · intro n
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro x hx
      obtain ⟨I,i,_,E⟩ := sampleAt (f := f) (p n) hx
      rw [E,Real.norm_eq_abs]; exact B _ (tagIn (p n) i)
    filter_upwards [regularAE h,ae_restrict_mem measurableSet_Ioc] with x C hx
    rw [Metric.tendsto_nhds]
    intro t ht
    obtain ⟨d,hd,D⟩ := Metric.continuousAt_iff.mp C t ht
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hn
    obtain ⟨I,i,u,E⟩ := sampleAt (f := f) (p n) hx
    rw [E]; apply D
    have v := (panelIn (p n) I i).2.1
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [width i,m n,u.1,u.2,v.1,v.2]
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp T ε he).exists
  have A : (Ioc a b).indicator (sample f (P n)) = sample f (P n) := by
    funext x; by_cases hx : x ∈ Ioc a b
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,sampleOff (p n) hx]
  rw [Real.dist_eq,← integral_indicator measurableSet_Ioc,A,(sampleIntegral f (p n)).2] at hn
  exact (w n).not_gt hn

abbrev J (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, f x
theorem value (l : a < b) (h : R f a b) : HasR f a b (J f a b) := regularHasR l (regular l h)
theorem ii (l : a < b) (h : R f a b) : IntervalIntegrable f volume a b := regularII l.le (regular l h)
theorem HasR.val (l : a < b) (h : HasR f a b L) : J f a b = L :=
  theorem_7_1_2 l (value l ⟨L,h⟩) h

abbrev CauchyMeshCriterion := @theorem_7_2_1
abbrev JumpCauchyEstimate := @example_7_2_2_a
abbrev MeshSeparation := @p216_l06
abbrev DirichletSeparation := @example_7_2_2_b
abbrev SqueezeIntegrability := @theorem_7_2_3
abbrev SignedValue := @J

end
end Bartle.RealAnalysis.Chapter07
