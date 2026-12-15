import Bridger.RealAnalysisConstructive.Chapter08.Witnesses
import Bridger.RealAnalysisConstructive.Chapter06.Dirichlet
import Bridger.RealAnalysisConstructive.Chapter06.Functions

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Chapter04 Chapter05 Chapter06

structure Factor (g : ℝ → ℝ) where
  deriv : ℝ → ℝ
  bound : ℝ
  pos : 0 ≤ bound
  smooth : ∀ x, HasDerivAt g (deriv x) x
  cont : Continuous deriv
  unit : ∀ x, |g x| ≤ 1
  slope : ∀ x, |deriv x| ≤ bound

variable {g f : ℝ → ℝ} {a b v : ℝ}

lemma weightedLocal (w : Factor g) {J} (h : Chapter05.LocalUC f J) :
    Chapter05.LocalUC (fun x => f x*g x) J := fun _ i _ j =>
  contUC ((ucCont (h i j)).mul (fun x _ => (w.smooth x).continuousAt.continuousWithinAt))

lemma weightedPanel (w : Factor g) {x y d : ℝ} (o : x ≤ y) (u : UC f (Icc x y))
    (s : ∀ z ∈ Icc x y, |area f x z| < d) :
    |area (fun z => f z*g z) x y| < d*(1+w.bound*(y-x)) := by
  have p := s y ⟨o,le_rfl⟩
  have t := compactD (a := x) (b := y) (fun z _ => w.smooth z) w.cont.continuousOn
  have c := continuousD (theorem_6_3_1 ordConnected_Icc u (left_mem_Icc.mpr o))
  have h := summary_5_1_13_1 o (contUC (w.cont.continuousOn.mul c))
    (L := -(w.bound*d)) (U := w.bound*d) (fun z i => abs_le.mp (by
      rw [Pi.mul_apply,abs_mul]
      exact mul_le_mul (w.slope z) (s z i).le (abs_nonneg _) w.pos))
  rw [show (fun z => f z*g z) = fun z => g z*f z from funext fun _ => mul_comm ..,
    exercise_6_5_11_hint o t u]
  have j := (abs_le.mp (show |g y*area f x y| ≤ |area f x y| by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (w.unit _)))
  change _ ≤ area (fun z => w.deriv z*area f x z) x y ∧ area (fun z => w.deriv z*area f x z) x y ≤ _ at h
  exact abs_lt.mpr ⟨by linarith [j.1,h.2],by linarith [j.2,h.1]⟩

lemma transferOsc (w : Factor g) {J : Set ℝ} {F G : ℝ → ℝ} {e : ℝ} (p : 0 < e)
    (o : a < b) (j : OrdConnected J) (r : J ⊆ Icc a b) (h : Chapter05.LocalUC f J)
    (k : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → |F x-F y| = |area f x y|)
    (m : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → |G x-G y| = |area (fun t => f t*g t) x y|)
    (t : Osc F (e/(1+w.bound*(b-a))) J) : Osc G e J := by
  have q := w.pos
  have d : 0 < 1+w.bound*(b-a) := by have := sub_pos.mpr o; positivity
  have l (x) (i : x ∈ J) (y) (v : y ∈ J) (s : x ≤ y) : |G x-G y| < e := by
    rw [m x i y v s]
    have u (z : ℝ) (a : z ∈ Icc x y) := j.out i v a
    refine (weightedPanel w s (h i v) (d := e/(1+w.bound*(b-a))) ?_).trans_le ?_
    · intro z a; rw [← k x i z (u z a) a.1]; exact t x i z (u z a)
    calc
      _ ≤ e/(1+w.bound*(b-a))*(1+w.bound*(b-a)) := by
        gcongr <;> first | exact (r v).2 | exact (r i).1 | linarith [(r v).2,(r i).1]
      _ = e := div_mul_cancel₀ _ d.ne'
  intro x i y v
  rcases le_total x y with s|s
  · exact l x i y v s
  rw [abs_sub_comm]; exact l y v x i s

lemma weightedStarts (w : Factor g) (o : a < b) (h : Chapter05.LocalUC f (Ioc a b)) (s : Starts f a b v) :
    ∃ L, Starts (fun x => f x*g x) a b L := by
  apply (remark_5_3_7_finite o).mp
  intro e p
  have q := w.pos
  have t := sub_pos.mpr o
  obtain ⟨d,r,k⟩ := (remark_5_3_7_finite o).mpr ⟨v,s⟩ (e/(1+w.bound*(b-a))) (by positivity)
  refine ⟨d,r,transferOsc w p o (ordConnected_Ioo.inter ordConnected_Ioc)
    (fun _ i => ⟨i.2.1.le,i.2.2⟩) (localRestrict h inter_subset_right) ?_ ?_ k⟩
  · intro x i y j l
    rw [← p186_l103 ⟨l,j.2.2⟩ (h i.2 ⟨o,le_rfl⟩),add_sub_cancel_right]
  intro x i y j l
  rw [← p186_l103 ⟨l,j.2.2⟩ (weightedLocal w h i.2 ⟨o,le_rfl⟩),add_sub_cancel_right]

lemma weightedEnds (w : Factor g) (o : a < b) (h : Chapter05.LocalUC f (Ico a b)) (s : Ends f a b v) :
    ∃ L, Ends (fun x => f x*g x) a b L := by
  apply smallIff.mp
  apply (endCauchy o).mp
  intro e p
  have q := w.pos
  have t := sub_pos.mpr o
  have c := (endCauchy o).mpr (smallIff.mpr ⟨v,s⟩)
  obtain ⟨d,r,k⟩ := c (e/(1+w.bound*(b-a))) (by positivity)
  refine ⟨d,r,transferOsc w p o (ordConnected_Ioo.inter ordConnected_Ico)
    (fun _ i => ⟨i.2.1,i.2.2.le⟩) (localRestrict h inter_subset_right) ?_ ?_ k⟩
  · intro x i y j l
    rw [abs_sub_comm,← p186_l103 ⟨i.2.1,l⟩ (h ⟨le_rfl,o⟩ j.2),add_sub_cancel_left]
  intro x i y j l
  rw [abs_sub_comm,← p186_l103 ⟨i.2.1,l⟩ (weightedLocal w h ⟨le_rfl,o⟩ j.2),add_sub_cancel_left]

lemma weightedCell (w : Factor g) (h : CellValue f a b v) :
    ∃ L, CellValue (fun x => f x*g x) a b L := by
  rcases h with ⟨u,_⟩|⟨o,u,t⟩|⟨o,u,t⟩|⟨c,l,r,u,z,x,y,s,t,_⟩|⟨u,c,i,x,y,s,t,_⟩
  · exact ⟨_,.inl ⟨contUC ((ucCont u).mul (fun x _ =>
      (w.smooth x).continuousAt.continuousWithinAt)),rfl⟩⟩
  · obtain ⟨L,m⟩ := weightedStarts w o u t
    exact ⟨L,.inr (.inl ⟨o,weightedLocal w u,m⟩)⟩
  · obtain ⟨L,m⟩ := weightedEnds w o u t
    exact ⟨L,.inr (.inr (.inl ⟨o,weightedLocal w u,m⟩))⟩
  · obtain ⟨L,m⟩ := weightedEnds w l u s
    obtain ⟨R,n⟩ := weightedStarts w r z t
    exact ⟨L+R,.inr (.inr (.inr (.inl
      ⟨c,l,r,weightedLocal w u,weightedLocal w z,L,R,m,n,rfl⟩)))⟩
  obtain ⟨L,m⟩ := weightedStarts w i.1 (localRestrict u (fun _ j => ⟨j.1,j.2.trans_lt i.2⟩)) s
  obtain ⟨R,n⟩ := weightedEnds w i.2 (localRestrict u (fun _ j => ⟨i.1.trans_le j.1,j.2⟩)) t
  exact ⟨L+R,.inr (.inr (.inr (.inr ⟨weightedLocal w u,c,i,L,R,m,n,rfl⟩)))⟩

theorem p291_l38 (w : Factor g) (h : RiemannValue f a b v) :
    ∃ L, RiemannValue (fun x => f x*g x) a b L := by
  obtain ⟨n,p,V,k,s,_⟩ := h
  choose! W u using fun i (j : i < n) => weightedCell w (s i j)
  exact ⟨_,n,p,W,k,u,rfl⟩

theorem definition_8_2_10_cells (h : RiemannValue f (-π) π v) (n : ℕ) :
    ∃ u v, RiemannValue (fun t => f t*C n t) (-π) π u ∧
      RiemannValue (fun t => f t*S n t) (-π) π v ∧
      p297_l03 (liftR f) n ((↑(u/π)-↑(v/π)*Complex.I)/2) ∧
      p297_l03 (liftR f) (-(n:ℤ)) ((↑(u/π)+↑(v/π)*Complex.I)/2) := by
  have c : Factor (C n) := ⟨fun t => -sin (n*t)*n,n,by positivity,dc n,by fun_prop,
    fun _ => abs_cos_le_one _,fun t => by
      rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)⟩
  have s : Factor (S n) := ⟨fun t => cos (n*t)*n,n,by positivity,ds n,by fun_prop,
    fun _ => abs_sin_le_one _,fun t => by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)⟩
  obtain ⟨x,r⟩ := p291_l38 c h
  obtain ⟨y,t⟩ := p291_l38 s h
  exact ⟨x,y,r,t,p297_l42_cells r t⟩

abbrev WeightImproperPartition := @p291_l38
abbrev FourierCellCertificates := @definition_8_2_10_cells

end
end Bridger.RealAnalysisConstructive.Chapter08
