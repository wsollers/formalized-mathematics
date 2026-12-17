import Lebl.BasicAnalysis1.Chapter05.Refinements
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter
open scoped Topology
variable {a b c m M ε v : ℝ} {f g : ℝ → ℝ}

def definition_5_1_9 (f : ℝ → ℝ) (a b : ℝ) :=
  a ≤ b ∧ Bd f a b ∧ lower f a b = upper f a b
abbrev RiemannIntegrable := definition_5_1_9
abbrev RI := RiemannIntegrable
def area (f : ℝ → ℝ) (a b : ℝ) := if a ≤ b then lower f a b else -lower f b a
def Has (f : ℝ → ℝ) (a b v : ℝ) := RI f a b ∧ area f a b = v

theorem area_of_le (e : a ≤ b) : area f a b = lower f a b := if_pos e

theorem p185_l36 (h : RI f a b) : area f a b = lower f a b ∧ area f a b = upper f a b :=
  ⟨area_of_le h.1,(area_of_le h.1).trans h.2.2⟩
abbrev CommonDarbouxValue := @p185_l36

theorem RI.bounds (h : RI f a b) (p : Part a b) : p.L f ≤ area f a b ∧ area f a b ≤ p.U f := by
  rw [area_of_le h.1]
  exact ⟨(h.2.1.inside p).1,h.2.2.le.trans (h.2.1.inside p).2⟩

theorem p185_l63 (h : RI f a b) : Bd f a b := h.2.1
abbrev IntegrableImpliesBounded := @p185_l63

theorem proposition_5_1_10 (h : RI f a b) (w : Bounds f a b m M) :
    m*(b-a) ≤ area f a b ∧ area f a b ≤ M*(b-a) := by
  obtain ⟨l,i,r⟩ := proposition_5_1_8 w h.1
  rw [area_of_le h.1]; exact ⟨l,i.trans r⟩
abbrev IntegralRectangleBounds := @proposition_5_1_10

theorem p185_l74 (h : RI f a b) (w : ∀ x ∈ Icc a b, |f x| ≤ M) :
    |area f a b| ≤ M*(b-a) := by
  obtain ⟨l,r⟩ := proposition_5_1_10 h (m := -M) (M := M) fun x e => abs_le.mp (w x e)
  exact abs_le.mpr ⟨by linarith,r⟩
abbrev AbsoluteIntegralBound := @p185_l74

theorem example_5_1_11 (e : a ≤ b) (c : ℝ) : Has (fun _ => c) a b (c*(b-a)) := by
  have w : Bounds (fun _ => c) a b c c := fun _ _ => ⟨le_rfl,le_rfl⟩
  obtain ⟨l,i,r⟩ := proposition_5_1_8 w e
  exact ⟨⟨e,⟨_,_,w⟩,le_antisymm i (r.trans l)⟩,(area_of_le e).trans (le_antisymm (i.trans r) l)⟩
abbrev ConstantIntegral := @example_5_1_11

theorem p188_l43 (h : RI f a b) (w : EqOn f g (Icc a b)) : Has g a b (area f a b) := by
  obtain ⟨e,⟨m,M,h⟩,v⟩ := h
  obtain ⟨l,r⟩ := remark_5_1_5 w
  exact ⟨⟨e,⟨m,M,fun x hx => by rw [← w hx]; exact h x hx⟩,l.symm.trans (v.trans r)⟩,
    by rw [area_of_le e,area_of_le e,l]⟩
abbrev IntegralOnRestriction := @p188_l43

theorem point (f : ℝ → ℝ) (a : ℝ) : Has f a a 0 := by
  have h := p188_l43 (example_5_1_11 (le_refl a) (f a)).1
    (g := f) (by intro x hx; simp only [Icc_self,mem_singleton_iff] at hx; rw [hx])
  exact ⟨h.1,h.2.trans (by simpa using (example_5_1_11 (le_refl a) (f a)).2)⟩

theorem p188_l49 (f : ℝ → ℝ) (a b : ℝ) :
    area f a b = -area f b a ∧ area f a a = 0 := by
  refine ⟨?_,(point f a).2⟩
  rcases lt_trichotomy a b with e|rfl|e
  · simp [area,e.le,not_le.mpr e]
  · rw [(point f a).2,neg_zero]
  · simp [area,e.le,not_le.mpr e]
abbrev OrientedIntegral := p188_l49

theorem lowerNear (e : a ≤ b) (h : 0 < ε) :
    ∃ p : Part a b, lower f a b - ε < p.L f := by
  obtain ⟨_,⟨p,rfl⟩,t⟩ := exists_lt_of_lt_csSup
    (s := range fun p : Part a b => p.L f) ⟨_,single e,rfl⟩ (sub_lt_self _ h)
  exact ⟨p,t⟩

theorem upperNear (e : a ≤ b) (h : 0 < ε) :
    ∃ p : Part a b, p.U f < upper f a b + ε := by
  obtain ⟨_,⟨p,rfl⟩,t⟩ := exists_lt_of_csInf_lt
    (s := range fun p : Part a b => p.U f) ⟨_,single e,rfl⟩ (lt_add_of_pos_right _ h)
  exact ⟨p,t⟩

theorem squeezeArea (e : a ≤ b) (h : Bd f a b)
    (w : ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, v-ε ≤ p.L f ∧ p.U f ≤ v+ε) : Has f a b v := by
  have i := h.order e
  have j : v ≤ lower f a b := by
    by_contra! n
    obtain ⟨p,t,_⟩ := w _ (half_pos (sub_pos.mpr n))
    linarith [(h.inside p).1]
  have k : upper f a b ≤ v := by
    by_contra! n
    obtain ⟨p,_,t⟩ := w _ (half_pos (sub_pos.mpr n))
    linarith [(h.inside p).2]
  exact ⟨⟨e,h,by linarith⟩,(area_of_le e).trans (by linarith)⟩

theorem integrableOfSmallGaps (h : Bd f a b)
    (w : ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, p.U f - p.L f < ε) : RI f a b := by
  obtain ⟨p,_⟩ := w 1 one_pos
  refine ⟨p.le,h,le_antisymm (h.order p.le) ?_⟩
  by_contra! n
  obtain ⟨q,t⟩ := w _ (sub_pos.mpr n)
  linarith [(h.inside q).1,(h.inside q).2]

theorem exercise_5_1_3 (h : Bd f a b) (p : ℕ → Part a b)
    (w : Tendsto (fun n => (p n).U f - (p n).L f) atTop (𝓝 0)) :
    RI f a b ∧ Tendsto (fun n => (p n).U f) atTop (𝓝 (area f a b)) ∧
      Tendsto (fun n => (p n).L f) atTop (𝓝 (area f a b)) := by
  have i := integrableOfSmallGaps h fun ε e => by
    obtain ⟨n,t⟩ := (w.eventually (gt_mem_nhds e)).exists
    exact ⟨p n,t⟩
  refine ⟨i,?_,?_⟩ <;> apply Metric.tendsto_nhds.mpr <;> intro ε e <;>
    filter_upwards [w.eventually (gt_mem_nhds e)] with n hn <;>
    rw [Real.dist_eq,abs_lt] <;> change (p n).U f - (p n).L f < ε at hn <;>
    constructor <;> linarith [(i.bounds (p n)).1,(i.bounds (p n)).2]
abbrev VanishingGapSequences := @exercise_5_1_3

theorem allSums (e : a ≤ b) (w : ∀ p : Part a b, p.L f = m*(b-a) ∧ p.U f = M*(b-a)) :
    lower f a b = m*(b-a) ∧ upper f a b = M*(b-a) := by
  letI : Nonempty (Part a b) := ⟨single e⟩
  unfold lower upper
  rw [funext (fun p => (w p).1),funext (fun p => (w p).2)]
  simp

open scoped Classical in
def dirichlet (x : ℝ) : ℝ := if Irrational x then 0 else 1

theorem denseSums (h : Bounds f a b m M)
    (w : ∀ x y, a ≤ x → x < y → y ≤ b → m ∈ f '' Icc x y ∧ M ∈ f '' Icc x y)
    (p : Part a b) : p.L f = m*(b-a) ∧ p.U f = M*(b-a) := by
  obtain ⟨l,_,r⟩ := proposition_5_1_2 h p
  refine ⟨le_antisymm ?_ l,le_antisymm r ?_⟩
  · rw [← p.const m]
    apply Part.mono; apply Part.test
    intro x y i j k
    obtain ⟨t,u,v⟩ := (w x y i j k).1
    exact ((Bd.localBounds ⟨_,_,h.sub i k⟩ t u).1.trans v.le)
  · rw [← p.const M]
    apply Part.mono; apply Part.test
    intro x y i j k
    obtain ⟨t,u,v⟩ := (w x y i j k).2
    exact v.ge.trans (Bd.localBounds ⟨_,_,h.sub i k⟩ t u).2

theorem example_5_1_4 :
    Bounds dirichlet 0 1 0 1 ∧ lower dirichlet 0 1 = 0 ∧ upper dirichlet 0 1 = 1 ∧
    ¬ RI dirichlet 0 1 := by
  have h : Bounds dirichlet 0 1 0 1 := by intro x _; unfold dirichlet; split <;> norm_num
  have r := allSums zero_le_one (denseSums h fun x y _ e _ => by
    obtain ⟨t,i,l,u⟩ := exists_irrational_btwn e
    obtain ⟨q,j,k⟩ := exists_rat_btwn e
    exact ⟨⟨t,⟨l.le,u.le⟩,if_pos i⟩,⟨q,⟨j.le,k.le⟩,if_neg (fun n => n ⟨q,rfl⟩)⟩⟩)
  norm_num at r
  exact ⟨h,r.1,r.2,fun i => by linarith [i.2.2,r.1,r.2]⟩
abbrev RationalIndicatorGap := example_5_1_4

theorem exercise_5_1_15 (h : Bd f a b) (p : Part a b) (w : p.L f = p.U f) :
    ∀ t ∈ Icc a b, f t = f a := by
  induction p with
  | point => simp
  | @cell x y e =>
    have z := mul_right_cancel₀ (sub_pos.mpr e).ne' (show lo f x y * (y-x) = hi f x y * (y-x) from w)
    intro t ht
    obtain ⟨i,j⟩ := h.localBounds t ht
    obtain ⟨k,l⟩ := h.localBounds x (left_mem_Icc.mpr e.le)
    linarith
  | @join x y z p q l r =>
    have i := h.sub le_rfl q.le
    have j := h.sub p.le le_rfl
    have u := (proposition_5_1_2 i.localBounds p).2.1
    have v := (proposition_5_1_2 j.localBounds q).2.1
    rw [Part.joinL,Part.joinU] at w
    specialize l i (by linarith)
    intro t ht
    rcases le_total t y with a|b
    · exact l t ⟨ht.1,a⟩
    · exact (r j (by linarith) t ⟨b,ht.2⟩).trans (l y ⟨p.le,le_rfl⟩)
abbrev AZeroGapForcesConstancy := @exercise_5_1_15

end Lebl.BasicAnalysis1.Chapter05
