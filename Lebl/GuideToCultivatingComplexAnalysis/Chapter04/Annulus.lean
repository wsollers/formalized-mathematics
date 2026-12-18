import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Topology
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Bornology Chapter02 Chapter03
open scoped Topology
variable {p z x y : ℂ} {r s t : ℝ} {R : WithTop ℝ} {f : ℂ → ℂ}

def definition_4_4_1 (p : ℂ) (r : ℝ) (R : WithTop ℝ) :=
  {z : ℂ | r < ‖z-p‖ ∧ (↑‖z-p‖ : WithTop ℝ) < R}
abbrev Ann := definition_4_4_1

theorem p104_l03 : Ann p 0 (↑s) = ball p s \ {p} ∧ Ann p r ⊤ = (closedBall p r)ᶜ := by
  constructor <;> ext z <;>
    simp [Ann,definition_4_4_1,mem_ball,mem_closedBall,dist_eq_norm,norm_pos_iff,
      sub_ne_zero,and_comm]
abbrev LimitingAnnuli := @p104_l03

lemma openAnn (p : ℂ) (r : ℝ) (R : WithTop ℝ) : IsOpen (Ann p r R) := by
  cases R with
  | top => rw [(p104_l03 (s := 1)).2]; exact isClosed_closedBall.isOpen_compl
  | coe t =>
    have e : Ann p r (↑t) = (closedBall p r)ᶜ ∩ ball p t := by
      ext; simp [Ann,definition_4_4_1,mem_ball,mem_closedBall,dist_eq_norm]
    rw [e]; exact isClosed_closedBall.isOpen_compl.inter isOpen_ball

def Fits (r : ℝ) (R : WithTop ℝ) (s : ℝ) := r < s ∧ (↑s : WithTop ℝ) < R

lemma nextRadius (h : (↑r : WithTop ℝ) < R) : ∃ s, Fits r R s := by
  cases R with
  | top => exact ⟨r+1,by linarith,WithTop.coe_lt_top _⟩
  | coe u =>
    obtain ⟨s,l,k⟩ := exists_between (WithTop.coe_lt_coe.mp h)
    exact ⟨s,l,WithTop.coe_lt_coe.mpr k⟩

lemma Fits.sub (h : Fits r R s) (p : ℂ) : sphere p s ⊆ Ann p r R := by
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  exact hz.symm ▸ h

lemma away (h : 0 < s) (e : z ∈ sphere p s) : z-p ≠ 0 :=
  norm_pos_iff.mp (by rwa [← dist_eq_norm,mem_sphere.mp e])

lemma annAvoid (hr : 0 ≤ r) (hz : z ∈ Ann p r R) : z-p ≠ 0 :=
  norm_pos_iff.mp (hr.trans_lt hz.1)

lemma innerIndex (hr : 0 ≤ r) {A : List (ℤ × Track (Ann p r R))} (a : Cycle A)
    (h : ‖z-p‖ ≤ r) : Winding A z = Winding A p := by
  apply indexConstant a isPreconnected_closedBall _ _ (mem_closedBall_self hr)
  · intro w hw j
    exact (traceSubset A j).1.not_ge (by rwa [mem_closedBall,dist_eq_norm] at hw)
  · rwa [mem_closedBall,dist_eq_norm]

lemma outerIndex (hr : 0 ≤ r) {A : List (ℤ × Track (Ann p r R))} (a : Cycle A)
    (h : R ≤ ↑‖z-p‖) : Winding A z = 0 := by
  rcases (trace A).eq_empty_or_nonempty with e|v
  · have j := (vanishesFar a).exists
    obtain ⟨w,_,k⟩ := j
    exact (indexConstant a isPreconnected_univ (by simp [e]) (mem_univ z) (mem_univ w)).trans k
  obtain ⟨w,hw,M⟩ := (traceCompact A).exists_isMaxOn v
    (show ContinuousOn (fun x => ‖x-p‖) (trace A) by fun_prop)
  have b : ‖w-p‖ < ‖z-p‖ := WithTop.coe_lt_coe.mp ((traceSubset A hw).2.trans_le h)
  have k : (closedBall p ‖w-p‖)ᶜ ⊆ (trace A)ᶜ := by
    exact compl_subset_compl.mpr fun x hx => by rw [mem_closedBall,dist_eq_norm]; exact M hx
  have outside : ∀ᶠ x in cobounded ℂ, x ∉ closedBall p ‖w-p‖ := isBounded_closedBall
  obtain ⟨u,t,d⟩ := ((vanishesFar a).and outside).exists
  exact (indexConstant a (outerConnected p (norm_nonneg _)) k
    (by simpa [mem_closedBall,dist_eq_norm] using b) d).trans t.2

theorem exercise_4_4_6 (hr : 0 ≤ r) (l : Fits r R s)
    {A : List (ℤ × Track (Ann p r R))} (a : Cycle A) :
    ∃ k : ℤ, Homologous A (scale k (roundChain (hr.trans_lt l.1) (l.sub p))) (Ann p r R) := by
  have h := hr.trans_lt l.1
  obtain ⟨k,e⟩ := proposition_4_1_2 (p := p) a (fun j => annAvoid hr (traceSubset A j) (sub_self _))
  refine ⟨k,fun z hz => ?_⟩
  rw [windScale]
  have c := exercise_4_1_6 (z := z) h (l.sub p)
  by_cases u : r < ‖z-p‖
  · have g : R ≤ ↑‖z-p‖ := not_lt.mp (fun m => hz ⟨u,m⟩)
    rw [outerIndex hr a g,c.2 (by rw [mem_closedBall,dist_eq_norm,not_le]
                                   exact WithTop.coe_lt_coe.mp (l.2.trans_le g)),mul_zero]
  · rw [innerIndex hr a (le_of_not_gt u),e,c.1 (by rw [mem_ball,dist_eq_norm]
                                                 exact (le_of_not_gt u).trans_lt l.1),mul_one]
abbrev AnnulusGenerator := @exercise_4_4_6

lemma annHomology (hr : 0 ≤ r) (l : Fits r R s) (k : Fits r R t) (p : ℂ) :
    Homologous (roundChain (hr.trans_lt l.1) (l.sub p))
      (roundChain (hr.trans_lt k.1) (k.sub p)) (Ann p r R) := by
  intro z hz
  have i (y : ℝ) (b : Fits r R y) :
      Winding (roundChain (hr.trans_lt b.1) (b.sub p)) z = if ‖z-p‖ ≤ r then 1 else 0 := by
    have v := exercise_4_1_6 (z := z) (hr.trans_lt b.1) (b.sub p)
    split_ifs with u
    · apply v.1; rw [mem_ball,dist_eq_norm]; exact u.trans_lt b.1
    · apply v.2; rw [mem_closedBall,dist_eq_norm,not_le]
      exact WithTop.coe_lt_coe.mp (b.2.trans_le (not_lt.mp (fun j => hz ⟨not_le.mp u,j⟩)))
  exact (i s l).trans (i t k).symm

theorem p105_l17 (hr : 0 ≤ r) (l : Fits r R s) (k : Fits r R t) (u : s < t) (p : ℂ) :
    let A := difference (roundChain (hr.trans_lt k.1) (k.sub p))
      (roundChain (hr.trans_lt l.1) (l.sub p))
    Cycle A ∧ NullIn A (Ann p r R) ∧ ∀ z ∈ Ann p s (↑t), Winding A z = 1 := by
  intro A
  refine ⟨appendCycle (roundCycle _ _) (scaleCycle _ (roundCycle _ _)),
    p098_l41.mp (annHomology hr k l p),fun z hz => ?_⟩
  exact (exercise_4_1_8 (z := z) (hr.trans_lt l.1) u (l.sub p) (k.sub p)).2.1
    (by rw [dist_eq_norm]; exact hz.1) (by rw [dist_eq_norm]; exact WithTop.coe_lt_coe.mp hz.2)
abbrev NestedCircleCycle := @p105_l17

def moment (f : ℂ → ℂ) (p : ℂ) (s : ℝ) (n : ℤ) :=
  τ⁻¹ * ∮ w in C(p,s), f w / (w-p)^(n+1)

theorem p106_l75 (hr : 0 ≤ r) (l : Fits r R s) (k : Fits r R t)
    (d : Holomorphic f (Ann p r R)) : moment f p s = moment f p t := by
  funext n
  have c := corollary_4_2_5 (openAnn p r R)
    (f := fun w => f w / (w-p)^(n+1))
    (fun w hw => (d w hw).div ((differentiableAt_id'.sub_const p).zpow
      (Or.inl (annAvoid hr hw))) (zpow_ne_zero _ (annAvoid hr hw)))
    (roundCycle (hr.trans_lt l.1) (l.sub p)) (roundCycle (hr.trans_lt k.1) (k.sub p))
    (by rw [roundTrace]; exact l.sub p) (by rw [roundTrace]; exact k.sub p) (annHomology hr l k p)
  rw [roundAlong,roundAlong] at c
  unfold moment; rw [c]
abbrev RadiusIndependentMoments := @p106_l75

theorem p105_l30 (hr : 0 ≤ r) (l : Fits r R s) (k : Fits r R t)
    (d : Holomorphic f (Ann p r R)) (a : s < ‖z-p‖) (b : ‖z-p‖ < t) :
    f z = transform p t f z - transform p s f z := by
  let A := roundChain (hr.trans_lt k.1) (k.sub p)
  let B := roundChain (hr.trans_lt l.1) (l.sub p)
  have c : Cycle (difference A B) := appendCycle (roundCycle _ _) (scaleCycle _ (roundCycle _ _))
  have m : trace (difference A B) = sphere p t ∪ sphere p s := by
    rw [difference,traceAdd,traceScale,roundTrace,roundTrace]
  have h := theorem_4_2_2 (openAnn p r R) d c (by rw [m]; exact union_subset (k.sub p) (l.sub p))
    (p098_l41.mp (annHomology hr k l p))
    (z := z) ⟨l.1.trans a,(WithTop.coe_lt_coe.mpr b).trans k.2⟩
    (by simp [m,mem_sphere,dist_eq_norm,b.ne,a.ne'])
  rw [windSub,(exercise_4_1_6 _ _).1 (by rwa [mem_ball,dist_eq_norm]),
    (exercise_4_1_6 _ _).2 (by rwa [mem_closedBall,dist_eq_norm,not_le]),sub_zero,one_mul,
    CauchySum,subtractAlong,roundAlong,roundAlong,mul_sub] at h
  exact h
abbrev AnnularCauchySplit := @p105_l30

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
