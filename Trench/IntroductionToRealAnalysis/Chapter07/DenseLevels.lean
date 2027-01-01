import Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
import Trench.IntroductionToRealAnalysis.Chapter07.Layers

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Real
open Chapter02.RealFunctions (rationals)
open Lebl.BasicAnalysis1.Chapter05 (Has area RI)
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] {a b : X ι} {f : X ι → ℝ} {m M : ℝ}

lemma denseExtremes (h : ∀ x ∈ Icc a b, f x ∈ Icc m M)
    (k : ∀ u v : X ι, Icc u v ⊆ Icc a b → (∀ i, u i < v i) →
      m ∈ f '' Icc u v ∧ M ∈ f '' Icc u v) :
    lower (Icc a b) f = m * volume.real (Icc a b) ∧
    upper (Icc a b) f = M * volume.real (Icc a b) := by
  have t (P : Grid ι) (d : Code P) :
      let B := Block (Icc a b) P d
      sInf (f '' B) * volume.real B = m * volume.real B ∧
      sSup (f '' B) * volume.real B = M * volume.real B := by
    intro B
    have sub : B ⊆ Icc a b := fun _ z => z.1
    obtain ⟨u,v,e,w⟩ := p092_l45 a b P d
    change B = Icc u v at e
    by_cases l : volume.real B = 0
    · simp [l]
    have p : u ≤ v := nonempty_Icc.mp (by
      rw [← e]; exact nonempty_iff_ne_empty.mpr fun z => l (by simp [z]))
    have q : ∀ i, u i < v i := by
      intro i
      refine (p i).lt_of_ne fun z => l ?_
      apply (w p).trans
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr z.symm)
    obtain ⟨i,j⟩ := k u v (e ▸ sub) q
    rw [← e] at i j
    have y : IsLeast (f '' B) m := ⟨i,by rintro _ ⟨x,hx,rfl⟩; exact (h _ (sub hx)).1⟩
    have z : IsGreatest (f '' B) M := ⟨j,by rintro _ ⟨x,hx,rfl⟩; exact (h _ (sub hx)).2⟩
    exact ⟨congrArg (· * volume.real B) y.csInf_eq,congrArg (· * volume.real B) z.csSup_eq⟩
  have l : L (Icc a b) f = fun _ => m * volume.real (Icc a b) := by
    funext P; rw [← (p092_l50 isCompact_Icc P).2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => (t P d).1
  have u : U (Icc a b) f = fun _ => M * volume.real (Icc a b) := by
    funext P; rw [← (p092_l50 isCompact_Icc P).2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => (t P d).2
  change sSup (range (L (Icc a b) f)) = _ ∧ sInf (range (U (Icc a b) f)) = _
  simp [l,u]

lemma bothKinds {u v : ℝ} (h : u < v) :
    (∃ x ∈ Icc u v, x ∈ rationals) ∧ ∃ x ∈ Icc u v, x ∉ rationals := by
  obtain ⟨q,l,r⟩ := exists_rat_btwn h
  obtain ⟨t,n,i,j⟩ := exists_irrational_btwn h
  exact ⟨⟨q,⟨l.le,r.le⟩,mem_range_self q⟩,t,⟨i.le,j.le⟩,n⟩

def fourLevels (x : Plane) : ℝ :=
  (if x 0 ∈ rationals then 0 else 2) + (if x 1 ∈ rationals then 0 else 1)

theorem exercise_7_1_6 {a b c d : ℝ} (p : a ≤ b) (q : c ≤ d) :
    upper (planeBox a b c d) fourLevels = 3*(b-a)*(d-c) ∧
      lower (planeBox a b c d) fourLevels = 0 := by
  have h : ∀ x ∈ planeBox a b c d, fourLevels x ∈ Icc 0 3 := by
    intro x _; unfold fourLevels; split_ifs <;> norm_num
  have k := denseExtremes h (by
    intro u v _ w
    obtain ⟨⟨x,l,e⟩,y,r,n⟩ := bothKinds (w 0)
    obtain ⟨⟨s,i,j⟩,t,g,b⟩ := bothKinds (w 1)
    exact ⟨⟨![x,s],by simp [Pi.le_def,Fin.forall_fin_two,l.1,l.2,i.1,i.2],
              by simp [fourLevels,e,j]⟩,
      ![y,t],by simp [Pi.le_def,Fin.forall_fin_two,r.1,r.2,g.1,g.2],
        by norm_num [fourLevels,n,b]⟩)
  have l : (![a,c] : Plane) ≤ ![b,d] := by simp [Pi.le_def,Fin.forall_fin_two,p,q]
  simpa [planeBox,(volumes l).1,BoxVolume,p091_l17,Fin.prod_univ_two,mul_assoc] using k.symm

def rationalTrace := {x : Line | x ∈ cube (Fin 1) ∧ x 0 ∈ rationals}

theorem answer_7_3_1 :
    Disjoint rationals rationalsᶜ ∧ rationals ∪ rationalsᶜ = univ ∧
    Dense rationals ∧ Dense rationalsᶜ := by
  refine ⟨disjoint_left.mpr (fun _ h k => k h),union_compl_self _,?_,?_⟩
  · intro x
    rw [Metric.mem_closure_iff]
    intro ε e
    obtain ⟨q,l,u⟩ := exists_rat_btwn (show x-ε < x+ε by linarith)
    exact ⟨q,mem_range_self q,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨y,p,l,u⟩ := exists_irrational_btwn (show x-ε < x+ε by linarith)
  exact ⟨y,p,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩

theorem exercise_7_3_1 :
    let s := rationalTrace
    let R := cube (Fin 1)
    let t := R \ s
    Disjoint s t ∧ s ∪ t = R ∧
    lower R (Chi s) + lower R (Chi t) ≠ lower R (Chi (s ∪ t)) ∧
    upper R (Chi s) + upper R (Chi t) ≠ upper R (Chi (s ∪ t)) := by
  intro s R t
  have u : s ∪ t = R := by
    have H : s ⊆ R := fun _ h => h.1
    ext x; simp only [t,mem_union,mem_diff]; grind
  have V : volume.real R = 1 := by simp [measureReal_def,R,cubeVolume]
  have b (z : Set Line) : ∀ x ∈ R, Chi z x ∈ Icc 0 1 := by
    intro x _; by_cases h : x ∈ z <;> simp [Chi,p123_l08,h]
  have p (a b : Line) (h : Icc a b ⊆ R) (w : ∀ i, a i < b i) :
      (∃ x ∈ Icc a b, x ∈ s ∧ x ∉ t) ∧ (∃ y ∈ Icc a b, y ∉ s ∧ y ∈ t) := by
    obtain ⟨⟨x,l,e⟩,y,r,n⟩ := bothKinds (w 0)
    have q : (fun _ => x) ∈ Icc a b := by
      constructor <;> intro i <;> fin_cases i; exact l.1; exact l.2
    have z : (fun _ => y) ∈ Icc a b := by
      constructor <;> intro i <;> fin_cases i; exact r.1; exact r.2
    exact ⟨⟨_,q,⟨h q,e⟩,fun v => v.2 ⟨h q,e⟩⟩,_,z,fun v => n v.2,h z,fun v => n v.2⟩
  have A := denseExtremes (b s) (by
    intro a b h w; obtain ⟨⟨x,l,e,_⟩,y,r,n,_⟩ := p a b h w
    exact ⟨⟨_,r,indicator_of_notMem n _⟩,_,l,indicator_of_mem e _⟩)
  have B := denseExtremes (b t) (by
    intro a b h w; obtain ⟨⟨x,l,_,e⟩,y,r,_,n⟩ := p a b h w
    exact ⟨⟨_,l,indicator_of_notMem e _⟩,_,r,indicator_of_mem n _⟩)
  have C := denseExtremes (a := (0:Line)) (b := 1) (m := 1) (M := 1) (f := Chi R)
    (fun x hx => by simp [Chi,p123_l08,show x ∈ R from hx]) (by
      intro a b h w
      have l : a ∈ Icc a b := left_mem_Icc.mpr (fun i => (w i).le)
      exact ⟨⟨_,l,indicator_of_mem (h l) _⟩,_,l,indicator_of_mem (h l) _⟩)
  refine ⟨disjoint_left.mpr (fun _ l r => r.2 l),u,?_⟩
  rw [u,A.1,A.2,B.1,B.2,C.1,C.2,V]; norm_num

theorem p524_l53 : Jordan (closure rationalTrace) ∧ ¬ Jordan rationalTrace := by
  let R := cube (Fin 1)
  have J : Jordan R := fromBoundary isCompact_Icc.isBounded (boxNull _ _)
  have H : rationalTrace ⊆ R := fun _ h => h.1
  have E : closure rationalTrace = R := by
    refine Subset.antisymm (closure_minimal H isClosed_Icc) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε e
    have l : max 0 (x 0-ε) < min 1 (x 0+ε) :=
      max_lt (lt_min zero_lt_one (by linarith [show 0 ≤ x 0 from hx.1 0]))
        (lt_min (by linarith [show x 0 ≤ 1 from hx.2 0]) (by linarith))
    obtain ⟨q,a,b⟩ := exists_rat_btwn l
    obtain ⟨r,s⟩ := max_lt_iff.mp a
    obtain ⟨p,t⟩ := lt_min_iff.mp b
    refine ⟨fun _ => q,⟨⟨fun _ => r.le,fun _ => p.le⟩,mem_range_self q⟩,
      (dist_pi_lt_iff e).mpr fun i => ?_⟩
    fin_cases i; rw [Real.dist_eq,abs_lt]; constructor <;> linarith!
  refine ⟨E.symm ▸ J,fun k => ?_⟩
  have z := measure_mono_null (show rationalTrace ⊆ {x : Line | x 0 ∈ rationals}
    from fun _ h => h.2) (ratWall 0)
  have v : volume (closure rationalTrace) = 0 :=
    (measure_congr (closure_ae_eq_of_null_frontier (nullBoundary k))).trans z
  rw [E,cubeVolume] at v
  exact one_ne_zero v

def switched (x y : ℝ) := if y ∈ rationals then 2*x*y else y
lemma switchAcross (y : ℝ) : Has (fun x => switched x y) 0 1 y := by
  by_cases h : y ∈ rationals
  · simp only [switched,h,if_true]
    convert affine zero_le_one (2*y) 0 using 1
    all_goals first | funext x; ring | ring
  simpa [switched,h] using constant zero_le_one y

theorem exercise_7_2_8_c :
    (∀ z, twice 0 1 (fun _ => 0) (fun _ => 1)
      (fun y x => switched x y + switched x z) (z+1/2)) ∧
    Has (fun z => z+1/2) 0 1 1 := by
  constructor
  · intro z
    refine rows (fun y => y+z) (fun y _ => ?_) ?_
    · obtain ⟨p,h⟩ := switchAcross y
      obtain ⟨q,k⟩ := switchAcross z
      simpa only [h,k] using Lebl.BasicAnalysis1.Chapter05.exercise_5_2_2 p q
    convert affine zero_le_one 1 z using 1 <;> simp <;> ring
  convert affine zero_le_one 1 (1/2) using 1 <;> norm_num

abbrev RationalityExtremes := @exercise_7_1_6 -- 470:32-55
abbrev DenseComplementBreaksBothSums := @exercise_7_3_1 -- 524:22-43
abbrev DisjointDensePartitionOfTheLine := @answer_7_3_1 -- 575:110-110
abbrev JordanClosureConverseFails := @p524_l53 -- 524:52-53
abbrev IntegrateCommonSlopeFirst := @exercise_7_2_8_c -- 492:51-66
end Trench.IntroductionToRealAnalysis.Chapter07
