import Trench.IntroductionToRealAnalysis.Chapter05.Signs
import Trench.IntroductionToRealAnalysis.Chapter05.Squares
import Trench.IntroductionToRealAnalysis.Chapter05.Cubics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Real Set Filter
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed)

def quart (a : ℝ) (z : E 2) := (z 0-z 1)^2+a*(z 0^4+z 1^4)
def quartRow (a : ℝ) (z : E 2) :=
  ![2*(z 0-z 1)+4*a*z 0^3,-2*(z 0-z 1)+4*a*z 1^3]
def quartH (a : ℝ) (z : E 2) := ![![2+12*a*z 0^2,-2],![-2,2+12*a*z 1^2]]

theorem quartRows (a : ℝ) (x : E 2) : rowAt (quart a) x (quartRow a x) := by
  intro i; have d := ray x (axis i)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  convert! (((d 0).sub (d 1)).pow 2).add
    ((((d 0).pow 4).add ((d 1).pow 4)).const_mul a) using 1
  fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply,quartRow] <;> ring

theorem quartMatrix (a : ℝ) (x : E 2) : tableAt (quart a) x (quartH a x) := by
  apply fromRow (g := quartRow a) (Eventually.of_forall (quartRows a))
  intro i j; have d := ray x (axis j)
  fin_cases i
  · unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    convert! (((d 0).sub (d 1)).const_mul 2).add (((d 0).pow 3).const_mul (4*a)) using 1
    fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply,quartH] <;> ring
  · unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    convert! (((d 0).sub (d 1)).const_mul (-2)).add (((d 1).pow 3).const_mul (4*a)) using 1
    fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply,quartH] <;> ring

theorem exercise_5_4_21_a (a : ℝ) : p345_l09 (quart a) 0 ∧
    ∀ v, definition_5_4_7 2 (quart a) 0 v = 2*(v 0-v 1)^2 ∧
      0 ≤ definition_5_4_7 2 (quart a) 0 v := by
  have e (i j : Fin 2) : slice (slice (quart a) i) j 0 = quartH a 0 i j :=
    (quartMatrix a 0 i j).lineDeriv
  refine ⟨fun i => ?_,fun v => ?_⟩
  · have l := quartRows a 0 i
    fin_cases i <;> simpa [quartRow] using l
  · suffices h : definition_5_4_7 2 (quart a) 0 v = 2*(v 0-v 1)^2 from
      ⟨h,h.symm ▸ (by positivity : 0 ≤ 2*(v 0-v 1)^2)⟩
    simp [definition_5_4_7,Fin.sum_univ_succ,e,quartH]; ring

def determinant (f : E 2 → ℝ) (x : E 2) := Mixed f 0 0 x*Mixed f 1 1 x-(Mixed f 1 0 x)^2

theorem exercise_5_4_21_b_corrected (a : ℝ) : determinant (quart a) 0 = 0 := by
  have q (i j : Fin 2) : Mixed (quart a) j i 0 = quartH a 0 i j :=
    (quartMatrix a 0 i j).lineDeriv
  norm_num [determinant,q,quartH]

theorem exercise_5_4_21_c : IsLocalMin (quart 1) 0 ∧ ¬IsLocalExtr (quart (-1)) 0 := by
  constructor
  · apply Eventually.of_forall; intro z; simp [quart]; positivity
  · have a (v : E 2) : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    rintro (h|h)
    · obtain ⟨t,p,q⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ((a !₂[1,1]).eventually h)).exists
      have r : 0 < t := p
      norm_num [quart] at q; linarith [pow_pos r 4]
    · obtain ⟨t,p,hq,q⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
        ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)).and ((a !₂[1,0]).eventually h))).exists
      have r : 0 < t := p
      norm_num [quart] at q
      nlinarith [mul_pos (sq_pos_of_pos r) (show 0 < 1-t^2 by nlinarith)]

theorem corollary_5_4_11_counterexample :
    let f := quart 1
    ContDiff ℝ 3 f ∧ p345_l09 f 0 ∧ IsLocalMin f 0 ∧
      Mixed f 0 0 0*Mixed f 1 0 0-(Mixed f 1 0 0)^2 = -8 := by
  intro f
  have q (i j : Fin 2) : Mixed f j i 0 = quartH 1 0 i j :=
    (quartMatrix 1 0 i j).lineDeriv
  exact ⟨by unfold f quart; fun_prop,(exercise_5_4_21_a 1).1,exercise_5_4_21_c.1,
    by norm_num [q,quartH]⟩

theorem p365_l33_counterexample :
    let f := fun z : E 2 => z 0^2+z 0*z 1-z 1^2
    ContDiff ℝ 3 f ∧ p345_l09 f 0 ∧
      Mixed f 0 0 0*Mixed f 1 0 0-(Mixed f 1 0 0)^2 = 1 ∧ ¬IsLocalExtr f 0 := by
  intro f
  let g := fun z : E 2 => ![2*z 0+z 1,z 0-2*z 1]
  have d (x) : rowAt f x (g x) := by
    intro i
    have a := ray x (axis i)
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    convert! (((a 0).pow 2).add ((a 0).mul (a 1))).sub ((a 1).pow 2) using 1
    fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply,g] <;> ring
  have m (j : Fin 2) : Mixed f j 0 0 = ![2,1] j := by
    have b : HasPartial (fun z => g z 0) (![2,1] j) 0 j := by
      unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
      convert! ((ray 0 (axis j) 0).const_mul 2).add (ray 0 (axis j) 1) using 1
      fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply]
    have u : (fun z => part f z 0) = (fun z => g z 0) := funext fun z => (d z 0).lineDeriv
    change part (fun z => part f z 0) 0 j = _
    rw [u]; exact b.lineDeriv
  refine ⟨by unfold f; fun_prop,fun i => ?_,by norm_num [m],?_⟩
  · have b := d 0 i
    fin_cases i <;> simpa [g] using b
  have t (v : E 2) : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 (0:E 2)) := by
    simpa using ((show Continuous (fun s : ℝ => s • v) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  rintro (h|h)
  · obtain ⟨s,hs,q⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ((t !₂[0,1]).eventually h)).exists
    norm_num [f] at q
    exact (show 0 < s from hs).ne' q
  · obtain ⟨s,hs,q⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ((t !₂[1,0]).eventually h)).exists
    norm_num [f] at q
    exact (show 0 < s from hs).ne' q

theorem corollary_5_4_11_corrected {f : E 2 → ℝ} {x : E 2}
    (d : ∀ᶠ y in 𝓝 x, through 1 f y) (z : p345_l09 f x)
    (c : ContinuousAt (Mixed f 0 0) x) (e : ContinuousAt (Mixed f 1 1) x)
    (b : ContinuousAt (Mixed f 1 0) x) :
    (0 < determinant f x → (0 < Mixed f 0 0 x → IsLocalMin f x) ∧
      (Mixed f 0 0 x < 0 → IsLocalMax f x) ∧ IsLocalExtr f x) ∧
    (determinant f x < 0 → ¬IsLocalExtr f x) := by
  let A := Mixed f 0 0 x
  let B := Mixed f 1 0 x
  let C := Mixed f 1 1 x
  have eq : Mixed f 0 1 =ᶠ[𝓝 x] Mixed f 1 0 := by
    filter_upwards [eventually_eventually_nhds.mpr d] with y h
    have p (i) : nearby f y i := by
      filter_upwards [h] with w hw
      have l := hw.1.hasFDerivAt.hasLineDerivAt (axis i)
      rw [show part f w i = _ from l.lineDeriv]; exact l
    exact exercise_5_3_21_c (p 1) (p 0) (h.self_of_nhds.2 1) (h.self_of_nhds.2 0)
  have u : leaves (fun g => ContinuousAt g x) 2 f := by
    intro i j; fin_cases i <;> fin_cases j
    · exact c
    · exact b
    · exact b.congr eq.symm
    · exact e
  have l (j : ℕ) (hj : 0 < j) (hj' : j ≤ 1) (v : E 2) :
      definition_5_4_7 j f x v = 0 := by
    obtain rfl : j = 1 := by omega
    simp [definition_5_4_7,slice,show ∀ i, part f x i = 0 from fun i => (z i).lineDeriv]
  let p := definition_5_4_7 2 f x
  have form (v) : p v = A*v 0^2+2*B*v 0*v 1+C*v 1^2 := by
    have q (i j) : slice (slice f i) j x = Mixed f j i x := rfl
    simp [p,definition_5_4_7,Fin.sum_univ_succ,q,eq.self_of_nhds,A,B,C]; ring
  change (0 < A*C-B^2 → (0 < A → _) ∧ (A < 0 → _) ∧ _) ∧ (A*C-B^2 < 0 → _)
  constructor
  · intro h
    have an : A ≠ 0 := by intro q; rw [q] at h; nlinarith [sq_nonneg B]
    have w : p !₂[1,0] ≠ 0 := by simpa [form] using an
    have t := theorem_5_4_10 (k := 1) le_rfl d u l ⟨_,w⟩
    have s (v : E 2) (hv : v ≠ 0) : 0 < A*p v := by
      rw [form,show A*(A*v 0^2+2*B*v 0*v 1+C*v 1^2) =
        (A*v 0+B*v 1)^2+(A*C-B^2)*v 1^2 by ring]
      by_cases j : v 1 = 0
      · have a : v 0 ≠ 0 := fun q => hv (by ext i; fin_cases i <;> simp [j,q])
        simp [j]; positivity
      · positivity
    have a (q : 0 < A) := t.2.1 (fun v hv => pos_of_mul_pos_right (s v hv) q.le)
    have m (q : A < 0) := t.2.2 (fun v hv => by
      change 0 < -p v
      exact neg_pos.mpr (lt_of_not_ge fun h => (s v hv).not_ge (mul_nonpos_of_nonpos_of_nonneg q.le h)))
    exact ⟨a,m,an.lt_or_gt.elim (fun q => Or.inr (m q)) (fun q => Or.inl (a q))⟩
  · intro h
    obtain ⟨v,w,r⟩ : ∃ v w, p v*p w < 0 := by
      by_cases a : A = 0
      · by_cases q : C = 0
        · refine ⟨!₂[1,1],!₂[1,-1],?_⟩; simp [form,a,q]; nlinarith
        · refine ⟨!₂[0,1],!₂[C,-B],?_⟩
          simp [form]; nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero q) h]
      · refine ⟨!₂[1,0],!₂[-B,A],?_⟩
        simp [form]; nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero a) h]
    have w0 : p v ≠ 0 := fun a => by rw [a,zero_mul] at r; exact lt_irrefl _ r
    intro s
    rcases ((theorem_5_4_10 (k := 1) le_rfl d u l ⟨_,w0⟩).1 s).1 with t|t
    · exact r.not_ge (mul_nonneg (t v) (t w))
    · exact r.not_ge (mul_nonneg_of_nonpos_of_nonpos (t v) (t w))

abbrev SharedSemidefiniteSecondDifferential := @exercise_5_4_21_a -- 369:14-17
abbrev CorrectHessianDeterminantVanishes := @exercise_5_4_21_b_corrected -- 369:18-19
abbrev FlatMinimumVersusSaddle := @exercise_5_4_21_c -- 369:20-22
abbrev MixedEntryInPlaceOfSecondDiagonal := @corollary_5_4_11_counterexample -- 365:27-36
abbrev PositivePrintedDiscriminantAtASaddle := @p365_l33_counterexample -- 365:29-34
abbrev PlanarSecondDerivativeTest := @corollary_5_4_11_corrected -- 365:27-366:19

end Trench.IntroductionToRealAnalysis.Chapter05
