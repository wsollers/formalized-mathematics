import Trench.IntroductionToRealAnalysis.Chapter05.Transforms
import Trench.IntroductionToRealAnalysis.Chapter05.Cubics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed alongLine)

theorem scalarChain {n : ℕ} {g : ℝ → E n} {f : E n → ℝ} {x : ℝ} {v : Fin n → ℝ}
    (p : DifferentiableAt ℝ f (g x)) (d : ∀ i, HasDerivAt (fun t => g t i) (v i) x) :
    HasDerivAt (f ∘ g) (∑ i, part f (g x) i*v i) x := by
  have h : DifferentiableAt ℝ g x :=
    (differentiableAt_piLp 2).mpr fun i => (d i).differentiableAt
  have r (i : Fin n) : deriv g x i = v i :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (g x) i).comp_hasDerivAt x h.hasDerivAt).unique (d i)
  simpa only [r,Function.comp_def] using p356_l103 h.hasDerivAt p

theorem example_5_4_4 {f : E 3 → ℝ} {y : E 2 → ℝ} {z : ℝ → ℝ} {x a : ℝ}
    (dz : HasDerivAt z a x) (dy : DifferentiableAt ℝ y !₂[x,z x])
    (df : DifferentiableAt ℝ f !₂[x,y !₂[x,z x],z x]) :
    let p := part f !₂[x,y !₂[x,z x],z x]
    let q := part y !₂[x,z x]
    HasDerivAt (fun t => f !₂[t,y !₂[t,z t],z t]) (p 0+p 1*(q 0+q 1*a)+p 2*a) x := by
  intro p q
  have k := scalarChain (g := fun t => !₂[t,z t]) (f := y) (x := x) (v := ![1,a]) dy
    (by intro i; fin_cases i; exact hasDerivAt_id' _; exact dz)
  have l := scalarChain (g := fun t => !₂[t,y !₂[t,z t],z t]) (f := f) (x := x)
    (v := ![1,q 0+q 1*a,a]) df (by
      intro i; fin_cases i
      · exact hasDerivAt_id' _
      · simpa [Function.comp_def,q,Fin.sum_univ_succ] using k
      · exact dz)
  simpa [Function.comp_def,p,Fin.sum_univ_succ,add_assoc] using l

theorem verticalConst {h : E 2 → ℝ} (d : ∀ z, HasPartial h 0 z 1) (x y : ℝ) :
    h !₂[x,y] = h !₂[x,0] := by
  have q (t : ℝ) : HasDerivAt (fun u => h !₂[x,u]) 0 t := by
    have a (u : ℝ) : (!₂[x,0] : E 2)+u • axis 1 = !₂[x,u] := by
      ext i; fin_cases i <;> simp [axis,EuclideanSpace.single_apply]
    simpa only [a] using alongLine (d ((!₂[x,0] : E 2)+t • axis 1))
  exact is_const_of_deriv_eq_zero (fun t => (q t).differentiableAt) (fun t => (q t).deriv) y 0

theorem p368_l35 {h : E 2 → ℝ} (a : ∀ z, HasPartial h (part h z 0) z 0)
    (b : ∀ z, HasPartial (slice h 0) 0 z 1) :
    ∃ U V : ℝ → ℝ, ∀ x y, h !₂[x,y] = U x+V y := by
  refine ⟨fun x => h !₂[x,0],fun y => h !₂[0,y]-h !₂[0,0],fun x y => ?_⟩
  have l (v t : ℝ) : HasDerivAt (fun u => h !₂[u,v]) (part h !₂[t,v] 0) t := by
    have r (u : ℝ) : (!₂[0,v] : E 2)+u • axis 0 = !₂[u,v] := by
      ext i; fin_cases i <;> simp [axis,EuclideanSpace.single_apply]
    simpa only [r] using alongLine (a ((!₂[0,v] : E 2)+t • axis 0))
  have w (t : ℝ) : HasDerivAt (fun u => h !₂[u,y]-h !₂[u,0]) 0 t := by
    have e : part h !₂[t,y] 0 = part h !₂[t,0] 0 := verticalConst b t y
    simpa [e,Pi.sub_def] using! (l y t).sub (l 0 t)
  have q := is_const_of_deriv_eq_zero (fun t => (w t).differentiableAt) (fun t => (w t).deriv) x 0
  linarith

theorem exercise_5_4_14 {f : E 2 → ℝ} (a : Differentiable ℝ f)
    (b : ∀ j, Differentiable ℝ (slice f j)) (d : ∀ z, Mixed f 0 0 z = Mixed f 1 1 z) :
    ∃ U V : ℝ → ℝ, ∀ x y, f !₂[x,y] = U (x+y)+V (x-y) := by
  have g : Differentiable ℝ characteristic := by
    rw [differentiable_piLp]; intro i; fin_cases i <;> simp [characteristic] <;> fun_prop
  have l (z) : HasPartial (f ∘ characteristic) (part (f ∘ characteristic) z 0) z 0 := by
    have h := ((a.comp g) z).hasFDerivAt.hasLineDerivAt (axis 0)
    rw [show part (f ∘ characteristic) z 0 = _ from h.lineDeriv]; exact h
  have m (z) : HasPartial (slice (f ∘ characteristic) 0) 0 z 1 := by
    have h := exercise_5_4_12_a (x := z) (Eventually.of_forall a) (fun j => b j _)
    have s := (p355_l03 (f := f) (g := characteristic) (u := z) 0 1 (Eventually.of_forall g)
      (Eventually.of_forall fun w => a _) (fun j => b j _) (fun i => by
        have c (x) : part (fun y => characteristic y i) x 0 = 1 := by
          apply HasLineDerivAt.lineDeriv
          fin_cases i
          · simpa [HasLineDerivAt,characteristic,axis,EuclideanSpace.single_apply,Pi.add_def,Pi.sub_def] using! (ray x (axis 0) 0).add (ray x (axis 0) 1)
          · simpa [HasLineDerivAt,characteristic,axis,EuclideanSpace.single_apply,Pi.add_def,Pi.sub_def] using! (ray x (axis 0) 0).sub (ray x (axis 0) 1)
        unfold Mixed Lebl.BasicAnalysis2.Chapter08.p060_l06
        simp_rw [c]
        have t : HasPartial (fun _ : E 2 => (1:ℝ)) 0 z 1 := hasDerivAt_const _ _
        change HasPartial _ (lineDeriv ℝ (fun _ : E 2 => (1:ℝ)) z (axis 1)) z 1
        rw [t.lineDeriv]; exact t))
    rw [d,sub_self] at h
    rw [h,show Mixed (f ∘ characteristic) 1 0 z = _ from s.lineDeriv]
    exact s
  obtain ⟨U,V,w⟩ := p368_l35 l m
  refine ⟨fun t => U (t/2),fun t => V (t/2),fun x y => ?_⟩
  have r : characteristic !₂[(x+y)/2,(x-y)/2] = !₂[x,y] := by
    ext i; fin_cases i <;> simp [characteristic] <;> ring
  simpa only [Function.comp_apply,r] using w ((x+y)/2) ((x-y)/2)

theorem exercise_5_4_15 :
    ∃ (S : Set (E 2)) (f : E 2 → ℝ), definition_5_1_21 S ∧
      (∀ z ∈ S, DifferentiableAt ℝ f z ∧ HasPartial f 0 z 0) ∧
      ∃ x ∈ S, ∃ y ∈ S, x 1 = y 1 ∧ f x ≠ f y := by
  let A := {z : E 2 | z 0 < 0}
  let B := {z : E 2 | z 1 < 0}
  let C := {z : E 2 | 0 < z 0}
  let S := (A ∪ B) ∪ C
  let f := fun z : E 2 => if z 0 < 0 ∧ 0 < z 1 then z 1^2 else 0
  have o : IsOpen S := ((isOpen_lt (coord 0) continuous_const).union
    (isOpen_lt (coord 1) continuous_const)).union (isOpen_lt continuous_const (coord 0))
  have p (i : Fin 2) : Convex ℝ {z : E 2 | z i < 0} := by
    intro x hx y hy a b ha hb h
    change x i < 0 at hx; change y i < 0 at hy
    change a*x i+b*y i < 0
    rcases ha.eq_or_lt with rfl|q
    · simp at h; simpa [h] using hy
    · nlinarith [mul_neg_of_pos_of_neg q hx,mul_nonpos_of_nonneg_of_nonpos hb hy.le]
  have r : Convex ℝ C := by
    intro x hx y hy a b ha hb h
    change 0 < x 0 at hx; change 0 < y 0 at hy
    change 0 < a*x 0+b*y 0
    rcases ha.eq_or_lt with rfl|q
    · simp at h; simpa [h] using hy
    · positivity
  have c : IsPreconnected S := ((p 0).isPreconnected.union !₂[-1,-1]
    (by norm_num) (by norm_num) (p 1).isPreconnected).union !₂[1,-1]
      (Or.inr (by norm_num [B])) (by norm_num [C]) r.isPreconnected
  refine ⟨S,f,⟨S,o,c,Subset.rfl,subset_closure⟩,fun z hz => ?_,
    !₂[-1,1],by norm_num [S,A,B,C],!₂[1,1],by norm_num [S,A,B,C],rfl,by norm_num [f]⟩
  constructor
  · by_cases q : z 1 = 0
    · have w : HasFDerivAt f (p335_l10 (fun _ => 0)) z := by
        apply quadError _ 1 zero_lt_one
        intro v; simp [f,q,sq2]; split <;> simp <;> nlinarith
      exact w.differentiableAt
    by_cases a : z 0 < 0 ∧ 0 < z 1
    · apply (show DifferentiableAt ℝ (fun x : E 2 => x 1^2) z by fun_prop).congr_of_eventuallyEq
      filter_upwards [(coord 0).continuousAt.eventually (gt_mem_nhds a.1),
        (coord 1).continuousAt.eventually (lt_mem_nhds a.2)] with y h k using if_pos ⟨h,k⟩
    have e : z 1 < 0 ∨ 0 < z 0 := by
      simp only [S,A,B,C,mem_union,mem_setOf_eq] at hz; rcases hz with (h|h)|h
      · exact Or.inl (lt_of_le_of_ne (not_lt.mp (fun l => a ⟨h,l⟩)) q)
      · exact Or.inl h
      · exact Or.inr h
    apply (show DifferentiableAt ℝ (fun _ : E 2 => (0:ℝ)) z by fun_prop).congr_of_eventuallyEq
    rcases e with e|e
    · filter_upwards [(coord 1).continuousAt.eventually (gt_mem_nhds e)] with y h
      exact if_neg (fun b => h.not_gt b.2)
    · filter_upwards [(coord 0).continuousAt.eventually (lt_mem_nhds e)] with y h
      exact if_neg (fun b => h.not_gt b.1)
  · change HasDerivAt (fun t : ℝ => f (z+t • axis 0)) 0 0
    apply (hasDerivAt_const 0 (f z)).congr_of_eventuallyEq
    simp only [S,A,B,C,mem_union,mem_setOf_eq] at hz
    rcases hz with (a|a)|a
    · filter_upwards [gt_mem_nhds (neg_pos.mpr a)] with t ht
      simp [f,axis,EuclideanSpace.single_apply,a,show z 0+t < 0 by linarith]
    · exact Eventually.of_forall fun t => by simp [f,axis,EuclideanSpace.single_apply,a.not_gt]
    · filter_upwards [lt_mem_nhds (neg_neg_of_pos a)] with t ht
      simp [f,axis,EuclideanSpace.single_apply,a.not_gt,show ¬z 0+t < 0 by linarith]

abbrev NestedScalarChain := @example_5_4_4 -- 354:64-83
abbrev AdditiveSeparation := @p368_l35 -- 368:35-37
abbrev TravellingWaveDecomposition := @exercise_5_4_14 -- 368:35-39
abbrev DisconnectedHorizontalSections := @exercise_5_4_15 -- 368:40-43

end Trench.IntroductionToRealAnalysis.Chapter05
