import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Fibers
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.IntegralC1

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {E : Set (R n)}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "I" => Icc (0:ℝ) 1


variable {f : (R n) → ℝ} {g : (R n) → R n} {p : Fin n}


local notation "seg" => theorem_10_38_segment

def theorem_10_38_integrand (p : Fin n) (g : (R n) → R n) (f : (R n) → ℝ)
    (x : R n) (t : ℝ) := (x p - g x p) * f (seg g x t)
noncomputable abbrev VerticalIntegrand := @theorem_10_38_integrand
local notation "H" => theorem_10_38_integrand

theorem helper_integrand_diff (o : IsOpen E) (v : Convex ℝ E) (p : Fin n)
    (c : ContDiffOn ℝ 1 f E) (b : ContDiffOn ℝ 1 g E) (m : MapsTo g E E)
    (x) (hx : x ∈ E) (t) (ht : t ∈ I) :
    ContDiffAt ℝ 1 (uncurry (H p g f)) (x,t) := by
  have a : ContDiffAt ℝ 1 (fun z : (R n) × ℝ => g z.1) (x,t) :=
    (b.contDiffAt (o.mem_nhds hx)).comp _ contDiffAt_fst
  have u : ContDiffAt ℝ 1 (fun z : (R n) × ℝ => seg g z.1 z.2) (x,t) :=
    a.add (contDiffAt_snd.smul (contDiffAt_fst.sub a))
  exact ((contDiffAt_pi.mp contDiffAt_fst p).sub (contDiffAt_pi.mp a p)).mul
    ((c.contDiffAt (o.mem_nhds (helper_segment_maps v m hx ht))).comp (x,t) u)
noncomputable abbrev SmoothVerticalIntegrand := @helper_integrand_diff

theorem helper_vertical_identity (o : IsOpen E) (v : Convex ℝ E)
    (c : ContDiffOn ℝ 1 f E) (h : ∀ x ∈ E, ∀ j > p, fderiv ℝ f x (vec j) = 0)
    (b : ContDiffOn ℝ 1 g E) (m : MapsTo g E E)
    (r : ∀ x ∈ E, ∀ i < p, g x i = x i)
    (s : ∀ x ∈ E, ∀ j ≥ p, fderiv ℝ g x (vec j) = 0)
    {x} (hx : x ∈ E) {j} (hj : j ≥ p) {t} (ht : t ∈ I) :
    HasDerivAt (fun u => (vec j : R n) p * (u * f (seg g x u)))
      (fderiv ℝ (fun y => H p g f y t) x (vec j)) t := by
  have z := helper_segment_maps v m hx ht
  have a := ((c.contDiffAt (o.mem_nhds z)).differentiableAt one_ne_zero).hasFDerivAt
  have q := ((b.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  let l : (R n) →L[ℝ] ℝ := ContinuousLinearMap.proj p
  have w := (l.hasFDerivAt.sub (l.hasFDerivAt.comp x q))
  have d := q.add (((hasFDerivAt_id x).sub q).const_smul t)
  have e : HasFDerivAt (fun y => H p g f y t) _ x := w.mul (a.comp x d)
  rw [e.fderiv]
  have u := ((hasDerivAt_id' t).mul (a.comp_hasDerivAt t
    (helper_segment_deriv (g := g) x t))).const_mul ((vec j : R n) p)
  convert! u using 1
  have k := theorem_10_38_direction h z (x - g x) (fun i hi => sub_eq_zero.mpr (r x hx i hi).symm)
  have y := theorem_10_38_direction h z (vec j) (fun i hi => by
    simp [Pi.single_apply,ne_of_lt (lt_of_lt_of_le hi hj)])
  rw [k]
  simp [l,s x hx j hj,y,comp_def]
  ring
noncomputable abbrev VerticalProductRule := @helper_vertical_identity

theorem theorem_10_38 (o : IsOpen E) (v : Convex ℝ E)
    (c : ContDiffOn ℝ 1 f E) (h : ∀ x ∈ E, ∀ j > p, fderiv ℝ f x (vec j) = 0) :
    ∃ F : (R n) → ℝ, ContDiffOn ℝ 1 F E ∧ ∀ x ∈ E,
      fderiv ℝ F x (vec p) = f x ∧ ∀ j > p, fderiv ℝ F x (vec j) = 0 := by
  obtain ⟨g,b,m,r,s⟩ := theorem_10_38_section o v p
  let F := fun x => ∫ t in I, H p g f x t
  have l := helper_integrand_diff o v p c b m
  obtain ⟨d,a⟩ := helper_integral_c1 o _ l
  refine ⟨F,d,fun x hx => ?_⟩
  have q (j : Fin n) (hj : j ≥ p) : fderiv ℝ F x (vec j) = (vec j : R n) p * f x := by
    let G := fun u : ℝ => (vec j : R n) p * (u * f (seg g x u))
    have w : G 1 - G 0 = (vec j : R n) p * f x := by simp [G,theorem_10_38_segment]
    unfold F
    rw [a x hx, integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,← w]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le zero_le_one]
      exact fun t ht => helper_vertical_identity o v c h b m r s hx hj ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have k : ContinuousAt (fun t => (x,t)) t := continuousAt_const.prodMk continuousAt_id
    have e (u : ℝ) (hu : u ∈ I) : fderiv ℝ (fun y => H p g f y u) x =
        (fderiv ℝ (uncurry (H p g f)) (x,u)).comp (ContinuousLinearMap.inl ℝ (R n) ℝ) := by
      have d' : HasFDerivAt (fun y : R n => (y,u)) (ContinuousLinearMap.inl ℝ (R n) ℝ) x :=
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
      exact (((l x hx u hu).differentiableAt one_ne_zero).hasFDerivAt.comp x d').fderiv
    exact ((((l x hx t ht).continuousAt_fderiv one_ne_zero).comp k).clm_apply
      (continuousAt_const (y := ((vec j : R n), (0:ℝ))))).continuousWithinAt.congr
        (fun u hu => by rw [e u hu]; rfl) (by rw [e t ht]; rfl)
  exact ⟨by simpa using q p le_rfl,fun j hj => by simpa [Pi.single_apply,hj.ne] using q j hj.le⟩
noncomputable abbrev VerticalPrimitive := @theorem_10_38

theorem theorem_10_38_projection (o : IsOpen E) (v : Convex ℝ E) {l : ℕ} (a : l ≤ n) :
    let π : (R n) → R l := fun x i => x (Fin.castLE a i)
    IsOpen (π '' E) ∧ Convex ℝ (π '' E) := by
  let T : (R n) →L[ℝ] (R l) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (Fin.castLE a i)
  have q : Injective (Fin.castLE a) := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val n) h)
  have u : Surjective T := by
    intro y
    exact ⟨Function.extend (Fin.castLE a) y 0,funext fun i => q.extend_apply y 0 i⟩
  exact ⟨T.isOpenMap u E o,v.linear_image T.toLinearMap⟩
noncomputable abbrev OpenConvexProjection := @theorem_10_38_projection

theorem theorem_10_38_factor (o : IsOpen E) (v : Convex ℝ E)
    (c : ContDiffOn ℝ 1 f E) (h : ∀ x ∈ E, ∀ j > p, fderiv ℝ f x (vec j) = 0) :
    ∃ φ : (R (p.val+1)) → ℝ, ∀ x ∈ E, f x = φ (fun i => x (Fin.castLE p.isLt i)) := by
  let π : (R n) → R (p.val+1) := fun x i => x (Fin.castLE p.isLt i)
  have e (y : R (p.val+1)) : ∃ x, y ∈ π '' E → x ∈ E ∧ π x = y := by
    by_cases u : y ∈ π '' E
    · obtain ⟨x,a,b⟩ := u
      exact ⟨x,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun t => (u t).elim⟩
  choose g a using e
  refine ⟨f ∘ g,fun x hx => ?_⟩
  obtain ⟨b,j⟩ := a (π x) (mem_image_of_mem _ hx)
  apply theorem_10_38_fiber o v c h hx b
  exact fun i hi => congrFun j.symm ⟨i.val,Nat.lt_succ_of_le hi⟩
noncomputable abbrev ProjectedCoefficient := @theorem_10_38_factor

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
