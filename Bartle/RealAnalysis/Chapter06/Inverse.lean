import Bartle.RealAnalysis.Chapter06.ChainExamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
variable {f g D : ℝ → ℝ} {A B : Set ℝ} {x y d e : ℝ} {n : ℕ}

theorem p176_l55 (a : x ∈ A) (u : UniqueDiffWithinAt ℝ A x)
    (p : MapsTo f A B) (v : LeftInvOn g f A) (h : HasDerivWithinAt f d A x)
    (k : HasDerivWithinAt g e B (f x)) : e*d = 1 :=
  UniqueDiffWithinAt.eq_deriv A u ((theorem_6_1_6 p h k).congr_of_mem (fun _ ht => (v ht).symm) a)
    (hasDerivWithinAt_id _ _)

theorem inverseSlope (p : MapsTo g B A) (r : LeftInvOn f g B)
    (b : y ∈ B) (c : ContinuousWithinAt g B y)
    (h : HasDerivWithinAt f d A (g y)) (z : d ≠ 0) :
    HasDerivWithinAt g (1/d) B y := by
  have t : Tendsto g (approach B y) (approach A (g y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨puncture.mp c, ?_⟩
    filter_upwards [inputs B y] with w hw
    exact ⟨p hw.1,fun H => hw.2 ((r hw.1).symm.trans ((congrArg f H).trans (r b)))⟩
  rw [p170_l39,one_div]
  refine (((p170_l39.mp h).comp t).inv₀ z).congr' ?_
  filter_upwards [inputs B y] with w hw
  simp only [Function.comp_apply,r hw.1,r b,inv_div]

theorem theorem_6_1_8 (a : x ∈ A) (m : MapsTo g (f '' A) A) (v : InvOn g f A (f '' A))
    (c : ContinuousOn g (f '' A)) (h : HasDerivWithinAt f d A x) (z : d ≠ 0) :
    HasDerivWithinAt g (1/d) (f '' A) (f x) :=
  inverseSlope m v.2 (mem_image_of_mem _ a) (c _ (mem_image_of_mem _ a))
    (by rwa [v.1 a]) z

theorem p177_l35 (a : x ∈ A) (u : UniqueDiffWithinAt ℝ A x)
    (p : MapsTo f A B) (v : LeftInvOn g f A) (h : HasDerivWithinAt f 0 A x) :
    ¬ DifferentiableWithinAt ℝ g B (f x) := fun k => by
  simpa using p176_l55 a u p v h k.hasDerivWithinAt

theorem theorem_6_1_9 (i : OrdConnected A) (s : p161_l33 f A)
    (h : ∀ x ∈ A, HasDerivWithinAt f (D x) A x) (z : ∀ x ∈ A, D x ≠ 0) :
    ∃ g, InvOn g f A (f '' A) ∧ ∀ y ∈ f '' A, HasDerivWithinAt g (1/D (g y)) (f '' A) y := by
  obtain ⟨_,g,m,v,_,c,_⟩ := theorem_5_6_5 i s (fun x hx => theorem_6_1_2 (h x hx))
  refine ⟨g,v,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [v.1 hx]
  exact theorem_6_1_8 hx m v c (h _ hx) (z _ hx)

theorem p177_l55 (v : LeftInvOn g f A) (h : ∀ y ∈ f '' A,
    HasDerivWithinAt g (1/D (g y)) (f '' A) y) (a : x ∈ A) :
    HasDerivWithinAt g (1/D x) (f '' A) (f x) := by
  simpa only [v a] using h (f x) (mem_image_of_mem f a)

theorem inverseWhole (h : ∀ x, HasDerivAt f (D x) x) (z : ∀ x, 0 < D x)
    (r : Function.Surjective f) : StrictMono f ∧ ∃ g, Function.LeftInverse g f ∧
      Function.RightInverse g f ∧ ∀ x, HasDerivAt g (1/D x) (f x) := by
  have s := strictMono_of_deriv_pos (f := f) fun x => by rw [(h x).deriv]; exact z x
  obtain ⟨g,v,H⟩ := theorem_6_1_9 ordConnected_univ (Or.inl (s.strictMonoOn univ))
    (D := D) (fun x _ => (h x).hasDerivWithinAt) (fun x _ => (z x).ne')
  have E : f '' univ = univ := by rw [image_univ,r.range_eq]
  refine ⟨s,g,fun x => v.1 (mem_univ x),fun x => v.2 (E.symm ▸ mem_univ x),fun x => ?_⟩
  have d := p177_l55 v.1 H (mem_univ x)
  rwa [E,hasDerivWithinAt_univ] at d

abbrev quint (x : ℝ) := x^5+4*x+3
theorem example_6_1_10_a : StrictMono quint ∧ ∃ g, Function.LeftInverse g quint ∧
    Function.RightInverse g quint ∧ Differentiable ℝ g ∧ HasDerivAt g (1/9) 8 := by
  have h (x : ℝ) : HasDerivAt quint (5*x^4+4) x := by
    simpa [quint] using ((hasDerivAt_pow 5 x).add ((hasDerivAt_id' x).const_mul 4)).add_const 3
  have s : Function.Surjective quint := by
    intro y
    let a := |y|+1
    have p : 0 < a := by unfold a; positivity
    have q : 0 < a^5 := by positivity
    obtain ⟨x,_,_,hx⟩ := theorem_5_3_7 ordConnected_univ
      (f := quint) (fun t _ => (h t).continuousAt.continuousWithinAt)
      (mem_univ (-a)) (mem_univ a) (k := y)
      (by unfold quint; rw [show (-a)^5 = -(a^5) by ring]; unfold a at *; linarith [neg_le_abs y,abs_nonneg y])
      (by unfold quint; unfold a at *; linarith [le_abs_self y,abs_nonneg y])
    exact ⟨x,hx⟩
  obtain ⟨m,g,l,r,d⟩ := inverseWhole h (fun t => by positivity) s
  have h₁ := d 1
  norm_num [quint] at h₁
  refine ⟨m,g,l,r,fun y => ?_,h₁⟩
  obtain ⟨x,rfl⟩ := s y
  exact (d x).differentiableAt

theorem flatMonomial (hn : 1 < n) : HasDerivAt (fun t : ℝ => t^n) 0 0 := by
  simpa [zero_pow (show n-1 ≠ 0 by omega)] using hasDerivAt_pow n (0:ℝ)

theorem example_6_1_10_b (hn : 0 < n) (e : Even n) :
    (∀ y : ℝ, 0 < y → HasDerivAt (rootN n) ((n:ℝ)⁻¹*y^((n:ℝ)⁻¹-1)) y) ∧
    ¬ DifferentiableWithinAt ℝ (rootN n) (Ici 0) 0 := by
  refine ⟨fun _ h => Real.hasDerivAt_rpow_const (.inl h.ne'),?_⟩
  have p := p177_l35 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (uniqueDiffWithinAt_Ici 0)
    (show MapsTo (fun x : ℝ => x^n) (Ici 0) (Ici 0) from fun x h => mem_Ici.mpr (pow_nonneg (mem_Ici.mp h) _))
    (figure_5_6_5 hn).2.2.1 (flatMonomial (show 1 < n by obtain ⟨k,hk⟩ := e; omega)).hasDerivWithinAt
  simpa [zero_pow hn.ne'] using p

theorem example_6_1_10_c (hn : 1 < n) (o : Odd n) :
    (∀ y : ℝ, y ≠ 0 → HasDerivAt (oddRoot n) (1/(n*(oddRoot n y)^(n-1))) y) ∧
    ¬ DifferentiableAt ℝ (oddRoot n) 0 := by
  constructor
  · intro y hy
    have z : oddRoot n y ≠ 0 := fun h => hy (by
      have t := (p166_l15 o y).2; rw [h,zero_pow o.pos.ne'] at t; exact t.symm)
    rw [one_div]
    exact HasDerivAt.of_local_left_inverse (figure_5_6_7 o).2.continuousAt
      (hasDerivAt_pow n _) (by positivity) (Eventually.of_forall fun x => (p166_l15 o x).2)
  have t := p177_l35 (mem_univ 0) uniqueDiffWithinAt_univ (mapsTo_univ (fun t : ℝ => t^n) univ)
    (g := oddRoot n) (fun {_} _ => (p166_l15 o _).1) (flatMonomial hn).hasDerivWithinAt
  simpa [zero_pow o.pos.ne',differentiableWithinAt_univ] using t

theorem example_6_1_10_d {r : ℚ} (_ : 0 < r) :
    (∀ x : ℝ, 0 < x → HasDerivAt (fun t => t^(r:ℝ)) (r*x^((r:ℝ)-1)) x) ∧
    (1 < r → HasDerivWithinAt (fun t : ℝ => t^(r:ℝ)) 0 (Ici 0) 0) := by
  refine ⟨fun _ h => Real.hasDerivAt_rpow_const (.inl h.ne'),fun h => ?_⟩
  have H : 1 < (r:ℝ) := by exact_mod_cast h
  simpa [Real.zero_rpow (sub_ne_zero.mpr H.ne')] using
    (Real.hasDerivAt_rpow_const (x := 0) (.inr H.le)).hasDerivWithinAt (s := Ici 0)

theorem inverseEnd {F G : ℝ → ℝ} {a b : ℝ} (h : a < b) (u : x ∈ Icc a b)
    (m : MapsTo F (Icc a b) (Icc (-1) 1)) (i : LeftInvOn G F (Icc a b))
    (d : HasDerivAt F 0 x) : ¬ DifferentiableWithinAt ℝ G (Icc (-1) 1) (F x) :=
  p177_l35 u (uniqueDiffOn_Icc h x u) m i d.hasDerivWithinAt

theorem example_6_1_10_e : InvOn arcsin sin (Icc (-(π/2)) (π/2)) (Icc (-1) 1) ∧
    (∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt arcsin (1/√(1-y^2)) y) ∧
    (∀ y ∈ ({-1,1} : Set ℝ), ¬ DifferentiableWithinAt ℝ arcsin (Icc (-1) 1) y) := by
  have a : -(π/2) < π/2 := by linarith [pi_pos]
  have u : LeftInvOn arcsin sin (Icc (-(π/2)) (π/2)) := fun _ h => arcsin_sin' h
  refine ⟨⟨u,fun _ h => sin_arcsin h.1 h.2⟩,fun _ h =>
    Real.hasDerivAt_arcsin h.1.ne' h.2.ne,?_⟩
  rintro _ (rfl|rfl)
  · simpa using inverseEnd a (left_mem_Icc.mpr a.le) (mapsTo_sin _) u
      (by simpa using Real.hasDerivAt_sin (-(π/2)))
  simpa using inverseEnd a (right_mem_Icc.mpr a.le) (mapsTo_sin _) u
    (by simpa using Real.hasDerivAt_sin (π/2))

abbrev InverseProduct := @p176_l55
abbrev InverseDerivative := @theorem_6_1_8
abbrev NoInverseAtFlat := @p177_l35
abbrev InverseDerivativeFunction := @theorem_6_1_9
abbrev SlopeAtCorrespondingInput := @p177_l55
abbrev QuinticInverse := @example_6_1_10_a
abbrev EvenRootDerivative := @example_6_1_10_b
abbrev OddRootDerivative := @example_6_1_10_c
abbrev FractionalDerivative := @example_6_1_10_d
abbrev ArcsineDerivative := @example_6_1_10_e

end
end Bartle.RealAnalysis.Chapter06
