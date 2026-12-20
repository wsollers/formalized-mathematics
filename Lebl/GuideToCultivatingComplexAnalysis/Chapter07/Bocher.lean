import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Punctures

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Chapter02 Chapter05
open scoped Topology
variable {U : Set ℂ} {p x y : ℂ} {u : ℂ → ℝ} {R r : ℝ}

lemma ringComparison : ∃ C > 0, ∀ p : ℂ, ∀ R r : ℝ, 0 < r → 2*r < R →
    ∀ v, positiveClass (ball p R \ {p}) v → ∀ x ∈ sphere p r, ∀ y ∈ sphere p r,
      v x ≤ C * v y := by
  let V := ball (0:ℂ) 2 \ {0}
  have o : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have s : sphere (0:ℂ) 1 ⊆ V := fun _ hz =>
    ⟨mem_ball.mpr ((mem_sphere.mp hz).trans_lt (by norm_num)),offCenter one_pos hz⟩
  have c : IsConnected V := ⟨⟨1,s (by simp [mem_sphere])⟩,puncturedConnected _ (by norm_num)⟩
  obtain ⟨C,a,h⟩ := corollary_7_2_8 o c s (isCompact_sphere _ _)
  refine ⟨C,a,fun p R r b l v g x hx y hy => ?_⟩
  let G := fun z : ℂ => p+r*z
  have n : (r:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  have m : MapsTo G V (ball p R \ {p}) := by
    rintro z ⟨hz,k⟩
    have j : ‖z‖ < 2 := by simpa [mem_ball] using hz
    exact ⟨by simp [G,mem_ball,dist_eq_norm,norm_mul,abs_of_pos b]; nlinarith,
      by simpa [G,n] using (show z ≠ 0 from k)⟩
  have S (w) (hw : w ∈ sphere p r) : (w-p)/r ∈ sphere (0:ℂ) 1 := by
    simp [mem_sphere,norm_div,← dist_eq_norm,mem_sphere.mp hw,abs_of_pos b,b.ne']
  have k : positiveClass V (v ∘ G) :=
    ⟨exercise_7_1_4_a o (fun z _ => by unfold G; fun_prop) m g.1,fun z hz => g.2 _ (m hz)⟩
  simpa [G,mul_div_cancel₀ _ n] using h _ k _ (S _ hx) _ (S _ hy)

def green (p : ℂ) (R : ℝ) (z : ℂ) := Real.log R - poleLog p z

lemma greenPos (m : x ∈ ball p R \ {p}) : 0 < green p R x := by
  rw [green,poleLog,← dist_eq_norm]
  exact sub_pos.mpr (Real.log_lt_log (dist_pos.mpr m.2) (mem_ball.mp m.1))

lemma greenTrace (z : ℂ) (hz : z ∈ sphere p r) :
    green p R z = Real.log R - Real.log r := by
  rw [green,poleLog,← dist_eq_norm,mem_sphere.mp hz]

lemma greenH (p : ℂ) (R : ℝ) : Harmonic (green p R) {p}ᶜ :=
  (hc (Real.log R)).sub (logH p)

lemma radialRigidity (a : 0 < R)
    (c : ContinuousOn u (closedBall p R \ {p})) (g : positiveClass (ball p R \ {p}) u)
    (e : EqOn u 0 (sphere p R)) :
    ∃ A ≥ 0, ∀ z ∈ ball p R \ {p}, u z = A*green p R z := by
  let D := ball p R \ {p}
  let S := (fun z => u z/green p R z) '' D
  have N : S.Nonempty := by
    have n : p+(R/2:ℝ) ∈ D := by
      simp [D,mem_ball,dist_eq_norm,abs_of_pos a,abs_of_pos (half_pos a),a.ne']; linarith
    exact ⟨_,mem_image_of_mem _ n⟩
  have L : 0 ∈ lowerBounds S := by
    rintro _ ⟨z,hz,rfl⟩
    exact div_nonneg (g.2 z hz) (greenPos hz).le
  let A := sInf S
  let v := u - A • green p R
  have b (z) (hz : z ∈ D) : 0 ≤ v z :=
    sub_nonneg.mpr ((le_div_iff₀ (greenPos hz)).mp (csInf_le ⟨0,L⟩ (mem_image_of_mem _ hz)))
  have k := (greenH p R).contDiffOn.continuousOn.mono
    (show closedBall p R \ {p} ⊆ {p}ᶜ from fun _ hw => hw.2)
  have K : ContinuousOn v (closedBall p R \ {p}) := c.sub (k.const_smul A)
  have H : Harmonic v D := g.1.sub ((greenH p R).const_smul.mono (fun _ hw => hw.2))
  have E (z) (hz : z ∈ sphere p R) : v z = 0 := by simp [v,e hz,greenTrace z hz]
  obtain ⟨C,B,T⟩ := ringComparison
  refine ⟨A,le_csInf N L,fun x hx => sub_eq_zero.mp (le_antisymm ?_ (b _ hx))⟩
  change v x ≤ 0
  by_contra! j
  let δ := v x/(C*green p R x)
  have P := greenPos hx
  have d : 0 < δ := div_pos j (mul_pos B P)
  obtain ⟨_,⟨y,hy,rfl⟩,t⟩ := exists_lt_of_csInf_lt N (show A < A+δ/2 by linarith)
  have Y := greenPos hy
  have w : v y < δ/2 * green p R y := by
    change u y-A*green p R y < _
    linarith [(div_lt_iff₀ Y).mp t]
  obtain ⟨r,l,i⟩ := exists_between (lt_min (half_pos a)
    (lt_min (dist_pos.mpr (show x ≠ p from hx.2)) (dist_pos.mpr (show y ≠ p from hy.2))))
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp i
  have h := T p R r l (by linarith) v ⟨H,b⟩
  have G : Harmonic (green p R) D := (greenH _ _).mono (fun _ hw => hw.2)
  have upper (z) (hz : z ∈ sphere p r) : v z ≤ C*(δ/2)*green p R z := by
    by_contra! m
    have q := annulusMax l hy.1 (lt_min_iff.mp r₂).2 ((k.const_smul (δ/2)).sub K)
      (G.const_smul.sub H) (fun z hz => by simp [E z hz,greenTrace z hz])
      (fun w hw => by
        rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonpos]
        apply (mul_le_mul_iff_right₀ B).mp
        rw [greenTrace w hw,← mul_assoc,← greenTrace z hz]
        exact m.le.trans (h z hz w hw))
    exact w.not_ge (sub_nonpos.mp q)
  have q := annulusMax l hx.1 (lt_min_iff.mp r₂).1 (K.sub (k.const_smul (C*(δ/2))))
    (H.sub G.const_smul) (fun z hz => by simp [E z hz,greenTrace z hz])
    (fun z hz => sub_nonpos.mpr (upper z hz))
  have v₁ : v x ≤ C*(δ/2)*green p R x := sub_nonpos.mp q
  have v₂ : δ*(C*green p R x) = v x := div_mul_cancel₀ _ (mul_pos B P).ne'
  linarith

theorem theorem_7_3_2 (o : IsOpen U) (hp : p ∈ U) (h : positiveClass (U \ {p}) u) :
    ∃ g, Harmonic g U ∧ ∃ C ≥ 0, ∀ z ∈ U \ {p}, u z = g z-C*Real.log ‖z-p‖ := by
  obtain ⟨R,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds hp) (ball_mem_nhds p one_pos))
  have b : R < 1 := by
    have i := (s (show p+(R:ℂ) ∈ closedBall p R by simp [mem_closedBall,dist_eq_norm,abs_of_pos a])).2
    simpa [mem_ball,dist_eq_norm,abs_of_pos a] using i
  obtain ⟨g,c,d,e⟩ := poissonRemainder a (s.trans inter_subset_left) h.1
  let v := extension p R u
  have n (z) (hz : z ∈ ball p R \ {p}) : 0 ≤ (u-v) z := by
    apply neg_nonpos.mp
    apply barrier a b c.neg d.neg (fun _ hw => by simp [e hw]) _ hz
    intro ε j
    have k : ContinuousAt v p := (g p (mem_ball_self a)).1.continuousAt
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hp),
      k.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one (v p))),
      (logDown p).eventually (eventually_lt_atBot (-(v p+1)/ε))] with w hw m l t
    change -(u w-v w) + ε*poleLog p w ≤ 0
    linarith [(lt_div_iff₀ j).mp t,h.2 w ⟨m,hw⟩]
  obtain ⟨C,j,t⟩ := radialRigidity a c ⟨d,n⟩ e
  obtain ⟨G,D,E⟩ := gluePoint o hp a
    (h.1.add ((logH p).const_smul (c := C) |>.mono (fun _ hw => hw.2)))
    (g.add (hc (C*Real.log R))) (by
      intro z hz
      have l := t z hz
      simp only [green,Pi.sub_apply] at l
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; linarith)
  exact ⟨G,D,C,j,fun z hz => by rw [E hz]; simp [poleLog]⟩
abbrev BocherDecomposition := @theorem_7_3_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
