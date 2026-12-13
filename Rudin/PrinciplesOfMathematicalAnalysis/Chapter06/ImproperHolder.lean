import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ComplexHolder

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real
variable {p q : ℝ} {u v : ℝ → ℂ}

theorem helper_dominated_limit {l : Filter ℝ} [l.NeBot] {z : ℝ → ℂ} {S : Set ℝ}
    (h : S ∈ l) (L : Tendsto f l (𝓝 a))
    (D : ∀ x ∈ S, ∀ y ∈ S, dist (z x) (z y) ≤ dist (f x) (f y)) :
    ∃ w, Tendsto z l (𝓝 w) := by
  apply (cauchy_iff_exists_le_nhds (l := l.map z)).mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  have H := inter_mem h (L (Metric.ball_mem_nhds a (half_pos he)))
  refine ⟨z '' _,image_mem_map H,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  apply (D x hx.1 y hy.1).trans_lt
  have X : dist (f x) a < ε/2 := hx.2
  have Y : dist (f y) a < ε/2 := hy.2
  linarith [dist_triangle_right (f x) (f y) a]
noncomputable abbrev ConvergenceFromDominationOfIncrements := @helper_dominated_limit

theorem helper_complex_split (H : ComplexIntegrable u id a b) (l : a ≤ c) (r : c ≤ b) :
    ComplexIntegrable u id a c ∧ ComplexIntegrable u id c b ∧
    ComplexIntegral u id a c + ComplexIntegral u id c b = ComplexIntegral u id a b := by
  obtain ⟨A,B,E⟩ := theorem_6_12_c H.1 l r
  obtain ⟨C,D,F⟩ := theorem_6_12_c H.2 l r
  exact ⟨⟨A,C⟩,⟨B,D⟩,Complex.ext E F⟩
noncomputable abbrev ComplexIntegralSubdivision := @helper_complex_split

def helper_control (u v : ℝ → ℂ) (p q a b : ℝ) :=
  p⁻¹*RiemannIntegral (fun t => ‖u t‖^p) a b + q⁻¹*RiemannIntegral (fun t => ‖v t‖^q) a b
noncomputable abbrev YoungMajorantIntegral := @helper_control

theorem helper_control_split (H : ComplexIntegrable u id a b) (K : ComplexIntegrable v id a b)
    (h : p.HolderConjugate q) (l : a ≤ c) (r : c ≤ b) :
    YoungMajorantIntegral u v p q a c + YoungMajorantIntegral u v p q c b =
      YoungMajorantIntegral u v p q a b := by
  have X := (theorem_6_12_c (helper_rpow (helper_complex_norm H).1 h.pos) l r).2.2
  have Y := (theorem_6_12_c (helper_rpow (helper_complex_norm K).1 h.symm.pos) l r).2.2
  unfold YoungMajorantIntegral helper_control RiemannIntegral definition_6_1_value
  rw [← X,← Y]; ring
noncomputable abbrev MajorantSubdivision := @helper_control_split

theorem helper_control_bound (H : ComplexIntegrable u id a b) (K : ComplexIntegrable v id a b)
    (h : p.HolderConjugate q) :
    ‖ComplexIntegral (fun t => u t*v t) id a b‖ ≤ YoungMajorantIntegral u v p q a b := by
  have N := (helper_complex_norm (helper_complex_product H K)).2
  simp only [norm_mul] at N
  exact N.trans (exercise_6_10_young (helper_complex_norm H).1 (helper_complex_norm K).1
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) h)
noncomputable abbrev ComplexYoungMajorization := @helper_control_bound

theorem exercise_6_10_improper {l : Filter ℝ} [l.NeBot] {s t : ℝ → ℝ}
    (fixed : (∀ x y, s x = s y) ∨ (∀ x y, t x = t y))
    (H : ∀ᶠ x in l, ComplexIntegrable u id (s x) (t x) ∧ ComplexIntegrable v id (s x) (t x))
    (h : p.HolderConjugate q)
    (A : Tendsto (fun x => RiemannIntegral (fun r => ‖u r‖^p) (s x) (t x)) l (𝓝 a))
    (B : Tendsto (fun x => RiemannIntegral (fun r => ‖v r‖^q) (s x) (t x)) l (𝓝 b)) :
    ∃ z, Tendsto (fun x => ComplexIntegral (fun r => u r*v r) id (s x) (t x)) l (𝓝 z) ∧
      ‖z‖ ≤ a^p⁻¹*b^q⁻¹ := by
  let F := fun x => ComplexIntegral (fun r => u r*v r) id (s x) (t x)
  let J := fun x => YoungMajorantIntegral u v p q (s x) (t x)
  let S := {x | ComplexIntegrable u id (s x) (t x) ∧ ComplexIntegrable v id (s x) (t x)}
  have D (x : ℝ) (X : x ∈ S) (y : ℝ) (Y : y ∈ S)
      (L : s x = s y ∧ t x ≤ t y ∨ t x = t y ∧ s y ≤ s x) :
      dist (F x) (F y) ≤ dist (J x) (J y) := by
    rw [dist_comm,dist_eq_norm,Real.dist_eq,abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    have U := helper_complex_product Y.1 Y.2
    unfold F J
    rcases L with ⟨e,k⟩|⟨e,k⟩
    · have r : s y ≤ t x := e ▸ X.1.1.1
      rw [e,← (helper_complex_split U r k).2.2,← helper_control_split Y.1 Y.2 h r k,
        add_sub_cancel_left,add_sub_cancel_left]
      exact helper_control_bound (helper_complex_split Y.1 r k).2.1 (helper_complex_split Y.2 r k).2.1 h
    have r : s x ≤ t y := e ▸ X.1.1.1
    rw [e,← (helper_complex_split U k r).2.2,← helper_control_split Y.1 Y.2 h k r,
      add_sub_cancel_right,add_sub_cancel_right]
    exact helper_control_bound (helper_complex_split Y.1 k r).1 (helper_complex_split Y.2 k r).1 h
  have T : Tendsto J l (𝓝 (p⁻¹*a+q⁻¹*b)) := (A.const_mul _).add (B.const_mul _)
  have E (x : ℝ) (X : x ∈ S) (y : ℝ) (Y : y ∈ S) : dist (F x) (F y) ≤ dist (J x) (J y) := by
    rcases fixed with k|k
    · rcases le_total (t x) (t y) with p|p
      · exact D x X y Y (.inl ⟨k x y,p⟩)
      rw [dist_comm,dist_comm (J x)]
      exact D y Y x X (.inl ⟨k y x,p⟩)
    rcases le_total (s y) (s x) with p|p
    · exact D x X y Y (.inr ⟨k x y,p⟩)
    rw [dist_comm,dist_comm (J x)]
    exact D y Y x X (.inr ⟨k y x,p⟩)
  obtain ⟨z,Z⟩ := helper_dominated_limit (S := S) H T E
  exact ⟨z,Z,exercise_6_10_d H h A B Z⟩
noncomputable abbrev ImproperProductConvergenceAndHolder := @exercise_6_10_improper

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
