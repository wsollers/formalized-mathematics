import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Algebras

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [TopologicalSpace X] [CompactSpace X] (A : NonUnitalSubalgebra ℝ C(X,ℝ))

theorem helper_eval_zero {f : C(X,ℝ)} (H : f ∈ A) (p : Polynomial ℝ) :
    ∃ g ∈ A, ∀ x, g x = p.eval (f x)-p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g,G,R⟩ := hp
    obtain ⟨h,J,S⟩ := hq
    refine ⟨g+h,A.add_mem G J,fun x => ?_⟩
    simp only [ContinuousMap.add_apply,R,S,Polynomial.eval_add]; ring
  | monomial n c =>
    cases n with
    | zero => exact ⟨0,A.zero_mem,fun _ => by simp⟩
    | succ n =>
      have K (k : ℕ) : f^(k+1) ∈ A := by
        induction k with
        | zero => simpa using H
        | succ k ih => rw [pow_succ]; exact A.mul_mem ih H
      exact ⟨c • f^(n+1),A.smul_mem c (K n),fun x => by simp [Polynomial.eval_monomial]⟩
noncomputable abbrev PolynomialWithoutConstantTerm := @helper_eval_zero

theorem lattice_abs {f : C(X,ℝ)} (h : f ∈ A.topologicalClosure) :
    |f| ∈ A.topologicalClosure := by
  obtain ⟨p,Z,T⟩ := theorem_7_27 (norm_nonneg f)
  choose g G R using fun n => helper_eval_zero A.topologicalClosure h (p n)
  refine A.isClosed_topologicalClosure.mem_of_tendsto (show Tendsto g atTop (𝓝 |f|) from ?_) (Eventually.of_forall G)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp T ε he] with n hn
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ he]
  intro x
  have B : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
  have E := hn (f x) (abs_le.mp B)
  rw [dist_comm,Real.dist_eq] at E
  simpa [R,Z,Real.norm_eq_abs] using E
noncomputable abbrev LatticeAbsoluteValue := @lattice_abs

theorem lattice_extrema {f g : C(X,ℝ)} (h : f ∈ A.topologicalClosure) (k : g ∈ A.topologicalClosure) :
    f ⊓ g ∈ A.topologicalClosure ∧ f ⊔ g ∈ A.topologicalClosure := by
  have J := A.topologicalClosure.add_mem h k
  have R := lattice_abs A (A.topologicalClosure.sub_mem k h)
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ,sup_eq_half_smul_add_add_abs_sub' ℝ]
  exact ⟨A.topologicalClosure.smul_mem _ (A.topologicalClosure.sub_mem J R),
    A.topologicalClosure.smul_mem _ (A.topologicalClosure.add_mem J R)⟩
noncomputable abbrev LatticeExtrema := @lattice_extrema

variable (S : SeparatesPoints (A : Set C(X,ℝ))) (V : VanishesNowhere (A : Set C(X,ℝ)))
include S V

theorem theorem_7_32 : ∀ f : C(X,ℝ), f ∈ A.topologicalClosure := by
  have H : (A.topologicalClosure : Set C(X,ℝ)).SeparatesPointsStrongly := by
    intro v x y
    by_cases e : x = y
    · subst y
      obtain ⟨g,h,k⟩ := V x
      exact ⟨(v x/g x) • g,A.le_topologicalClosure (A.smul_mem _ h),by simp [k]⟩
    obtain ⟨g,h,k⟩ := theorem_7_31 A S V e (v x) (v y)
    exact ⟨g,A.le_topologicalClosure h,k⟩
  have E := ContinuousMap.sublattice_closure_eq_top (A.topologicalClosure : Set C(X,ℝ))
    ⟨0,A.topologicalClosure.zero_mem⟩ (fun _ h _ k => (lattice_extrema A h k).1)
      (fun _ h _ k => (lattice_extrema A h k).2) H
  rw [A.isClosed_topologicalClosure.closure_eq] at E
  intro f
  exact (show f ∈ (A.topologicalClosure : Set C(X,ℝ)) by rw [E]; trivial)
noncomputable abbrev RealStoneWeierstrass := @theorem_7_32

theorem lattice_lower (f : C(X,ℝ)) (x : X) {ε : ℝ} (p : 0 < ε) :
    ∃ g ∈ A.topologicalClosure, g x = f x ∧ ∀ t, f t-ε < g t :=
  ⟨f,theorem_7_32 A S V f,rfl,fun t => sub_lt_self _ p⟩
noncomputable abbrev LowerInterpolation := @lattice_lower

theorem lattice_approx (f : C(X,ℝ)) {ε : ℝ} (p : 0 < ε) :
    ∃ g ∈ A, ∀ t, |g t-f t| < ε := by
  obtain ⟨g,h,k⟩ := Metric.mem_closure_iff.mp
    (show f ∈ closure (A : Set C(X,ℝ)) from theorem_7_32 A S V f) ε p
  rw [dist_comm,dist_eq_norm,ContinuousMap.norm_lt_iff _ p] at k
  exact ⟨g,h,k⟩
noncomputable abbrev LatticeApproximation := @lattice_approx

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
