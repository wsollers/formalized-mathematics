import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Examples

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Complex Chapter02
open scoped Topology
variable {U : Set ℂ} {f x y : ℂ → ℂ} {w : ℂ}

def twoSheets (f x y : ℂ → ℂ) (U : Set ℂ) :=
  ∀ w ∈ f '' U,
    (∀ z, z ∈ U ∧ f z = w ↔ z = x w ∨ z = y w) ∧
    (∀ z, z = x w ∨ z = y w →
      ZeroOfOrder (fun t => f t-w) z (if x w = y w then 2 else 1))

private lemma pairValues (h : twoSheets f x y U) {a b : ℂ}
    (i : a ∈ U ∧ f a = w) (j : b ∈ U ∧ f b = w) (n : a ≠ b) :
    w ∈ f '' U ∧ x w ≠ y w ∧ a+b = x w+y w ∧ a*b = x w*y w := by
  have v : w ∈ f '' U := ⟨a,i⟩
  refine ⟨v,?_⟩
  rcases ((h w v).1 a).mp i with rfl|rfl <;>
    rcases ((h w v).1 b).mp j with rfl|rfl
  · exact (n rfl).elim
  · exact ⟨n,rfl,rfl⟩
  · exact ⟨n.symm,add_comm _ _,mul_comm _ _⟩
  · exact (n rfl).elim

private lemma inverseGerm (o : IsOpen U) (d : Holomorphic f U) {p : ℂ}
    (u : p ∈ U ∧ f p = w) (s : SimpleZero (fun z => f z-w) p) :
    ∃ g : ℂ → ℂ, g w = p ∧ DifferentiableAt ℂ g w ∧ ∀ᶠ t in 𝓝 w, g t ∈ U ∧ f (g t) = t := by
  have n : deriv f p ≠ 0 := by simpa only [deriv_sub_const] using simpleDeriv s
  obtain ⟨V,k,_,a,b,_,g,j,D⟩ := exercise_5_6_1 o d u.1 n
  have m : w ∈ f '' V := ⟨p,a,u.2⟩
  refine ⟨g,by rw [← u.2]; exact j.1 a,(D _ m).differentiableAt,?_⟩
  filter_upwards [b.eventually_mem m] with t ht
  refine ⟨?_,j.2 ht⟩
  obtain ⟨z,hz,rfl⟩ := ht
  rw [j.1 hz]
  exact k hz

private lemma regularPair (o : IsOpen U) (d : Holomorphic f U) (h : twoSheets f x y U)
    (m : w ∈ f '' U) (n : x w ≠ y w) :
    DifferentiableAt ℂ (fun t => x t+y t) w ∧ DifferentiableAt ℂ (fun t => x t*y t) w := by
  obtain ⟨E,L⟩ := h w m
  rw [if_neg n] at L
  obtain ⟨g,a,b,c⟩ := inverseGerm o d ((E _).mpr (Or.inl rfl)) (L _ (Or.inl rfl))
  obtain ⟨k,u,v,l⟩ := inverseGerm o d ((E _).mpr (Or.inr rfl)) (L _ (Or.inr rfl))
  have R := (b.continuousAt.ne_iff_eventually_ne v.continuousAt).mp
    (show g w ≠ k w by rwa [a,u])
  have A := ((c.and l).and R).mono fun _ j => (pairValues h j.1.1 j.1.2 j.2).2.2
  exact ⟨(b.add v).congr_of_eventuallyEq (A.mono fun _ i => i.1.symm),
    (b.mul v).congr_of_eventuallyEq (A.mono fun _ i => i.2.symm)⟩

theorem exercise_5_6_5_a (o : IsOpen U) (d : Holomorphic f U) (h : twoSheets f x y U) :
    Holomorphic (fun w => x w+y w) (f '' U) ∧ Holomorphic (fun w => x w*y w) (f '' U) := by
  suffices K : ∀ w ∈ f '' U, DifferentiableAt ℂ (fun t => x t+y t) w ∧
      DifferentiableAt ℂ (fun t => x t*y t) w from
    ⟨fun w hw => (K w hw).1,fun w hw => (K w hw).2⟩
  intro w hw
  by_cases n : x w = y w
  case neg => exact regularPair o d h hw n
  obtain ⟨E,L⟩ := h w hw
  have m := (E _).mpr (Or.inl (rfl : x w = x w))
  rw [if_pos n] at L
  obtain ⟨V,s,_,p,g,a,⟨_,_,G,J,D⟩,b,e⟩ :=
    p123_l41 o m.1 (fun z hz => (d z hz).sub_const w) (L _ (Or.inl rfl))
  have q : (0:ℂ) ∈ g '' V := ⟨x w,p,b⟩
  have B : G 0 = x w := by rw [← b]; exact J.1 p
  have H (t z : ℂ) (hz : z ∈ g '' V) (j : z^2 = t-w) : G z ∈ U ∧ f (G z) = t := by
    have k : G z ∈ V := by
      obtain ⟨u,hu,rfl⟩ := hz
      rwa [J.1 hu]
    have v : f (G z)-w = t-w := (e _ k).trans (by rw [J.2 hz,j])
    exact ⟨s k,by linear_combination v⟩
  let z := fun t => Complex.sqrt (t-w)
  have A : Tendsto z (𝓝[≠] w) (𝓝 0) := by
    have C : Tendsto (fun t => t-w) (𝓝[≠] w) (𝓝 (0:ℂ)) := by
      simpa using (show Tendsto (fun t => t-w) (𝓝 w) (𝓝 (w-w)) from
        tendsto_id.sub_const w).mono_left (nhdsWithin_le_nhds : 𝓝[≠] w ≤ 𝓝 w)
    simpa [z,Function.comp_def] using
      (Complex.continuousAt_sqrt (z := 0) (Or.inl (by simp))).tendsto.comp C
  have A' : Tendsto (fun t => -z t) (𝓝[≠] w) (𝓝 0) := by simpa using A.neg
  have R : ∀ᶠ t in 𝓝[≠] w, t ∈ f '' U ∧ x t ≠ y t ∧
      G (z t)+G (-z t) = x t+y t ∧ G (z t)*G (-z t) = x t*y t := by
    filter_upwards [A.eventually (a.eventually_mem q),A'.eventually (a.eventually_mem q),
      self_mem_nhdsWithin] with t i j l
    have P : z t^2 = t-w := rootSquare _
    apply pairValues h (H t _ i P) (H t _ j (by rw [neg_sq,P]))
    intro M
    have W := (J.2 i).symm.trans ((congrArg g M).trans (J.2 j))
    have Z : z t = 0 := by linear_combination W/2
    exact l (sub_eq_zero.mp (P.symm.trans (by simp [Z])))
  have C := (D _ q).continuousAt.tendsto.comp A
  have C' := (D _ q).continuousAt.tendsto.comp A'
  have U₁ : ContinuousAt (fun t => x t+y t) w := by
    rw [continuousAt_iff_punctured_nhds,← n,← B]
    exact (C.add C').congr' (R.mono fun _ l => l.2.2.1)
  have U₂ : ContinuousAt (fun t => x t*y t) w := by
    rw [continuousAt_iff_punctured_nhds,← n,← B]
    exact (C.mul C').congr' (R.mono fun _ l => l.2.2.2)
  have Z := R.mono fun _ l => regularPair o d h l.1 l.2.1
  exact ⟨(analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (Z.mono fun _ t => t.1) U₁).differentiableAt,
    (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Z.mono fun _ t => t.2) U₂).differentiableAt⟩
abbrev HolomorphicFiberSymmetrics := @exercise_5_6_5_a

theorem exercise_5_6_5_b (o : IsOpen U) (d : Holomorphic f U) (h : twoSheets f x y U) :
    ∃ b c : ℂ → ℂ, Holomorphic b (f '' U) ∧ Holomorphic c (f '' U) ∧
      ∀ w ∈ f '' U, ∀ z : ℂ, z^2+b w*z+c w = 0 ↔ z = x w ∨ z = y w := by
  obtain ⟨s,t⟩ := exercise_5_6_5_a o d h
  exact exercise_5_6_5_b_reduction s t
abbrev FiberQuadratic := @exercise_5_6_5_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
