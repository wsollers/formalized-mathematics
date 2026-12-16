import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Factorization

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function
local notation "R" n:max => Fin n → ℝ
variable {n m : ℕ} {F : (R n) → R n}

theorem helper_no_flips {m : ℕ} {F : (R n) → R n} (f : theorem_10_7_regular F) (d : HasFDerivAt F (ContinuousLinearMap.id ℝ (R n)) 0)
    (p : theorem_10_7_prefix m F) :
    ∃ G : List ((R n) → R n), G.length = n - m ∧
      (∀ g ∈ G, theorem_10_7_regular g ∧ ∃ i u, g = definition_10_5 i u) ∧
      ∀ᶠ x in 𝓝 0, F x = G.foldl (fun y g => g y) x := by
  by_cases hm : m < n
  · let i : Fin n := ⟨m,hm⟩
    let G := definition_10_5 i (fun x => F x i)
    have a : HasFDerivAt G (ContinuousLinearMap.id ℝ (R n)) 0 := by
      apply hasFDerivAt_pi'.mpr
      intro j
      by_cases e : j = i
      · subst j; simpa [G,definition_10_5] using hasFDerivAt_pi'.mp d i
      simpa [G,definition_10_5,e] using hasFDerivAt_pi'.mp (hasFDerivAt_id (𝕜 := ℝ) (0 : R n)) j
    have g : theorem_10_7_regular G := by
      apply theorem_10_7_primitive f i i
      rw [((hasFDerivAt_pi'.mp d i).hasLineDerivAt _).lineDeriv]
      simp
    obtain ⟨H,b,l,r⟩ := theorem_10_7_inverse g
    have e : H ∘ G =ᶠ[𝓝 0] id := l
    have h := b.2.1.differentiableAt one_ne_zero
    have w : HasFDerivAt H (ContinuousLinearMap.id ℝ (R n)) 0 := by
      have y := h.hasFDerivAt
      have z : HasFDerivAt H (fderiv ℝ H 0) (G 0) := g.1.symm ▸ y
      have E := (z.comp 0 a).fderiv.symm.trans e.fderiv_eq
      rw [fderiv_id] at E
      change fderiv ℝ H 0 = (ContinuousLinearMap.id ℝ (R n)) at E
      rwa [E] at y
    have v : theorem_10_7_prefix (m+1) (F ∘ H) := by
      have t : Tendsto H (𝓝 0) (𝓝 0) := by simpa [b.1] using b.2.1.continuousAt.tendsto
      filter_upwards [t.eventually p,r] with y u v
      intro j hj
      refine Eq.trans ?_ (congrFun v j)
      by_cases e : j = i
      · subst j; simp [G,definition_10_5]
      have ij : i.val = m := rfl
      simp [G,definition_10_5,e,u j (by omega)]
    have D : HasFDerivAt F (ContinuousLinearMap.id ℝ (R n)) (H 0) := by rw [b.1]; exact d
    obtain ⟨L,q,u,v⟩ := helper_no_flips (theorem_10_7_chain f b) (D.comp 0 w) v
    refine ⟨G :: L,by simp only [List.length_cons]; omega,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|k
      · exact ⟨g,i,_,rfl⟩
      exact u j k
    have t : Tendsto G (𝓝 0) (𝓝 0) := by simpa [g.1] using g.2.1.continuousAt.tendsto
    filter_upwards [l,t.eventually v] with x hx hy
    simpa [hx] using hy
  refine ⟨[],by simp; omega,by simp,?_⟩
  filter_upwards [p] with x hx
  exact funext fun j => hx j (by omega)
termination_by n - m
noncomputable abbrev IdentityDerivativeSplitting := @helper_no_flips

theorem exercise_10_3 (f : theorem_10_7_regular F) :
    ∃ (A : (R n) ≃L[ℝ] (R n)) (G : List ((R n) → R n)),
      A.toContinuousLinearMap = fderiv ℝ F 0 ∧
      HasFDerivAt (A.symm ∘ F) (ContinuousLinearMap.id ℝ (R n)) 0 ∧
      G.length = n ∧
      (∀ g ∈ G, theorem_10_7_regular g ∧ ∃ i u, g = definition_10_5 i u) ∧
      ∀ᶠ x in 𝓝 0, A.symm (F x) = G.foldl (fun y g => g y) x ∧
        F x = A (G.foldl (fun y g => g y) x) := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F 0)
    (LinearMap.ker_eq_bot.mpr f.2.2.1) (LinearMap.range_eq_top.mpr f.2.2.2)
  have d : HasFDerivAt F A.toContinuousLinearMap 0 :=
    (f.2.1.differentiableAt one_ne_zero).hasFDerivAt
  have a : HasFDerivAt (A.symm ∘ F) (ContinuousLinearMap.id ℝ (R n)) 0 := by
    have e : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ (R n) := by ext x; simp
    rw [← e]; exact A.symm.hasFDerivAt.comp 0 d
  have g : theorem_10_7_regular (A.symm ∘ F) :=
    ⟨by simp [f.1],A.symm.contDiff.contDiffAt.comp _ f.2.1,by rw [a.fderiv]; exact bijective_id⟩
  obtain ⟨G,l,p,e⟩ := helper_no_flips g a (m := 0)
    (Eventually.of_forall fun _ _ b => False.elim (Nat.not_lt_zero _ b))
  refine ⟨A,G,rfl,a,l,p,?_⟩
  filter_upwards [e] with x hx
  exact ⟨hx,by rw [← hx]; simp⟩
noncomputable abbrev NormalizedPrimitiveFactorization := @exercise_10_3

theorem exercise_10_3_b (i j : Fin 2) (u v : (R 2) → ℝ) :
    ¬ (∀ᶠ x in 𝓝 0, definition_10_6 0 1 x =
      definition_10_5 j v (definition_10_5 i u x)) := by
  intro h
  let k := Equiv.swap (0 : Fin 2) 1 i
  have ne : k ≠ i := by fin_cases i <;> decide
  let X := fun t : ℝ => (Pi.single i t : R 2)
  have C : Continuous X := by
    apply continuous_pi
    intro l
    by_cases e : l = i
    · simp [X,e,continuous_id']
    simp [X,e]; exact continuous_const
  have T : Tendsto X (𝓝[>] 0) (𝓝 0) := by
    simpa [X] using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,a⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (T.eventually h)).exists
  have b := h.self_of_nhds
  have e : definition_10_6 (0 : Fin 2) 1 (X t) k = t := by
    change X t (Equiv.swap (0 : Fin 2) 1 k) = t
    simp [X,k]
  apply (show (0:ℝ) < t from ht).ne'
  by_cases l : j = i
  · rw [a] at e
    simpa [l,definition_10_5,ne,X] using e.symm
  have q := congrFun a i
  have r := congrFun b i
  change X t k = _ at q
  simp [definition_10_5,Ne.symm l,X,ne] at q
  simp [definition_10_5,Ne.symm l] at r
  have w : definition_10_5 i u (X t) = definition_10_5 i u 0 := by
    funext z
    by_cases hz : z = i
    · subst z; simp [definition_10_5,X,← q,← r]
    simp [definition_10_5,hz,X]
  rw [a,w,← b,map_zero] at e
  exact e.symm
noncomputable abbrev SwapNeedsMorePrimitives := @exercise_10_3_b

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
