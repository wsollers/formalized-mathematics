import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Pivot

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section
open Function
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ) )
variable {n m : ℕ}
variable {F H : (R n) → R n}

theorem theorem_10_7_induction {m : ℕ} {F : (R n) → R n} (hm : m < n) (f : theorem_10_7_regular F)
    (p : theorem_10_7_prefix m F) :
    ∃ B G : List ((R n) → R n), B.length = n - m - 1 ∧ G.length = n - m ∧
      (∀ b ∈ B, ∃ i j : Fin n, b = ⇑(definition_10_6 i j)) ∧
      (∀ g ∈ G, theorem_10_7_regular g ∧ ∃ i u, g = definition_10_5 i u) ∧
      ∀ᶠ x in 𝓝 0, F x = B.foldr (fun b y => b y) (G.foldl (fun y g => g y) x) := by
  let i : Fin n := ⟨m,hm⟩
  by_cases h : m + 1 < n
  · obtain ⟨k,G,T,eqG,g,t,u,v⟩ := theorem_10_7_step f i p
    obtain ⟨B,L,b,l,w,y,z⟩ := theorem_10_7_induction h t u
    refine ⟨⇑(definition_10_6 i k) :: B,G :: L,by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|r
      · exact ⟨i,k,rfl⟩
      exact w a r
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|r
      · exact ⟨g,i,fun x => F x k,by assumption⟩
      exact y a r
    have q : Tendsto G (𝓝 0) (𝓝 0) := by simpa [g.1] using g.2.1.continuousAt.tendsto
    filter_upwards [v,q.eventually z] with x a b
    rw [a,b]
    rfl
  let G := definition_10_5 i (fun x => F x i)
  have e : F =ᶠ[𝓝 0] G := by
    filter_upwards [p] with x a
    funext j
    by_cases k : j = i
    · subst j; simp [G,definition_10_5]
    have ij : i.val = m := rfl
    simp [G,definition_10_5,k,a j (by omega)]
  refine ⟨[],[G],by simp; omega,by simp; omega,by simp,?_,e⟩
  simp only [List.mem_singleton,forall_eq]
  exact ⟨⟨e.eq_of_nhds.symm.trans f.1,f.2.1.congr_of_eventuallyEq e.symm,
    by rw [← e.fderiv_eq]; exact f.2.2⟩,i,_,rfl⟩
termination_by n - m
noncomputable abbrev IteratePrimitiveSplitting := @theorem_10_7_induction

theorem theorem_10_7 {E : Set (R n)} (o : IsOpen E) (z : 0 ∈ E)
    (c : ContDiffOn ℝ 1 F E) (a : F 0 = 0) (d : Bijective (fderiv ℝ F 0)) :
    ∃ B G : List ((R n) → R n), B.length = n - 1 ∧ G.length = n ∧
      (∀ b ∈ B, ∃ i j : Fin n, b = ⇑(definition_10_6 i j)) ∧
      (∀ g ∈ G, theorem_10_7_regular g ∧ ∃ i u, g = definition_10_5 i u) ∧
      ∀ᶠ x in 𝓝 0, F x = B.foldr (fun b y => b y) (G.foldl (fun y g => g y) x) := by
  by_cases h : 0 < n
  · exact theorem_10_7_induction h ⟨a,c.contDiffAt (o.mem_nhds z),d⟩
      (Eventually.of_forall fun _ _ b => False.elim (Nat.not_lt_zero _ b))
  obtain rfl : n = 0 := by omega
  exact ⟨[],[],rfl,rfl,by simp,by simp,Eventually.of_forall fun x => Subsingleton.elim _ _⟩
noncomputable abbrev LocalPrimitiveFactorization := @theorem_10_7

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
