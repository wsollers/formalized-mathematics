import Zorich.MathematicalAnalysis1.Chapter06.Criterion

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Finset
variable {a b c d : ℝ} {f : ℝ → ℝ}

lemma glue (p : Division a c) (q : Division c b) :
    ∃ r : Division a b, r.n = p.n+q.n ∧ (∀ i ≤ p.n, r.x i = p.x i) ∧
      (∀ i ≤ q.n, r.x (p.n+i) = q.x i) ∧
      p353_l13 r ≤ max (p353_l13 p) (p353_l13 q) := by
  let x := fun i : ℕ => if i ≤ p.n then p.x i else q.x (i-p.n)
  have L (i) (h : i ≤ p.n) : x i = p.x i := if_pos h
  have U (i) : x (p.n+i) = q.x i := by
    cases i with
    | zero => simp [x,p.last,q.first]
    | succ i => simp [x]
  have D (i : ℕ) (h : i < p.n+q.n) : x i < x (i+1) := by
    by_cases e : i < p.n
    · rw [L i e.le,L _ e]; exact p.inc i e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [Nat.add_assoc,U,U]; exact q.inc j (by omega)
  let r : Division a b := ⟨p.n+q.n,Nat.add_pos_left p.pos _,x,
    (L 0 (Nat.zero_le _)).trans p.first,(U _).trans q.last,D⟩
  refine ⟨r,rfl,L,fun i _ => U i,(sup'_le_iff _ _).mpr ?_⟩
  intro i hi
  have h : i < p.n+q.n := mem_range.mp hi
  change x (i+1)-x i ≤ _
  by_cases e : i < p.n
  · rw [L i e.le,L _ e]; exact (width_le p e).trans (le_max_left _ _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  rw [Nat.add_assoc,U,U]; exact (width_le q (i := j) (by omega)).trans (le_max_right _ _)

-- 363:14-32 claim ExtendDivision | Add sufficiently fine grids in the two outside intervals. The old cells form a consecutive block with unchanged widths and extrema.
theorem p363_l14 (L : a ≤ c) (U : d ≤ b) (p : Division c d) (B : Bounded f a b) :
    ∃ (q : Division a b) (j : ℕ), j+p.n ≤ q.n ∧ (∀ i ≤ p.n, q.x (j+i) = p.x i) ∧
      p353_l13 q ≤ p353_l13 p ∧ weight p (spread f p) ≤ weight q (spread f q) := by
  obtain ⟨r,j,n,E,H⟩ : ∃ (r : Division a d) (j : ℕ), j+p.n = r.n ∧
      (∀ i ≤ p.n, r.x (j+i) = p.x i) ∧ p353_l13 r ≤ p353_l13 p := by
    rcases L.eq_or_lt with rfl|l
    · exact ⟨p,0,by simp,by simp,le_rfl⟩
    obtain ⟨v,V⟩ := p353_l24 l (mesh_pos p)
    obtain ⟨r,n,_,e,h⟩ := glue v.p p
    exact ⟨r,v.p.n,n.symm,e,h.trans (max_le V.le le_rfl)⟩
  obtain ⟨q,m,F,G⟩ : ∃ q : Division a b, r.n ≤ q.n ∧
      (∀ i ≤ r.n, q.x i = r.x i) ∧ p353_l13 q ≤ p353_l13 p := by
    rcases U.eq_or_lt with rfl|u
    · exact ⟨r,le_rfl,by simp,H⟩
    obtain ⟨v,V⟩ := p353_l24 u (mesh_pos p)
    obtain ⟨q,k,e,_,h⟩ := glue r v.p
    exact ⟨q,by omega,e,h.trans (max_le H V.le)⟩
  have e (i) (hi : i ≤ p.n) : q.x (j+i) = p.x i := (F _ (by omega)).trans (E i hi)
  refine ⟨q,j,by omega,e,G,?_⟩
  let W := fun i => spread f q i * dx q i
  calc
    weight p (spread f p) = ∑ i ∈ range p.n, W (j+i) := by
      apply sum_congr rfl; intro i hi
      have l := mem_range.mp hi
      simp only [W,spread,high,low,cell,dx,Nat.add_assoc,e i l.le,e (i+1) l]
    _ = ∑ k ∈ (range p.n).image (j+·), W k :=
      (sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)).symm
    _ ≤ weight q (spread f q) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        have := mem_range.mp hi
        exact mem_range.mpr (by omega)
      intro k hk _
      have l := mem_range.mp hk
      obtain ⟨s,t⟩ := bounds B q l (Set.left_mem_Icc.mpr (q.inc k l).le)
      exact mul_nonneg (sub_nonneg.mpr (s.trans t)) (width_pos q l).le

abbrev ExtendDivision := @p363_l14
end
end Zorich.MathematicalAnalysis1.Chapter06
