import Kinsey.TopologyOfSurfaces.Chapter04.SumModels

/-! Figure 4.53: a polygon can be recut until all of its corners are one point of the surface. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set

noncomputable section

/-- The point of the surface at which side number `k` of the polygon begins. -/
def corner (w : Word) (k : ℕ) : Pasted [w] := tile [w] 0 (post w.length k)

lemma corner_start (w : Word) (k : ℕ) : tile [w] 0 (side w.length k 0) = corner w k := by
  simp [corner,side]
lemma corner_stop (w : Word) (k : ℕ) : tile [w] 0 (side w.length k 1) = corner w (k+1) := by
  simp [corner,side]

lemma corner_same {w : Word} {i j c : ℕ} {b : Bool} (hi : w[i]? = some (Mark.mk c b))
    (hj : w[j]? = some (Mark.mk c b)) : corner w i = corner w j ∧ corner w (i+1) = corner w (j+1) := by
  have r := tile_reads [w] 0
  constructor
  · rw [← corner_start,← corner_start]; exact (r.at hi 0).trans (r.at hj 0).symm
  · rw [← corner_stop,← corner_stop]; exact (r.at hi 1).trans (r.at hj 1).symm

lemma corner_back {w : Word} {i j c : ℕ} (hi : w[i]? = some (Mark.mk c true))
    (hj : w[j]? = some (Mark.mk c false)) :
    corner w i = corner w (j+1) ∧ corner w (i+1) = corner w j := by
  have r := tile_reads [w] 0
  constructor
  · rw [← corner_start,← corner_stop]
    refine (r.at hi 0).trans (Eq.trans ?_ (r.at hj 1).symm)
    simp [toward]
  · rw [← corner_start w j,← corner_stop]
    refine (r.at hi 1).trans (Eq.trans ?_ (r.at hj 0).symm)
    simp [toward]

lemma crosscap_length (m : ℕ) : (CrosscapWord m).length = 2*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [crosscap_step,List.length_append,ih]; simp; ring

lemma handle_length (m : ℕ) : (HandleWord m).length = 4*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [handle_step,List.length_append,ih]; simp [handle]; ring

lemma crosscap_paired (m : ℕ) : Paired (CrosscapWord m) := by
  have h (a : ℕ) : tally a (CrosscapWord m) = if a < m then 2 else 0 := by
    induction m with
    | zero => simp [CrosscapWord,figure_4_31,tally_nil]
    | succ m ih =>
      rw [crosscap_step,tally_append,ih,tally_cons,tally_cons,tally_nil]
      split_ifs <;> omega
  intro a
  rw [h]; split_ifs <;> simp

lemma handle_paired (m : ℕ) : Paired (HandleWord m) := by
  intro a
  rw [handle_tally]; split_ifs <;> simp

lemma crosscap_get {n k : ℕ} (h : k < n) : (CrosscapWord n)[2*k]? = some (Mark.mk k true) ∧
    (CrosscapWord n)[2*k+1]? = some (Mark.mk k true) := by
  have len := crosscap_length
  induction n with
  | zero => omega
  | succ n ih =>
    rw [crosscap_step]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [List.getElem?_append_left (by rw [len]; omega),List.getElem?_append_left (by rw [len]; omega)]
      exact ih h
    · rw [List.getElem?_append_right (by rw [len]),List.getElem?_append_right (by rw [len]; omega),len]
      simp

lemma handle_get {n k : ℕ} (h : k < n) : (HandleWord n)[4*k]? = some (Mark.mk (2*k) true) ∧
    (HandleWord n)[4*k+1]? = some (Mark.mk (2*k+1) true) ∧
    (HandleWord n)[4*k+2]? = some (Mark.mk (2*k) false) ∧
    (HandleWord n)[4*k+3]? = some (Mark.mk (2*k+1) false) := by
  have len := handle_length
  induction n with
  | zero => omega
  | succ n ih =>
    rw [handle_step]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [List.getElem?_append_left (by rw [len]; omega),List.getElem?_append_left (by rw [len]; omega),
        List.getElem?_append_left (by rw [len]; omega),List.getElem?_append_left (by rw [len]; omega)]
      exact ih h
    · rw [List.getElem?_append_right (by rw [len]),List.getElem?_append_right (by rw [len]; omega),
        List.getElem?_append_right (by rw [len]; omega),List.getElem?_append_right (by rw [len]; omega),len]
      simp [handle]

lemma crosscap_corner {n k : ℕ} (h : k ≤ 2*n) : corner (CrosscapWord n) k = corner (CrosscapWord n) 0 := by
  have step (j : ℕ) (hj : j < n) : corner (CrosscapWord n) (2*j) = corner (CrosscapWord n) (2*j+1) ∧
      corner (CrosscapWord n) (2*j+1) = corner (CrosscapWord n) (2*j+2) :=
    corner_same (crosscap_get hj).1 (crosscap_get hj).2
  have even (j : ℕ) (hj : j ≤ n) : corner (CrosscapWord n) (2*j) = corner (CrosscapWord n) 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨a,b⟩ := step j (by omega)
      exact (a.trans b).symm.trans (ih (by omega))
  rcases Nat.even_or_odd' k with ⟨j,rfl | rfl⟩
  · exact even j (by omega)
  · exact (step j (by omega)).1.symm.trans (even j (by omega))

lemma handle_corner {n k : ℕ} (h : k ≤ 4*n) : corner (HandleWord n) k = corner (HandleWord n) 0 := by
  have step (j : ℕ) (hj : j < n) : corner (HandleWord n) (4*j+1) = corner (HandleWord n) (4*j) ∧
      corner (HandleWord n) (4*j+2) = corner (HandleWord n) (4*j) ∧
      corner (HandleWord n) (4*j+3) = corner (HandleWord n) (4*j) ∧
      corner (HandleWord n) (4*j+4) = corner (HandleWord n) (4*j) := by
    obtain ⟨a,b,c,d⟩ := handle_get hj
    obtain ⟨e1,e2⟩ := corner_back a c
    obtain ⟨e3,e4⟩ := corner_back b d
    have f1 := e1.symm
    have f2 : corner (HandleWord n) (4*j+2) = corner (HandleWord n) (4*j) := e4.trans f1
    have f3 := e2.trans f2
    exact ⟨f3,f2,f1,e3.symm.trans f3⟩
  have four (j : ℕ) (hj : j ≤ n) : corner (HandleWord n) (4*j) = corner (HandleWord n) 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (step j (by omega)).2.2.2.trans (ih (by omega))
  obtain ⟨j,r,hr,rfl⟩ : ∃ j r, r < 4 ∧ k = 4*j + r := ⟨k/4,k%4,by omega,by omega⟩
  interval_cases r
  · exact four j (by omega)
  · exact (step j (by omega)).1.trans (four j (by omega))
  · exact (step j (by omega)).2.1.trans (four j (by omega))
  · exact (step j (by omega)).2.2.1.trans (four j (by omega))

/-- Figure 4.53. Cutting off the corner between the sides `x` and `y` and regluing it along the
other side `y` gives the same surface, for an opposing and for a twisted pair `y`. Unless the
surface is the sphere `x x⁻¹`, such changes lead to a polygon all of whose corners are one point. -/
theorem figure_4_53 :
    (∀ {x y : ℕ} {s r : Bool} {U V : Word}, x ≠ y → Free y U → Free y V →
      Same [[Mark.mk x s,Mark.mk y r] ++ U ++ [Mark.mk y !r] ++ V]
        [[Mark.mk y r] ++ U ++ [Mark.mk y !r,Mark.mk x s] ++ V] ∧
      Same [[Mark.mk x s,Mark.mk y r] ++ U ++ [Mark.mk y r] ++ V]
        [[Mark.mk y r] ++ U ++ [Mark.mk x !s,Mark.mk y r] ++ V]) ∧
    ∀ {w : Word}, Paired w → w ≠ [] →
      (∃ x, Same [w] [[Mark.mk x true,Mark.mk x false]]) ∨
      ∃ v, v ≠ [] ∧ Paired v ∧ Same [w] [v] ∧
        ∀ i j, i < v.length → j < v.length → corner v i = corner v j := by
  refine ⟨fun xy yU yV => ⟨corner_opposing xy yU yV,corner_twisted xy yU yV⟩,?_⟩
  intro w hp ne
  rcases word_types hp ne with ⟨_,h | ⟨n,h⟩⟩ | ⟨_,n,h⟩
  · exact .inl h
  · refine .inr ⟨_,handle_ne n,handle_paired _,h,fun i j hi hj => ?_⟩
    rw [handle_length] at hi hj
    exact (handle_corner hi.le).trans (handle_corner hj.le).symm
  · refine .inr ⟨_,crosscap_ne n,crosscap_paired _,h,fun i j hi hj => ?_⟩
    rw [crosscap_length] at hi hj
    exact (crosscap_corner hi.le).trans (crosscap_corner hj.le).symm
abbrev RecuttingToOneCorner := @figure_4_53

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
