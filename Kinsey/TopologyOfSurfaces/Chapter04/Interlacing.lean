import Kinsey.TopologyOfSurfaces.Chapter04.Polygons

namespace Kinsey.TopologyOfSurfaces.Chapter04

variable {n : ℕ}

def nextCorner (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1,h⟩ else ⟨0,by omega⟩

-- Each side starts at its own index. The signs determine whether to
-- match starts to starts or starts to ends.
def cornerPairs (w : Fin n → Mark) : Pairs n :=
  (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
    if u < v ∧ (w u).label = (w v).label then
      if (w u).along = (w v).along then [(u,v),(nextCorner u,nextCorner v)]
      else [(u,nextCorner v),(nextCorner u,v)]
    else []

theorem figure_4_55 (w : Fin n → Mark) (i j : Fin n) (order : i < j)
    (pair : Opposing (w i) (w j))
    (twice : ∀ k, (w k).label = (w i).label → k = i ∨ k = j)
    (gathered : ∀ u v, u < v → Twisted (w u) (w v) → nextCorner u = v ∨ nextCorner v = u)
    (oneVertex : ∀ a b, identified (cornerPairs w) a b) :
    ∃ u v, Opposing (w u) (w v) ∧ (w u).label ≠ (w i).label ∧
      ((i < u ∧ u < j ∧ j < v) ∨ (u < i ∧ i < v ∧ v < j)) := by
  let cut (k : Fin n) := if i < k ∧ k ≤ j then true else false
  have step (k : Fin n) : (nextCorner k).val = k.val + 1 ∨
      (nextCorner k).val = 0 ∧ k.val + 1 = n := by
    unfold nextCorner
    split
    · exact .inl rfl
    · exact .inr ⟨rfl,by omega⟩
  have start : cut i = false := by simp [cut]
  have finish : cut j = true := by simp [cut,order]
  have afterI : cut (nextCorner i) = true := by
    have := step i
    unfold cut
    exact if_pos (by omega)
  have afterJ : cut (nextCorner j) = false := by
    have := step j
    unfold cut
    exact if_neg (by omega)
  have stable (k : Fin n) (other : (w k).label ≠ (w i).label) :
      cut (nextCorner k) = cut k := by
    have ni : k ≠ i := by rintro rfl; exact other rfl
    have nj : k ≠ j := by rintro rfl; exact other pair.1.symm
    have := step k
    unfold cut
    split_ifs <;> first | rfl | omega
  obtain ⟨a,b,edge,cross⟩ := p090_l03 (oneVertex j i) cut finish start
  unfold cornerPairs at edge
  obtain ⟨u,_,rest⟩ := List.mem_flatMap.mp edge
  obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp rest
  split at hit
  · rename_i matched
    obtain ⟨lt,same⟩ := matched
    have other : (w u).label ≠ (w i).label := by
      intro eq
      have hu := twice u eq
      have hv := twice v (same.symm.trans eq)
      obtain rfl : u = i := by omega
      obtain rfl : v = j := by omega
      rw [if_neg pair.2] at hit
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact cross (start.trans afterJ.symm)
      · exact cross (afterI.trans finish.symm)
    have left := stable u other
    have right := stable v (by rw [← same]; exact other)
    split at hit
    · rename_i equal
      have agree : cut u = cut v := by
        rcases gathered u v lt ⟨same,equal⟩ with h | h
        · exact left.symm.trans (congrArg cut h)
        · exact (congrArg cut h).symm.trans right
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (cross agree).elim
      · exact (cross (left.trans (agree.trans right.symm))).elim
    · rename_i opposite
      have apart : cut u ≠ cut v := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
        rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rwa [right] at cross
        · rwa [left] at cross
      have ui : u ≠ i := by rintro rfl; exact other rfl
      have uj : u ≠ j := by rintro rfl; exact other pair.1.symm
      have vi : v ≠ i := by rintro rfl; exact other same
      have vj : v ≠ j := by rintro rfl; exact other (same.trans pair.1.symm)
      refine ⟨u,v,⟨same,opposite⟩,other,?_⟩
      unfold cut at apart
      split_ifs at apart <;> first | exact (apart rfl).elim | omega
  · simp at hit
abbrev OpposingPairHasInterlacedPartner := @figure_4_55

end Kinsey.TopologyOfSurfaces.Chapter04
