import Bridger.RealAnalysisConstructive.Chapter01.Precision
import Mathlib.Data.Set.Finite.Lemmas

namespace Bridger.RealAnalysisConstructive.Chapter01

def indexed (a b : ℚ → ℚ) : Fam :=
  {I | ∃ n : ℕ, 0 < n ∧ I.fst = a n ∧ I.snd = b n}
lemma scaleFine (a b : ℚ → ℚ) (h : ∀ n, 1 ≤ n → a n ≤ b n ∧ b n - a n ≤ 1/n) : fine (indexed a b) := by
  intro e he
  obtain ⟨n,p⟩ := exists_nat_one_div_lt he
  obtain ⟨u,v⟩ := h (n.succ : ℚ) (natAtLeast n.succ_pos)
  exact ⟨box _ _ u,⟨n+1,n.succ_pos,rfl,rfl⟩,v.trans_lt (by simpa using p)⟩
theorem exercise_1_3_1 : let S := indexed (fun x => 1/(3*x+1)) (fun x => 1/(x+1));
    fine S ∧ ¬ consistent S := by
  constructor
  · apply scaleFine
    intro x hx
    have p : 0 < x := by linarith
    exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
      (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le p (by linarith))⟩
  · intro h
    have a := cross (h (box (1/4) (1/2) (by norm_num)) ⟨1,by decide,by norm_num [box]⟩
      (box (1/13) (1/5) (by norm_num)) ⟨4,by decide,by norm_num [box]⟩)
    norm_num [box] at a
theorem exercise_1_3_2 : let T := indexed (fun x => 1/x) (fun x => (x+2)/(x+1));
    ¬fine T ∧ consistent T := by
  constructor
  · intro f
    obtain ⟨I,⟨n,p,u,v⟩,h⟩ := f (1/2) (by norm_num)
    have a := natAtLeast p
    rw [width,v,u] at h
    field_simp at h
    nlinarith
  · apply common_cons (x := 1)
    rintro I ⟨n,p,u,v⟩
    rw [NonemptyInterval.mem_def,u,v,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    constructor <;> linarith [natAtLeast p]
theorem exercise_1_3_3_a : let M := indexed id (fun x => x+1/x);
    fine M ∧ ¬consistent M ∧ ¬fine (liftTwo times M M) := by
  refine ⟨scaleFine _ _ ?_,?_,?_⟩
  · intro x h; have p : 0 < x := by linarith
    exact ⟨le_add_of_nonneg_right (by positivity),by simp⟩
  · intro h
    have a := cross (h (box 3 (10/3) (by norm_num)) ⟨3,by decide,by norm_num [box]⟩
      (box 1 2 (by norm_num)) ⟨1,by decide,by norm_num [box]⟩)
    norm_num [box] at a
  · intro f
    obtain ⟨_,⟨I,⟨n,p,a,b⟩,J,⟨m,q,c,d⟩,rfl⟩,h⟩ := f 1 one_pos
    simp only [id_eq] at a c
    obtain ⟨u,v⟩ := p031_l30 I J (by rw [a]; positivity) (by rw [c]; positivity)
    rw [width,u,v,a,b,c,d] at h
    field_simp at h
    nlinarith [sq_nonneg ((n:ℚ)-m)]
theorem exercise_1_3_3_b : let R := indexed (fun x => 1/x) (fun x => 2/x);
    fine R ∧ ¬consistent R ∧ ¬fine (inverseFam R) := by
  refine ⟨scaleFine _ _ ?_,?_,?_⟩
  · intro x h; have p : 0 < x := by linarith
    exact ⟨div_le_div_of_nonneg_right (by norm_num) p.le,by rw [← sub_div]; norm_num⟩
  · intro h
    have a := cross (h (box 1 2 (by norm_num)) ⟨1,by decide,by norm_num [box]⟩
      (box (1/3) (2/3) (by norm_num)) ⟨3,by decide,by norm_num [box]⟩)
    norm_num [box] at a
  · intro f
    obtain ⟨_,⟨I,⟨n,p,u,v⟩,k,rfl⟩,h⟩ := f (1/2) (by norm_num)
    change 1/I.fst - 1/I.snd < 1/2 at h
    rw [u,v] at h; field_simp at h; linarith [natAtLeast p]
theorem exercise_1_3_4 {F : Fam} (t : F.Finite) (p : ∀ I ∈ F, 0 < width I) : ¬fine F := by
  intro f; obtain ⟨I,i,_⟩ := f 1 one_pos
  obtain ⟨J,j,u⟩ := Set.exists_min_image F width t ⟨I,i⟩
  obtain ⟨K,k,h⟩ := f _ (p J j)
  exact h.not_ge (u _ k)
theorem exercise_1_3_5 {F : Fam} (t : F.Finite) : fine F ↔ ∃ I ∈ F, width I = 0 := by
  constructor
  · intro h; by_contra! k
    exact exercise_1_3_4 t (fun I i => lt_of_le_of_ne (width_nn I) (k I i).symm) h
  · rintro ⟨I,i,h⟩ e p; exact ⟨I,i,h.trans_lt p⟩
abbrev exercise_1_3_6 := @proposition_1_3_5
abbrev exercise_1_3_8 := @proposition_1_3_12
theorem exercise_1_3_9 (F : Fam) : saturate F = {I | weak (ratFam I.fst) F ∧ weak F (ratFam I.snd)} :=
  Set.ext fun _ => proposition_1_3_12.symm

abbrev ShrinkingInconsistent := @exercise_1_3_1
abbrev NonshrinkingConsistent := @exercise_1_3_2
abbrev EscapingProduct := @exercise_1_3_3_a
abbrev EscapingInverse := @exercise_1_3_3_b
abbrev PositiveFiniteWidths := @exercise_1_3_4
abbrev FiniteFineCriterion := @exercise_1_3_5
abbrev ReverseMixedOrder := @exercise_1_3_6
abbrev UnfoldSandwich := @exercise_1_3_8
abbrev SaturationByBounds := @exercise_1_3_9

end Bridger.RealAnalysisConstructive.Chapter01
