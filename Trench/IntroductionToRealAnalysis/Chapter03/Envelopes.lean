import Trench.IntroductionToRealAnalysis.Chapter03.Samples
import Lebl.BasicAnalysis1.Chapter05.Steps

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set
open scoped Classical
variable {a b x y m M : ℝ} {f g : ℝ → ℝ}

theorem example_3_1_5 (e : a ≤ b) :
    (∀ p : Part a b, p.L dirichlet = 0 ∧ p.U dirichlet = b-a) ∧
    lower dirichlet a b = 0 ∧ upper dirichlet a b = b-a := by
  have w := denseSums (f := dirichlet) (a := a) (b := b) (m := 0) (M := 1)
    (by intro t _; unfold dirichlet; split <;> norm_num) fun x y _ h _ => by
      obtain ⟨t,i,l,r⟩ := exists_irrational_btwn h
      obtain ⟨q,u,v⟩ := exists_rat_btwn h
      exact ⟨⟨_,⟨l.le,r.le⟩,if_pos i⟩,⟨_,⟨u.le,v.le⟩,if_neg (fun k => k ⟨q,rfl⟩)⟩⟩
  simpa using And.intro w (allSums e w)
abbrev RationalIndicatorAllPartitions := @example_3_1_5 -- 131:3-34

open Lebl.BasicAnalysis1.Chapter03 (popcorn popcorn_rat rationals smallDen boundedSmallDen)

theorem p131_l54 (h : 0 < x) : {t ∈ Icc (1:ℝ) 2 | x ≤ popcorn t}.Finite := by
  obtain ⟨N,n⟩ := exists_nat_gt (1/x)
  apply (boundedSmallDen N 3).subset
  rintro t ⟨ht,w⟩
  refine ⟨⟨by norm_num; linarith [ht.1],by norm_num; linarith [ht.2]⟩,?_⟩
  by_cases k : t ∈ rationals
  · obtain ⟨q,rfl⟩ := k
    rw [popcorn_rat,le_div_iff₀ (by exact_mod_cast q.den_pos : (0:ℝ) < q.den)] at w
    refine ⟨q,rfl,?_⟩
    exact_mod_cast (show (q.den:ℝ) < N by nlinarith [(div_lt_iff₀ h).mp n])
  · simp [popcorn,k,h.not_ge] at w
abbrev FiniteHighDenominatorSpikes := @p131_l54 -- 131:54-56

theorem example_3_1_6 :
    lower popcorn 1 2 = 0 ∧ upper popcorn 1 2 = 0 ∧
    ∀ p : Part 1 2, p.L popcorn = 0 ∧ 0 < p.U popcorn := by
  have e : (1:ℝ) ≤ 2 := by norm_num
  have B : Bounds popcorn 1 2 0 1 := by
    intro t _
    unfold popcorn; split
    · rename_i w
      have k : (1:ℝ) ≤ w.choose.den := by exact_mod_cast w.choose.den_pos
      exact ⟨by positivity,by rw [div_le_iff₀ (by linarith : (0:ℝ) < w.choose.den)]; linarith⟩
    · norm_num
  have H : Bd popcorn 1 2 := ⟨_,_,B⟩
  have U : upper popcorn 1 2 ≤ 0 := by
    by_contra! t
    let ε := upper popcorn 1 2/2
    let s := {x ∈ Icc (1:ℝ) 2 | ε ≤ popcorn x}
    let g := s.indicator popcorn
    have i := proposition_5_2_10 (example_5_1_11 e 0).1 (p131_l54 (half_pos t)) (g := g)
      (fun x hx => (indicator_of_notMem hx.2 _).symm)
    have c := example_5_1_11 e ε
    have k := exercise_5_2_2 i.1 c.1
    have r := (proposition_5_2_6 e H k.1.2.1 (by
      intro x hx
      by_cases j : x ∈ s
      · simpa [g,j] using (half_pos t).le
      · have z : popcorn x < ε := lt_of_not_ge (fun w => j ⟨hx,w⟩)
        simpa [g,j] using z.le)).2.1
    rw [← (p185_l36 k.1).2,k.2,i.2,c.2,(example_5_1_11 e 0).2] at r
    unfold ε at r; linarith
  obtain ⟨l,k,_⟩ := proposition_5_1_8 B e
  refine ⟨by linarith,by linarith,fun p => ⟨by
    linarith [(H.inside p).1,(proposition_5_1_2 B p).1],?_⟩⟩
  by_contra! z
  have w := exercise_5_1_15 H p (by linarith [(proposition_5_1_2 B p).1,
    (proposition_5_1_2 B p).2.1])
  obtain ⟨x,hx,i,j⟩ := exists_irrational_btwn (show (1:ℝ) < 2 by norm_num)
  have r := w x ⟨i.le,j.le⟩
  have one : popcorn 1 = 1 := by simpa using popcorn_rat 1
  rw [one, popcorn,dif_neg (show x ∉ rationals from hx)] at r
  norm_num at r
abbrev PopcornZeroEnvelopesButPositiveUpperSums := example_3_1_6 -- 131:35-132:22

theorem p132_l09_counterexample :
    let x := fun i : ℕ => 1+(i:ℝ)/8
    {t ∈ Icc (1:ℝ) 2 | 1/2 ≤ popcorn t} = {1,3/2,2} ∧
    x 0 = 1 ∧ x 8 = 2 ∧ (∀ i, x i < x (i+1) ∧ x (i+1)-x i < 1/(2*3)) ∧
    (∀ i ∈ ({0,3,4,7} : Finset ℕ), ∃ t ∈ Icc (x i) (x (i+1)), 1/2 ≤ popcorn t) ∧
    ({0,3,4,7} : Finset ℕ).card > ({1,3/2,2} : Finset ℝ).card := by
  intro x
  have a := popcorn_rat 1
  have b := popcorn_rat (3/2)
  have c := popcorn_rat 2
  norm_num at a b c
  refine ⟨?_,by norm_num [x],by norm_num [x],fun i => by unfold x; push_cast; constructor <;> linarith,
    ?_,by norm_num⟩
  · ext t
    constructor
    · rintro ⟨⟨l,r⟩,w⟩
      by_cases k : t ∈ rationals
      · obtain ⟨q,rfl⟩ := k
        have d : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
        rw [popcorn_rat,le_div_iff₀ d] at w
        rw [Rat.cast_def] at l r ⊢
        have L : (q.den:ℤ) ≤ q.num := by exact_mod_cast (show (q.den:ℝ) ≤ q.num by
          linarith [(le_div_iff₀ d).mp l])
        have R : q.num ≤ 2*(q.den:ℤ) := by exact_mod_cast (div_le_iff₀ d).mp r
        have U : q.den ≤ 2 := by exact_mod_cast (show (q.den:ℝ) ≤ 2 by linarith)
        have D := q.den_pos
        have K : (q.den = 1 ∧ (q.num = 1 ∨ q.num = 2)) ∨
            (q.den = 2 ∧ (q.num = 2 ∨ q.num = 3 ∨ q.num = 4)) := by omega
        rcases K with ⟨h,i|i⟩|⟨h,i|i|i⟩ <;> norm_num [h,i]
      simp [popcorn,k] at w
      norm_num at w
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl|rfl) <;> norm_num [a,b,c]
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨1,by norm_num [x],by norm_num [a]⟩
  · exact ⟨3/2,by norm_num [x],by norm_num [b]⟩
  · exact ⟨3/2,by norm_num [x],by norm_num [b]⟩
  exact ⟨2,by norm_num [x],by norm_num [c]⟩
abbrev InteriorSpikeBelongsToTwoCells := p132_l09_counterexample -- 132:9-11

theorem p132_l09_corrected (x : ℕ → ℝ) (m : StrictMono x) (s : Finset ℝ)
    (J : Finset ℕ) (h : ∀ i ∈ J, ∃ t ∈ s, t ∈ Icc (x i) (x (i+1))) :
    J.card ≤ 2*s.card := by
  choose! t ht hx using h
  let code := fun i => (t i,decide (t i = x (i+1)))
  have sep {i j : ℕ} (hi : i ∈ J) (hj : j ∈ J) (e : code i = code j) (l : i < j) : False := by
    have z : t i = t j := congrArg Prod.fst e
    have w : t i = x (i+1) := le_antisymm (hx i hi).2
      ((m.monotone l).trans ((hx j hj).1.trans_eq z.symm))
    have v : t j ≠ x (j+1) := by rw [← z,w]; exact (m (Nat.succ_lt_succ l)).ne
    have q := congrArg Prod.snd e
    simp [code,w,v] at q
  have K : J.card ≤ (s ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      exact Finset.mem_product.mpr ⟨ht i hi,Finset.mem_univ _⟩
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt (sep hj hi e.symm)) (le_of_not_gt (sep hi hj e))
  simpa [mul_comm] using K
abbrev ClosedCellsChargeEachSpikeAtMostTwice := p132_l09_corrected -- 132:9-11

def widthsSquared (p : Part a b) := p.sum fun x y => y-x
theorem p133_l10 (p : Part a b) : p.U id = (b^2-a^2+widthsSquared p)/2 ∧
    p.L id = (b^2-a^2-widthsSquared p)/2 ∧
    (b-a ≤ 0 ∨ (0 < widthsSquared p ∧ widthsSquared p ≤ p123_l17 p * (b-a))) := by
  induction p with
  | point => simp [widthsSquared,Part.U,Part.L,Part.sum]
  | cell e =>
    obtain ⟨i,j⟩ := incEnds e.le (monotone_id.monotoneOn _)
    simp only [Part.U,Part.L,Part.sum,widthsSquared,j,i,id,p123_l17]
    exact ⟨by ring,by ring,Or.inr ⟨mul_pos (sub_pos.mpr e) (sub_pos.mpr e),le_rfl⟩⟩
  | @join x y z p q i j =>
    have pos : ∀ {a b} (r : Part a b), 0 ≤ widthsSquared r := by
      intro a b r
      induction r with
      | point => exact le_rfl
      | cell h => exact mul_self_nonneg _
      | join _ _ l r => exact add_nonneg l r
    have bound {a b} (r : Part a b) (h : r.U id = (b^2-a^2+widthsSquared r)/2) :
        widthsSquared r ≤ p123_l17 r * (b-a) := by
      have w := p124_l50 r (r.sample id)
      have u : r.U id = r.sum (fun _ y => id y) := by
        clear h w
        induction r with
        | point => rfl
        | cell e => simp [Part.U,Part.sum,(incEnds e.le (monotone_id.monotoneOn _)).2]
        | join _ _ l k => rw [Part.joinU,Part.sum,l,k]
      rw [← u,h] at w
      linarith [(abs_le.mp w).2]
    have w : widthsSquared (p.join q) = widthsSquared p + widthsSquared q := rfl
    rw [Part.joinU,Part.joinL,w,i.1,j.1,i.2.1,j.2.1]
    refine ⟨by ring,by ring,?_⟩
    by_cases h : z-x ≤ 0
    · exact Or.inl h
    right
    constructor
    · rcases i.2.2 with k|k <;> rcases j.2.2 with l|l <;>
        first | linarith [pos p,pos q] | linarith [pos p,pos q,k.1] | linarith [pos p,pos q,l.1]
    · simp only [p123_l17]
      nlinarith [bound p i.1,bound q j.1,mul_le_mul_of_nonneg_right
        (le_max_left (p123_l17 p) (p123_l17 q)) (sub_nonneg.mpr p.le),
        mul_le_mul_of_nonneg_right (le_max_right (p123_l17 p) (p123_l17 q)) (sub_nonneg.mpr q.le)]
abbrev EndpointSumsAndSquaredWidths := @p133_l10 -- 133:10-82

theorem example_3_1_7 : lower id 1 2 = 3/2 ∧ upper id 1 2 = 3/2 := by
  obtain ⟨h,v⟩ := (exercise_5_1_13 (by norm_num : (1:ℝ) ≤ 2) _).mpr
    (example_3_1_2 (by norm_num))
  rw [← (p185_l36 h).1,← (p185_l36 h).2,v]; norm_num
abbrev IdentityDarbouxArea := example_3_1_7 -- 133:7-134:9

private theorem attain (p : Part a b)
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → lo f x y ∈ f '' Icc x y ∧ hi f x y ∈ f '' Icc x y) :
    p.tag f (p.L f) ∧ p.tag f (p.U f) := by
  induction p with
  | point => exact ⟨rfl,rfl⟩
  | cell e =>
    obtain ⟨⟨x,hx,l⟩,⟨y,hy,u⟩⟩ := h _ _ le_rfl e le_rfl
    exact ⟨⟨x,hx,by rw [l]; rfl⟩,⟨y,hy,by rw [u]; rfl⟩⟩
  | join p q i j =>
    obtain ⟨l,r⟩ := i fun _ _ x y z => h _ _ x y (z.trans q.le)
    obtain ⟨s,t⟩ := j fun _ _ x y z => h _ _ (p.le.trans x) y z
    exact ⟨⟨_,_,l,s,rfl⟩,⟨_,_,r,t,rfl⟩⟩

theorem exercise_3_1_8_a (p : Part a b) (h : ContinuousOn f (Icc a b)) :
    p.tag f (p.L f) ∧ p.tag f (p.U f) := by
  apply attain p
  intro x y l e r
  have k := h.mono (Icc_subset_Icc l r)
  obtain ⟨u,hu,i⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e.le) k
  obtain ⟨v,hv,j⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e.le) k
  obtain ⟨s,t⟩ := endpoints (f := f) (c := f u) (d := f v) e.le
    (fun _ w => ⟨i w,j w⟩) ⟨_,hu,rfl⟩ ⟨_,hv,rfl⟩
  exact ⟨⟨_,hu,s.symm⟩,⟨_,hv,t.symm⟩⟩
abbrev ContinuousExtremaGiveTags := @exercise_3_1_8_a -- 135:54-56

theorem exercise_3_1_8_b (p : Part a b) (h : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    p.tag f (p.L f) ∧ p.tag f (p.U f) := by
  apply attain p
  intro x y l e r
  have u := left_mem_Icc.mpr e.le
  have v := right_mem_Icc.mpr e.le
  have k := Icc_subset_Icc l r
  rcases h with h|h
  · obtain ⟨i,j⟩ := incEnds e.le (h.mono k)
    exact ⟨⟨_,u,i.symm⟩,⟨_,v,j.symm⟩⟩
  · obtain ⟨i,j⟩ := endpoints (f := f) (c := f y) (d := f x) e.le
      (fun _ w => ⟨h (k w) (k v) w.2,h (k u) (k w) w.1⟩) ⟨_,v,rfl⟩ ⟨_,u,rfl⟩
    exact ⟨⟨_,v,i.symm⟩,⟨_,u,j.symm⟩⟩
abbrev MonotoneEndpointTags := @exercise_3_1_8_b -- 135:57-58

theorem exercise_3_1_8_c :
    let g := fun x : ℝ => if x ∈ Ioo (0:ℝ) 1 then x else 1/2
    let p := Part.cell (show (0:ℝ) < 1 by norm_num)
    p.L g = 0 ∧ p.U g = 1 ∧ ¬ p.tag g (p.L g) ∧ ¬ p.tag g (p.U g) := by
  intro g p
  have i : ∀ x, g x ∈ Ioo (0:ℝ) 1 := by intro x; unfold g; split <;> first | assumption | norm_num
  have h : Bounds g 0 1 0 1 := fun x _ => ⟨(i x).1.le,(i x).2.le⟩
  have k : Bd g 0 1 := ⟨_,_,h⟩
  obtain ⟨l,r⟩ := h.extrema zero_le_one
  have u : lo g 0 1 = 0 := by
    apply le_antisymm _ l
    by_contra! t
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min t zero_lt_one)
    obtain ⟨a,b⟩ := lt_min_iff.mp hx'
    exact a.not_ge (by simpa [g,hx,b] using (k.localBounds x ⟨hx.le,b.le⟩).1)
  have v : hi g 0 1 = 1 := by
    apply le_antisymm r
    by_contra! t
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt t zero_lt_one)
    obtain ⟨a,b⟩ := max_lt_iff.mp hx
    exact a.not_ge (by simpa [g,b,hx'] using (k.localBounds x ⟨b.le,hx'.le⟩).2)
  simp only [p,Part.L,Part.U,Part.tag,Part.sum,u,v,sub_zero,mul_one]
  exact ⟨trivial,trivial,by rintro ⟨x,_,t⟩; exact (i x).1.ne t,
    by rintro ⟨x,_,t⟩; exact (i x).2.ne' t⟩
abbrev MissingBothExtremeTags := exercise_3_1_8_c -- 135:59-60

def mixed (f g : ℝ → ℝ) (x : ℝ) := if Irrational x then f x else g x

private theorem mixed_bounds (h : Bounds f a b m M) (k : Bounds g a b m M) :
    Bd (mixed f g) a b := by
  refine ⟨m,M,fun x hx => ?_⟩
  unfold mixed; split <;> [exact h x hx;exact k x hx]

private theorem mixed_cells (p : Part (0:ℝ) 1) :
    (p.L (mixed (fun x => -x) id) = p.L (fun x => -x) ∧
      p.U (mixed (fun x => -x) id) = p.U id) ∧
    (p.L (mixed id (fun _ => 1)) = p.L id ∧ p.U (mixed id (fun _ => 1)) = p.U (fun _ => 1)) := by
  suffices ∀ {x y}, (0:ℝ) ≤ x → y ≤ 1 → ∀ q : Part x y,
      (q.L (mixed (fun x => -x) id) = q.L (fun x => -x) ∧
      q.U (mixed (fun x => -x) id) = q.U id) ∧
      (q.L (mixed id (fun _ => 1)) = q.L id ∧ q.U (mixed id (fun _ => 1)) = q.U (fun _ => 1)) from
    this le_rfl le_rfl p
  intro x y l r q
  induction q with
  | point => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | join p q i j =>
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := i l (q.le.trans r)
    obtain ⟨⟨e,f⟩,⟨g,h⟩⟩ := j (l.trans p.le) r
    simp [Part.joinL,Part.joinU,a,b,c,d,e,f,g,h]
  | @cell x y e =>
    let F := mixed (fun x => -x) id
    let G := mixed id (fun _ => 1)
    have hf : Bounds F x y (-y) y := by
      intro t ht; unfold F mixed; simp only [id]; split <;> constructor <;> linarith [ht.1,ht.2]
    have hg : Bounds G x y x 1 := by
      intro t ht; unfold G mixed; simp only [id]; split <;> constructor <;> linarith [ht.1,ht.2]
    have B : Bd F x y := ⟨_,_,hf⟩
    have C : Bd G x y := ⟨_,_,hg⟩
    have i : lo F x y = -y := by
      apply le_antisymm _ (hf.extrema e.le).1
      by_contra! t
      obtain ⟨z,hz,k,j⟩ := exists_irrational_btwn (max_lt e (show -lo F x y < y by linarith))
      have w := (B.localBounds z ⟨(max_lt_iff.mp k).1.le,j.le⟩).1
      simp only [F,mixed,if_pos hz] at w
      unfold F at k; linarith [(max_lt_iff.mp k).2]
    have j : hi F x y = y := by
      apply le_antisymm (hf.extrema e.le).2
      by_contra! t
      obtain ⟨q,k,u⟩ := exists_rat_btwn (max_lt e t)
      have w := (B.localBounds q ⟨(max_lt_iff.mp k).1.le,u.le⟩).2
      rw [show F q = q from if_neg (fun n => n ⟨q,rfl⟩)] at w
      exact (max_lt_iff.mp k).2.not_ge w
    have k : lo G x y = x := by
      apply le_antisymm _ (hg.extrema e.le).1
      by_contra! t
      obtain ⟨z,hz,u,v⟩ := exists_irrational_btwn (lt_min e t)
      have w := (C.localBounds z ⟨u.le,(lt_min_iff.mp v).1.le⟩).1
      rw [show G z = z from if_pos hz] at w
      exact (lt_min_iff.mp v).2.not_ge w
    obtain ⟨q,hq,uq⟩ := exists_rat_btwn e
    have z : hi G x y = 1 := le_antisymm (hg.extrema e.le).2
      ((show G q = 1 from if_neg (fun n => n ⟨q,rfl⟩)).symm.le.trans
        (C.localBounds q ⟨hq.le,uq.le⟩).2)
    have w := (endpoints (f := fun x => -x) (c := -y) (d := -x) e.le
      (fun _ h => ⟨neg_le_neg h.2,neg_le_neg h.1⟩)
      ⟨_,right_mem_Icc.mpr e.le,rfl⟩ ⟨_,left_mem_Icc.mpr e.le,rfl⟩).1
    have o := (incEnds e.le (show MonotoneOn (fun _ : ℝ => (1:ℝ)) (Icc x y) from
      fun _ _ _ _ _ => le_rfl)).2
    unfold F at i j; unfold G at k z
    simp [Part.L,Part.U,Part.sum,i,j,k,z,w,o,(incEnds e.le (monotone_id.monotoneOn _)).1,
      (incEnds e.le (monotone_id.monotoneOn _)).2]

theorem exercise_3_1_9_a :
    lower (mixed (fun x => -x) id) 0 1 = -1/2 ∧ upper (mixed (fun x => -x) id) 0 1 = 1/2 := by
  have h : Has id 0 1 (1/2) := exercise_5_1_2
  have k := exercise_5_2_1 h.1
  unfold lower upper
  rw [funext (fun p => (mixed_cells p).1.1),funext (fun p => (mixed_cells p).1.2)]
  exact ⟨(p185_l36 k.1).1.symm.trans (k.2.trans (by rw [h.2]; ring)),
    (p185_l36 h.1).2.symm.trans h.2⟩
abbrev OppositeDenseBranches := exercise_3_1_9_a -- 136:3-12

theorem answer_3_1_9_a_counterexample :
    ¬ (lower (mixed (fun x => -x) id) 0 1 = 1/2 ∧
      upper (mixed (fun x => -x) id) 0 1 = -1/2) := by
  rw [exercise_3_1_9_a.1]; norm_num
abbrev ReversedPairCannotBeLowerThenUpper := answer_3_1_9_a_counterexample -- 563:65-67

theorem exercise_3_1_9_b :
    lower (mixed id (fun _ => 1)) 0 1 = 1/2 ∧ upper (mixed id (fun _ => 1)) 0 1 = 1 := by
  have h : Has id 0 1 (1/2) := exercise_5_1_2
  have k := example_5_1_11 zero_le_one 1
  unfold lower upper
  rw [funext (fun p => (mixed_cells p).2.1),funext (fun p => (mixed_cells p).2.2)]
  exact ⟨(p185_l36 h.1).1.symm.trans h.2,(p185_l36 k.1).2.symm.trans (by rw [k.2]; norm_num)⟩
abbrev UnitAndIdentityDenseBranches := exercise_3_1_9_b -- 136:13-17

end Trench.IntroductionToRealAnalysis.Chapter03
