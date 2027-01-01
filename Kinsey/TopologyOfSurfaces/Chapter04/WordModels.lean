import Kinsey.TopologyOfSurfaces.Chapter04.WordSums
import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams
import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- The four-sided polygon as an actual square. -/
theorem squareCell : ∃ s : D ≃ₜ Square, (∀ t, s (side 4 0 t) = (t,0)) ∧
    (∀ t, s (side 4 1 t) = (1,t)) ∧ (∀ t, s (side 4 2 t) = (unitInterval.symm t,1)) ∧
    ∀ t, s (side 4 3 t) = (0,unitInterval.symm t) := by
  obtain ⟨u,ui,ur,us⟩ := boxCell (m := 1) one_pos
  have mem (x) : u x ∈ Box := ur ▸ mem_range_self x
  let f : D → Square := fun x => (⟨(u x).re,(mem x).1⟩,⟨(u x).im,(mem x).2⟩)
  have cf : Continuous f := ((Complex.continuous_re.comp u.continuous).subtype_mk _).prodMk
    ((Complex.continuous_im.comp u.continuous).subtype_mk _)
  have bf : Bijective f := by
    refine ⟨fun x y h => ui (Complex.ext (congrArg (fun p : Square => p.1.val) h)
      (congrArg (fun p : Square => p.2.val) h)),fun ⟨a,b⟩ => ?_⟩
    obtain ⟨x,hx⟩ : (⟨a.val,b.val⟩ : ℂ) ∈ range u := ur ▸ ⟨a.property,b.property⟩
    exact ⟨x,Prod.ext (Subtype.ext (congrArg Complex.re hx)) (Subtype.ext (congrArg Complex.im hx))⟩
  have val (i : ℕ) (hi : i < 4) (t : I) : u (side 4 i t) = track 1 (i+t.val) := by
    have := side_bounds hi t
    exact us _ this.1 (by norm_num at this ⊢; linarith [this.2])
  have put {x : D} {a b : I} (h : u x = ⟨a.val,b.val⟩) : f x = (a,b) :=
    Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))
  refine ⟨cf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf),fun t => put ?_,fun t => put ?_,
    fun t => put ?_,fun t => put ?_⟩ <;>
    rw [val _ (by norm_num),track] <;>
    obtain ⟨t,t0,t1⟩ := t <;>
    split_ifs with h1 h2 h3 <;>
    norm_num at h1 <;> (try norm_num at h2) <;> (try norm_num at h3) <;>
    refine Complex.ext ?_ ?_ <;>
    norm_num [unitInterval.coe_symm_eq] <;> linarith

lemma four {m0 m1 m2 m3 : Mark} {z : D} {c : ℕ} {t : I} (h : Marks [m0,m1,m2,m3] z c t) :
    (∃ i : Fin 4, [m0,m1,m2,m3][i.val]? = some ⟨c,true⟩ ∧ z = side 4 i t) ∨
    ∃ i : Fin 4, [m0,m1,m2,m3][i.val]? = some ⟨c,false⟩ ∧ z = side 4 i (unitInterval.symm t) := by
  obtain ⟨i,b,hi,rfl⟩ := h
  have hl : i < 4 := (List.getElem?_eq_some_iff.mp hi).1
  cases b
  · exact .inr ⟨⟨i,hl⟩,hi,rfl⟩
  · exact .inl ⟨⟨i,hl⟩,hi,rfl⟩

/-- The square with both pairs of opposite sides opposing. -/
theorem torus_word {a b : ℕ} (ab : a ≠ b) :
    Nonempty (Pasted [[Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]] ≃ₜ Torus) := by
  obtain ⟨s,s0,s1,s2,s3⟩ := squareCell
  set w := [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] with hw
  have read {z : D} {c : ℕ} {t : I} (h : Marks w z c t) :
      (c = a ∧ (s z = (t,0) ∨ s z = (t,1))) ∨ (c = b ∧ (s z = (1,t) ∨ s z = (0,t))) := by
    rcases four h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> fin_cases i <;> simp at hi
    · exact .inl ⟨hi.symm,.inl (s0 t)⟩
    · exact .inr ⟨hi.symm,.inl (s1 t)⟩
    · exact .inl ⟨hi.symm,.inr ((s2 _).trans (congrArg (·,(1 : I)) (unitInterval.symm_symm t)))⟩
    · exact .inr ⟨hi.symm,.inr ((s3 _).trans (congrArg ((0 : I),·) (unitInterval.symm_symm t)))⟩
  let T (p : Square) := top w [] (s.symm p)
  have horizontal (t : I) : T (t,0) = T (t,1) := Quot.sound ⟨a,t,
    ⟨0,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s0 t).symm⟩,
    ⟨2,false,rfl,by
      rw [Homeomorph.symm_apply_eq]
      exact ((s2 _).trans (congrArg (·,(1 : I)) (unitInterval.symm_symm t))).symm⟩⟩
  have vertical (t : I) : T (1,t) = T (0,t) := Quot.sound ⟨b,t,
    ⟨1,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s1 t).symm⟩,
    ⟨3,false,rfl,by
      rw [Homeomorph.symm_apply_eq]
      exact ((s3 _).trans (congrArg ((0 : I),·) (unitInterval.symm_symm t))).symm⟩⟩
  have across {p q : I} (r : I) (h : ends p q) : T (p,r) = T (q,r) := by
    rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl,(vertical r).symm,vertical r]
  have up {p q : I} (r : I) (h : ends p q) : T (r,p) = T (r,q) := by
    rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl,horizontal r,(horizontal r).symm]
  refine modelled ⟨torusMap ∘ s,(loop_cont.prodMap loop_cont).comp s.continuous⟩
    (torus_surj.comp s.surjective) ?_ ?_
  · intro x y c t hx hy
    refine (figure_4_13.1 _ _).mpr ?_
    change ends (s x).1 (s y).1 ∧ ends (s x).2 (s y).2
    rcases read hx with ⟨e,h | h⟩ | ⟨e,h | h⟩ <;> rcases read hy with ⟨e',k | k⟩ | ⟨e',k | k⟩ <;>
      first
      | exact (ab (e.symm.trans e')).elim
      | exact (ab (e'.symm.trans e)).elim
      | (rw [h,k]; simp [ends])
  · intro x y h
    obtain ⟨h1,h2⟩ := (figure_4_13.1 _ _).mp h
    have : T (s x) = T (s y) := (across _ h1).trans (up _ h2)
    simpa only [T,Homeomorph.symm_apply_apply] using this

/-- The square with one parallel and one opposing pair. -/
theorem klein_word {a b : ℕ} (ab : a ≠ b) :
    Nonempty (Pasted [[Mark.mk a true,Mark.mk b true,Mark.mk a true,Mark.mk b false]] ≃ₜ
      KleinBottle) := by
  letI : T2Space KleinBottle := p073_l16.1
  obtain ⟨s,s0,s1,s2,s3⟩ := squareCell
  set w := [Mark.mk a true,Mark.mk b true,Mark.mk a true,Mark.mk b false] with hw
  have read {z : D} {c : ℕ} {t : I} (h : Marks w z c t) :
      (c = a ∧ (s z = (t,0) ∨ s z = (unitInterval.symm t,1))) ∨
        (c = b ∧ (s z = (1,t) ∨ s z = (0,t))) := by
    rcases four h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> fin_cases i <;> simp at hi
    · exact .inl ⟨hi.symm,.inl (s0 t)⟩
    · exact .inr ⟨hi.symm,.inl (s1 t)⟩
    · exact .inl ⟨hi.symm,.inr (s2 _)⟩
    · exact .inr ⟨hi.symm,.inr ((s3 _).trans (congrArg ((0 : I),·) (unitInterval.symm_symm t)))⟩
  let T (p : Square) := top w [] (s.symm p)
  have horizontal (t : I) : T (t,0) = T (unitInterval.symm t,1) := Quot.sound ⟨a,t,
    ⟨0,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s0 t).symm⟩,
    ⟨2,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s2 _).symm⟩⟩
  have vertical (t : I) : T (1,t) = T (0,t) := Quot.sound ⟨b,t,
    ⟨1,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s1 t).symm⟩,
    ⟨3,false,rfl,by
      rw [Homeomorph.symm_apply_eq]
      exact ((s3 _).trans (congrArg ((0 : I),·) (unitInterval.symm_symm t))).symm⟩⟩
  have across {p q : I} (r : I) (h : ends p q) : T (p,r) = T (q,r) := by
    rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl,(vertical r).symm,vertical r]
  let R := Relation.EqvGen.setoid KleinSeams
  have below : R ≤ Setoid.ker T := by
    refine Setoid.eqvGen_le ?_
    rintro ⟨p,p'⟩ ⟨q,q'⟩ (⟨h,e⟩ | ⟨⟨e,e'⟩ | ⟨e,e'⟩,h⟩)
    · obtain rfl : p' = q' := e
      exact across _ h
    · obtain rfl : p' = 0 := e
      obtain rfl : q' = 1 := e'
      exact (horizontal p).trans (across _ h)
    · obtain rfl : p' = 1 := e
      obtain rfl : q' = 0 := e'
      have := horizontal (unitInterval.symm p)
      rw [unitInterval.symm_symm] at this
      exact this.symm.trans (across _ h)
  have rel {p q : Square} (h : KleinSeams p q) : (Quotient.mk R p : KleinBottle) = Quotient.mk R q :=
    Quotient.sound (Relation.EqvGen.rel _ _ h)
  refine modelled ⟨Quotient.mk R ∘ s,continuous_quotient_mk'.comp s.continuous⟩
    (Quotient.mk_surjective.comp s.surjective) ?_ ?_
  · intro x y c t hx hy
    change Quotient.mk R (s x) = Quotient.mk R (s y)
    have hor : (Quotient.mk R (t,0) : KleinBottle) = Quotient.mk R (unitInterval.symm t,1) :=
      rel (.inr ⟨.inl ⟨rfl,rfl⟩,.inl rfl⟩)
    have ver : (Quotient.mk R (1,t) : KleinBottle) = Quotient.mk R (0,t) :=
      rel (.inl ⟨.inr (.inr ⟨rfl,rfl⟩),rfl⟩)
    rcases read hx with ⟨e,h | h⟩ | ⟨e,h | h⟩ <;> rcases read hy with ⟨e',k | k⟩ | ⟨e',k | k⟩ <;>
      first
      | exact (ab (e.symm.trans e')).elim
      | exact (ab (e'.symm.trans e)).elim
      | (rw [h,k]; done)
      | (rw [h,k]; first | exact hor | exact hor.symm | exact ver | exact ver.symm)
  · intro x y h
    have : T (s x) = T (s y) := below (Quotient.exact h)
    simpa only [T,Homeomorph.symm_apply_apply] using this

lemma half_turn (t : I) : side 2 1 t = Chapter01.rim (-Wrap (t.val/2)) := by
  refine congrArg Chapter01.rim ?_
  rw [show ((1 : ℕ) + t.val) / (2 : ℕ) = 1/2 + t.val/2 by push_cast; ring,wrap_add,p057_l18.2.2.1]
  exact neg_one_mul _

lemma first_half (t : I) : side 2 0 t = Chapter01.rim (Wrap (t.val/2)) := by
  refine congrArg (fun x => Chapter01.rim (Wrap x)) ?_
  push_cast; ring

/-- The two-sided polygon with both arrows in agreement. -/
theorem plane_word (a : ℕ) :
    Nonempty (Pasted [[Mark.mk a true,Mark.mk a true]] ≃ₜ ProjectivePlane) := by
  set w := [Mark.mk a true,Mark.mk a true] with hw
  have read {z : D} {c : ℕ} {t : I} (h : Marks w z c t) : ∃ i : Fin 2, z = side 2 i t := by
    obtain ⟨i,b,hi,rfl⟩ := h
    have hl : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
    obtain rfl : b = true := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (Mark.mk.inj (Option.some.inj hi)).2.symm
      · exact (Mark.mk.inj (Option.some.inj hi)).2.symm
    exact ⟨⟨i,hl⟩,rfl⟩
  have pair (t : I) : top w [] (side 2 0 t) = top w [] (side 2 1 t) :=
    Quot.sound ⟨a,t,⟨0,true,rfl,rfl⟩,⟨1,true,rfl,rfl⟩⟩
  have norm1 (z : Circle) : ‖(Chapter01.rim z).val‖ = 1 := Circle.norm_coe z
  refine modelled ⟨project,project_cont⟩ rangeFactorization_surjective ?_ ?_
  · intro x y c t hx hy
    obtain ⟨i,rfl⟩ := read hx
    obtain ⟨j,rfl⟩ := read hy
    refine (figure_4_29.1 _ _).mpr ?_
    fin_cases i <;> fin_cases j
    · exact .inl rfl
    · refine .inr ⟨norm1 _,?_⟩
      change (side 2 0 t).val = -(side 2 1 t).val
      rw [first_half,half_turn]
      change (Wrap (t.val/2) : ℂ) = -((-Wrap (t.val/2) : Circle) : ℂ)
      rw [Circle.coe_neg,neg_neg]
    · refine .inr ⟨norm1 _,?_⟩
      change (side 2 1 t).val = -(side 2 0 t).val
      rw [first_half,half_turn]
      exact Circle.coe_neg _
    · exact .inl rfl
  · intro x y h
    rcases (figure_4_29.1 _ _).mp h with rfl | ⟨n,e⟩
    · rfl
    let z : Circle := ⟨x.val,mem_sphere_zero_iff_norm.mpr n⟩
    have hx : x = Chapter01.rim z := rfl
    have hy : y = Chapter01.rim (-z) := Subtype.ext (by
      change y.val = ((-z : Circle) : ℂ)
      rw [Circle.coe_neg]
      change y.val = -x.val
      rw [e,neg_neg])
    obtain ⟨r,hr⟩ := loop_surj z
    change Wrap r.val = z at hr
    rcases le_total r.val (1/2) with h | h
    · let t : I := ⟨2*r.val,by linarith [r.property.1],by linarith⟩
      have ht : t.val/2 = r.val := by change 2*r.val/2 = _; ring
      have := pair t
      rwa [first_half,half_turn,ht,hr,← hx,← hy] at this
    · let t : I := ⟨2*r.val-1,by linarith,by linarith [r.property.2]⟩
      have ht : Wrap (t.val/2) = -z := by
        rw [← hr]
        have : r.val = 1/2 + t.val/2 := by change r.val = 1/2 + (2*r.val-1)/2; ring
        rw [this,wrap_add,p057_l18.2.2.1]
        change _ = -(-1 * _)
        rw [neg_one_mul,neg_neg]
      have := pair t
      rw [first_half,half_turn,ht,neg_neg,← hx,← hy] at this
      exact this.symm

lemma handle_word (i : ℕ) : Nonempty (Pasted [handle i] ≃ₜ Torus) := torus_word (by omega)

lemma handle_step (n : ℕ) : HandleWord (n+1) = HandleWord n ++ handle n := by
  simp [HandleWord,figure_4_28,List.range_succ]

lemma crosscap_step (n : ℕ) :
    CrosscapWord (n+1) = CrosscapWord n ++ [Mark.mk n true,Mark.mk n true] := by
  simp [CrosscapWord,figure_4_31,List.range_succ]

lemma handle_labels (n : ℕ) : ∀ m ∈ HandleWord n, m.label < 2*n := by
  induction n with
  | zero => simp [HandleWord,figure_4_28]
  | succ n ih =>
    intro m hm
    rw [handle_step,List.mem_append] at hm
    rcases hm with hm | hm
    · have := ih m hm; omega
    · simp only [handle,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

lemma crosscap_labels (n : ℕ) : ∀ m ∈ CrosscapWord n, m.label < n := by
  simp only [CrosscapWord,figure_4_31,List.mem_flatMap,List.mem_range]
  rintro m ⟨i,hi,hm⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
  subst hm
  exact hi

lemma handle_ne (n : ℕ) : HandleWord (n+1) ≠ [] := by rw [handle_step]; simp [handle]
lemma crosscap_ne (n : ℕ) : CrosscapWord (n+1) ≠ [] := by rw [crosscap_step]; simp

/-- Every handle word presents the iterated torus sum with its number of handles. -/
theorem handles (n : ℕ) : Surface (Pasted [HandleWord (n+1)]) ∧
    IteratedSum Torus (n+1) (Pasted [HandleWord (n+1)]) := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := handle_word 0
    have h : HandleWord (0+1) = handle 0 := by simp [HandleWord,figure_4_28]
    rw [h]
    exact ⟨Surface.pull e p071_l27,.one e⟩
  | succ n ih =>
    obtain ⟨e⟩ := handle_word (n+1)
    rw [handle_step (n+1)]
    obtain ⟨hs,p,q,⟨f⟩⟩ := add_word (handle_ne n) (by simp [handle]) (by
      intro m hm k hk
      have := handle_labels _ k hk
      simp only [handle,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (handle_unwinds (n+1)) (Homeomorph.refl _) e ih.1 p071_l27
    exact ⟨hs,.add ih.2 ih.1 p071_l27 p q _ f⟩

/-- Every doubled-letter word presents the iterated projective sum. -/
theorem crosscaps (n : ℕ) : Surface (Pasted [CrosscapWord (n+1)]) ∧
    IteratedSum ProjectivePlane (n+1) (Pasted [CrosscapWord (n+1)]) := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := plane_word 0
    have h : CrosscapWord (0+1) = [Mark.mk 0 true,Mark.mk 0 true] := by
      simp [CrosscapWord,figure_4_31]
    rw [h]
    exact ⟨Surface.pull e p077_l04,.one e⟩
  | succ n ih =>
    obtain ⟨e⟩ := plane_word (n+1)
    rw [crosscap_step (n+1)]
    obtain ⟨hs,p,q,⟨f⟩⟩ := add_word (crosscap_ne n) (by simp) (by
      intro m hm k hk
      have := crosscap_labels _ k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
      subst hm
      dsimp only
      omega) (twin_unwinds (n+1)) (Homeomorph.refl _) e ih.1 p077_l04
    exact ⟨hs,.add ih.2 ih.1 p077_l04 p q _ f⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
