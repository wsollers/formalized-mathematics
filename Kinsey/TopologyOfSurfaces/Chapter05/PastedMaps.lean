import Kinsey.TopologyOfSurfaces.Chapter05.PastedFlags
import Kinsey.TopologyOfSurfaces.Chapter04.Joins

/-! Two regular piles of polygons whose flags correspond are homeomorphic: turn or overturn each
polygon onto its partner. The homeomorphism carries cells to cells. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Topology Function Metric Chapter03 Chapter04 Chapter04.Words
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- A map of the disc that runs along rays from the center at constant speed. -/
def OnRays (d : D → D) : Prop := ∀ (r : ℝ) (z w : D), (w : ℂ) = r*z → (d w : ℂ) = r*d z

lemma OnRays.ext {d e : D → D} (hd : OnRays d) (he : OnRays e) (h : ∀ z : Circle, d (Chapter01.rim z) = e (Chapter01.rim z)) :
    d = e := by
  funext w
  obtain ⟨z,hz⟩ : ∃ z : Circle, (w : ℂ) = (‖(w : ℂ)‖ : ℝ)*(z : ℂ) := by
    by_cases o : (w : ℂ) = 0
    · exact ⟨1,by rw [o,norm_zero,Complex.ofReal_zero,zero_mul]⟩
    · have n : (‖(w : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr o)
      refine ⟨⟨(w : ℂ)/(‖(w : ℂ)‖ : ℝ),mem_sphere_zero_iff_norm.mpr ?_⟩,(mul_div_cancel₀ _ n).symm⟩
      rw [norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr o)]
  apply Subtype.ext
  rw [hd _ (Chapter01.rim z) w hz,h z]
  exact (he _ (Chapter01.rim z) w hz).symm

lemma OnRays.comp {d e : D → D} (hd : OnRays d) (he : OnRays e) : OnRays (d ∘ e) :=
  fun r z w h => hd r _ _ (he r z w h)

lemma side_mod {N : ℕ} (hN : 0 < N) {x y : ℕ} (h : x%N = y%N) (t : I) : side N x t = side N y t := by
  have k (q i : ℕ) : side N (N*q+i) t = side N i t := by
    induction q with
    | zero => rw [mul_zero,zero_add]
    | succ q ih => rw [show N*(q+1)+i = N+(N*q+i) by ring,side_period hN,ih]
  rw [← Nat.div_add_mod x N,k,h,← k (y/N) (y%N),Nat.div_add_mod]

/-- Turn or overturn a polygon so that one side goes to a chosen one. -/
lemma face_turn {N : ℕ} (hN : 0 < N) (k : ℕ) (c : Bool) : ∃ d : D → D, Continuous d ∧ OnRays d ∧
    (∀ z, ‖(d z : ℂ)‖ = ‖(z : ℂ)‖) ∧
    ∀ i x t, (if c then (x+i)%N = k%N else x%N = (k+i)%N) → d (side N i t) = side N x (toward (!c) t) := by
  cases c
  · refine ⟨spin (Wrap (k/N)),(spin _).continuous,fun r z w h => ?_,fun z => ?_,fun i x t h => ?_⟩
    · change _*(w : ℂ) = _*(_*(z : ℂ))
      rw [h]
      ring
    · change ‖_*(z : ℂ)‖ = _
      rw [norm_mul,Circle.norm_coe,one_mul]
    · rw [spin_side]
      exact (side_mod hN h t).symm
  · let j (z : D) : D := ⟨starRingEnd ℂ z,mem_closedBall_zero_iff.mpr
      ((RCLike.norm_conj _).trans_le (mem_closedBall_zero_iff.mp z.2))⟩
    have jc : Continuous j := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
    refine ⟨fun z => spin (Wrap ((k+1 : ℕ)/N)) (j z),(spin _).continuous.comp jc,fun r z w h => ?_,fun z => ?_,fun i x t h => ?_⟩
    · change _*(starRingEnd ℂ (w : ℂ)) = _*(_*starRingEnd ℂ (z : ℂ))
      rw [h,map_mul,Complex.conj_ofReal]
      ring
    · change ‖_*starRingEnd ℂ (z : ℂ)‖ = _
      rw [norm_mul,Circle.norm_coe,one_mul,RCLike.norm_conj]
    · have e : Wrap ((k+1 : ℕ)/N) = Wrap ((x+i+1 : ℕ)/N) := by
        have := rim_inj (side_mod hN (show (k+1)%N = (x+i+1)%N from (Nat.ModEq.add_right 1 h).symm) 0)
        simpa only [Set.Icc.coe_zero,add_zero] using this
      rw [e]
      apply Subtype.ext
      change ((Wrap _ : Circle) : ℂ)*starRingEnd ℂ ((Wrap _ : Circle) : ℂ) = ((Wrap _ : Circle) : ℂ)
      rw [← Circle.coe_inv_eq_conj,← wrap_neg,← Circle.coe_mul,← wrap_add]
      congr 2
      change _ = ((x:ℝ)+(1-t.val))/N
      push_cast
      ring

variable {W V : List Word} {n m : ℕ}

lemma rays_back (f : Slice W) (i : ℕ) : (follow W)^[i] (before^[i] f) = f :=
  LeftInverse.iterate follow_before i f

section Match
variable (h : RegularPile W n m) (k : RegularPile V n m) (φ : Spot W ≃ Spot V)

/-- A matching of flags that respects their neighbors. -/
def Matches : Prop := ∀ a < 3, ∀ x, φ (h.move a x) = k.move a (φ x)

/-- The side matched to a given one. -/
def aim (f : Slice W) : Slice V := (φ (f,false)).1
/-- Whether its direction is reversed. -/
def swaps (f : Slice W) : Bool := (φ (f,false)).2

variable {h k φ} (M : Matches h k φ)
include M

lemma match_at (f : Slice W) (b : Bool) : φ (f,b) = (aim φ f,b ^^ swaps φ f) := by
  cases b
  · rw [Bool.false_xor]; rfl
  · rw [Bool.true_xor]
    exact M 0 (by norm_num) (f,false)

lemma Matches.symm : Matches k h φ.symm := fun a ha x => by
  rw [Equiv.symm_apply_eq,M a ha,φ.apply_symm_apply]

lemma aim_follow (f : Slice W) : swaps φ (follow W f) = swaps φ f ∧
    aim φ (follow W f) = if swaps φ f then before (aim φ f) else follow V (aim φ f) := by
  have e := M 1 (by norm_num) (f,true)
  rw [match_at M f true] at e
  change φ (follow W f,false) = _ at e
  cases c : swaps φ f
  · rw [c] at e
    exact ⟨congrArg Prod.snd e,congrArg Prod.fst e⟩
  · rw [c] at e
    exact ⟨congrArg Prod.snd e,congrArg Prod.fst e⟩

lemma aim_iterate (f : Slice W) (i : ℕ) : swaps φ ((follow W)^[i] f) = swaps φ f ∧
    aim φ ((follow W)^[i] f) = if swaps φ f then before^[i] (aim φ f) else (follow V)^[i] (aim φ f) := by
  induction i with
  | zero => exact ⟨rfl,by cases swaps φ f <;> rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply',(aim_follow M _).1,(aim_follow M _).2,ih.1,ih.2]
    refine ⟨rfl,?_⟩
    cases swaps φ f
    · exact (iterate_succ_apply' (follow V) i _).symm
    · exact (iterate_succ_apply' before i _).symm

/-- The polygons are turned onto their partners so that matched sides agree. -/
theorem polygons (hn : 0 < n) : ∃ (J : Fin W.length → Fin V.length) (d : Fin W.length → D → D),
    (∀ j, Continuous (d j) ∧ OnRays (d j) ∧ ∀ z, ‖(d j z : ℂ)‖ = ‖(z : ℂ)‖) ∧
    ∀ f t, (J f.1,d f.1 (side (W.get f.1).length f.2 t)) = rimAt V (aim φ f) (toward (!swaps φ f) t) := by
  have pos (j : Fin W.length) : 0 < (W.get j).length := by rw [h.sides _ (W.get_mem _)]; exact hn
  let o (j : Fin W.length) : Slice W := ⟨j,⟨0,pos j⟩⟩
  choose d d1 d2 d3 d4 using fun j => face_turn hn (aim φ (o j)).2.val (swaps φ (o j))
  refine ⟨fun j => (aim φ (o j)).1,d,fun j => ⟨d1 j,d2 j,d3 j⟩,fun f t => ?_⟩
  have e : (follow W)^[f.2.val] (o f.1) = f := by
    rw [follow_iterate]
    refine congrArg (Sigma.mk f.1) (Fin.ext ?_)
    change (0+f.2.val)%_ = _
    rw [zero_add,Nat.mod_eq_of_lt f.2.isLt]
  obtain ⟨e1,e2⟩ := aim_iterate M (o f.1) f.2.val
  rw [e] at e1 e2
  have D4 := d4 f.1 f.2.val (aim φ f).2.val t
  have l := k.len (aim φ f)
  have l' := h.len f
  have both : (aim φ f).1 = (aim φ (o f.1)).1 ∧
      (if swaps φ (o f.1) then ((aim φ f).2.val+f.2.val)%n = (aim φ (o f.1)).2.val%n
        else (aim φ f).2.val%n = ((aim φ (o f.1)).2.val+f.2.val)%n) := by
    generalize aim φ (o f.1) = g at e2 ⊢
    generalize aim φ f = g' at e2 l ⊢
    cases c : swaps φ (o f.1)
    · rw [c,if_neg (by decide),follow_iterate] at e2
      subst e2
      refine ⟨rfl,?_⟩
      rw [if_neg (by decide)]
      exact (congrArg (fun a => (g.2.val+f.2.val)%a%n) (k.len g)).trans (Nat.mod_mod _ _)
    · rw [c,if_pos rfl] at e2
      have b : (follow V)^[f.2.val] g' = g := by rw [e2]; exact rays_back g _
      rw [follow_iterate] at b
      subst b
      refine ⟨rfl,?_⟩
      rw [if_pos rfl]
      exact ((congrArg (fun a => (g'.2.val+f.2.val)%a%n) l).trans (Nat.mod_mod _ _)).symm
  rw [e1]
  refine Prod.ext both.1.symm ?_
  exact (congrArg (fun a => d f.1 (side a f.2.val t)) l').trans ((D4 both.2).trans
    (congrArg (fun a => side a (aim φ f).2.val (toward (!swaps φ (o f.1)) t)) l).symm)

/-- Matched flags give a homeomorphism of the pasted piles that carries each open cell onto one. -/
theorem pasted_match (hn : 0 < n) : ∃ u : Pasted W ≃ₜ Pasted V, ∀ a ∈ pile W, ∃ b ∈ pile V,
    (pastedCells V).dim b = (pastedCells W).dim a ∧ u '' (pastedCells W).core a = (pastedCells V).core b := by
  obtain ⟨J,d,hd,hJ⟩ := polygons M hn
  obtain ⟨J',d',hd',hJ'⟩ := polygons (Matches.symm M) hn
  have glue {W V : List Word} {h : RegularPile W n m} {k : RegularPile V n m} {φ : Spot W ≃ Spot V}
      (M : Matches h k φ) {J : Fin W.length → Fin V.length} {d : Fin W.length → D → D}
      (hJ : ∀ f t, (J f.1,d f.1 (side (W.get f.1).length f.2 t)) = rimAt V (aim φ f) (toward (!swaps φ f) t))
      (x y) (r : pairing W x y) : (Quot.mk _ (J x.1,d x.1 x.2) : Pasted V) = Quot.mk _ (J y.1,d y.1 y.2) := by
    obtain ⟨f,g,t,e,rfl,rfl⟩ := pairing_iff.mp r
    refine (congrArg (Quot.mk _) (hJ f _)).trans (Eq.trans ?_ (congrArg (Quot.mk _) (hJ g _)).symm)
    rcases h.mate_only e.symm with rfl | rfl
    · rfl
    have q := M 2 (by norm_num) (f,false)
    rw [match_at M f false] at q
    change φ (h.mate f,_) = (k.mate (aim φ f),_) at q
    rw [match_at M (h.mate f)] at q
    obtain ⟨q1,q2⟩ := Prod.mk.inj q
    refine Quot.sound (pairing_iff.mpr ⟨aim φ f,aim φ (h.mate f),
      toward (letter V (aim φ f)).along (toward (!swaps φ f) (toward (letter W f).along t)),?_,?_,?_⟩)
    · rw [q1]; exact (k.mate_label _).symm
    · rw [toward_twice]
    · rw [q1]
      congr 1
      revert q2
      have gen : ∀ a b a' b' c c' : Bool,
          ((false ^^ (a ^^ b)) ^^ c') = ((false ^^ c) ^^ (a' ^^ b')) →
          toward (!c') (toward b t) = toward b' (toward a' (toward (!c) (toward a t))) := by
        have s := unitInterval.symm_symm t
        intro a b a' b' c c'
        cases a <;> cases b <;> cases a' <;> cases b' <;> cases c <;> cases c' <;>
          simp [toward,s]
      exact gen _ _ _ _ _ _
  have cont {W V : List Word} {J : Fin W.length → Fin V.length} {d : Fin W.length → D → D}
      (c : ∀ j, Continuous (d j)) : Continuous fun x : Fin W.length × D => (Quot.mk _ (J x.1,d x.1 x.2) : Pasted V) :=
    continuous_quot_mk.comp ((continuous_of_discreteTopology.comp continuous_fst).prodMk
      (continuous_prod_of_discrete_left.mpr c))
  have back {W V : List Word} {h : RegularPile W n m} {k : RegularPile V n m} {φ : Spot W ≃ Spot V}
      (M : Matches h k φ) {J : Fin W.length → Fin V.length} {d : Fin W.length → D → D}
      (hd : ∀ j, Continuous (d j) ∧ OnRays (d j) ∧ ∀ z, ‖(d j z : ℂ)‖ = ‖(z : ℂ)‖)
      (hJ : ∀ f t, (J f.1,d f.1 (side (W.get f.1).length f.2 t)) = rimAt V (aim φ f) (toward (!swaps φ f) t))
      {J' : Fin V.length → Fin W.length} {d' : Fin V.length → D → D}
      (hd' : ∀ j, Continuous (d' j) ∧ OnRays (d' j) ∧ ∀ z, ‖(d' j z : ℂ)‖ = ‖(z : ℂ)‖)
      (hJ' : ∀ f t, (J' f.1,d' f.1 (side (V.get f.1).length f.2 t)) = rimAt W (aim φ.symm f) (toward (!swaps φ.symm f) t))
      (j : Fin W.length) : J' (J j) = j ∧ ∀ z, d' (J j) (d j z) = z := by
    have pos : 0 < (W.get j).length := by rw [h.sides _ (W.get_mem _)]; exact hn
    have sides (f : Slice W) (t : I) :
        (J' (J f.1),d' (J f.1) (d f.1 (side (W.get f.1).length f.2 t))) = rimAt W f t := by
      have e := hJ' (aim φ f) (toward (!swaps φ f) t)
      have q : φ.symm (aim φ f,false) = (f,swaps φ f) := by
        rw [Equiv.symm_apply_eq,match_at M,Bool.xor_self]
      rw [show aim φ.symm (aim φ f) = f from congrArg Prod.fst q,
        show swaps φ.symm (aim φ f) = swaps φ f from congrArg Prod.snd q,toward_twice] at e
      refine Eq.trans ?_ e
      exact congrArg (fun x : Fin V.length × D => (J' x.1,d' x.1 x.2)) (hJ f t)
    refine ⟨congrArg Prod.fst (sides ⟨j,⟨0,pos⟩⟩ 0),congrFun (?_ : d' (J j) ∘ d j = id)⟩
    refine ((hd' _).2.1.comp (hd _).2.1).ext (fun _ _ _ e => e) fun z => ?_
    obtain ⟨i,hi,t,e⟩ := rim_onto pos (z := Chapter01.rim z) z.norm_coe
    rw [← e]
    exact congrArg Prod.snd (sides ⟨j,⟨i,hi⟩⟩ t)
  have b1 := back M hd hJ hd' hJ'
  have b2 := back (Matches.symm M) hd' hJ' hd (by simpa only [Equiv.symm_symm] using hJ)
  let u : Pasted W ≃ₜ Pasted V :=
    { toFun := Quot.lift (fun x => Quot.mk _ (J x.1,d x.1 x.2)) (glue M hJ)
      invFun := Quot.lift (fun x => Quot.mk _ (J' x.1,d' x.1 x.2)) (glue (Matches.symm M) hJ')
      left_inv := by
        rintro ⟨j,z⟩
        exact congrArg (Quot.mk _) (Prod.ext (b1 j).1 ((b1 j).2 z))
      right_inv := by
        rintro ⟨j,z⟩
        exact congrArg (Quot.mk _) (Prod.ext (b2 j).1 ((b2 j).2 z))
      continuous_toFun := continuous_quot_lift _ (cont fun j => (hd j).1)
      continuous_invFun := continuous_quot_lift _ (cont fun j => (hd' j).1) }
  have uf (j z) : u (faceMap W j z) = faceMap V (J j) (d j z) := rfl
  have ue (f t) : u (edgeMap W f t) = edgeMap V (aim φ f) (toward (!swaps φ f) t) := congrArg (Quot.mk _) (hJ f t)
  refine ⟨u,?_⟩
  rintro _ (⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩)
  · refine ⟨.inl (J j),.inl ⟨_,rfl⟩,rfl,?_⟩
    change u '' (faceMap W j '' inside) = faceMap V (J j) '' inside
    rw [image_image]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨d j z,((hd j).2.2 z).trans_lt hz,(uf j z).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨d' (J j) z,((hd' _).2.2 z).trans_lt hz,(uf _ _).trans ?_⟩
      have := (b2 (J j)).2 z
      rw [(b1 j).1] at this
      rw [this]
  · refine ⟨_,.inr (.inl ⟨aim φ f,rfl⟩),rfl,?_⟩
    change u '' (pastedCells W).core (.inr (.inl _)) = (pastedCells V).core (.inr (.inl _))
    rw [edge_core,edge_core,image_image]
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,(toward_inner _ t).mpr ht,(ue f t).symm⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,(toward_inner (!swaps φ f) t).mpr ht,(ue f _).trans (by rw [toward_twice])⟩
  · obtain ⟨g,hg,_⟩ := place_nook (φ (f,false))
    refine ⟨_,.inr (.inr ⟨g,rfl⟩),rfl,?_⟩
    change u '' {nook W f} = {nook V g}
    rw [image_singleton,← hg]
    congr 1
    refine (ue f (tip false)).trans ?_
    rw [toward_tip,edgeMap_tip]
    exact congrArg (place V) (Prod.ext rfl (by
      change (!(!swaps φ f ^^ false)) = swaps φ f
      cases swaps φ f <;> rfl))

end Match
end
end Kinsey.TopologyOfSurfaces.Chapter05
