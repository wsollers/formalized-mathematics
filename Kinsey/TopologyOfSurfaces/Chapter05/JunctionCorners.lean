import Kinsey.TopologyOfSurfaces.Chapter05.SharedBorders

/-! In a map with as few borders as possible, at least three corners come together at every junction. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Set Function Chapter04 Chapter04.Words
open scoped Classical
noncomputable section

variable {W : List Word}

/-- A label that can be deleted without losing the surface or a pair of neighbors. -/
structure Spare (b : ℕ) (W : List Word) : Prop where
  used : 0 < tally b W.flatten
  slims : Slims b W
  other : ∀ i j : Fin W.length, i ≠ j → 0 < tally b (W.get i) → 0 < tally b (W.get j) →
    ∃ a, a ≠ b ∧ 0 < tally a (W.get i) ∧ 0 < tally a (W.get j)

lemma tally_drop (a b : ℕ) (w : Word) : tally a (drop b w) = if a = b then 0 else tally a w := by
  induction w with
  | nil => simp [drop_nil,tally_nil]
  | cons m w ih =>
    obtain ⟨c,s⟩ := m
    rw [drop_cons,tally_cons]
    split_ifs at ih ⊢ with h1 h2 h3 h4 h5 <;> simp_all [tally_cons]

lemma drop_length (b : ℕ) (w : Word) : (drop b w).length + tally b w = w.length := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨c,s⟩ := m
    rw [drop_cons,tally_cons,List.length_cons]
    split_ifs
    · omega
    · rw [List.length_cons]; omega

lemma tally_drops (a b : ℕ) (W : List Word) :
    tally a (W.map (drop b)).flatten = if a = b then 0 else tally a W.flatten := by
  induction W with
  | nil => simp [tally_nil]
  | cons w W ih => rw [List.map_cons,flatten_cons,flatten_cons,ih,tally_drop]; split_ifs <;> rfl

lemma letters_drop (b : ℕ) (W : List Word) :
    (W.map (drop b)).flatten.length + tally b W.flatten = W.flatten.length := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [List.map_cons,flatten_cons,List.flatten_cons,List.flatten_cons,List.length_append,List.length_append]
    have := drop_length b w
    omega

/-- Delete a spare label. -/
lemma Spare.delete {b : ℕ} (h : Spare b W) (hs : Sealed W) (three : ∀ w ∈ W, 3 ≤ w.length) :
    ∃ V : List Word, Same W V ∧ Sealed V ∧ V.flatten.length < W.flatten.length ∧
      ∃ e : Fin W.length ≃ Fin V.length, ∀ i j, (touch W).Adj i j → (touch V).Adj (e i) (e j) := by
  have get (i : Fin W.length) : (W.map (drop b)).get (finCongr (List.length_map _).symm i) = drop b (W.get i) := by
    simp
  refine ⟨W.map (drop b),h.slims,⟨?_,fun a => ?_⟩,?_,finCongr (List.length_map _).symm,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    have l := three w hw
    have d := drop_length b w
    have t : tally b w ≤ 2 := by
      have le : tally b w ≤ tally b W.flatten := by
        rw [tally_flatten]; exact List.le_sum_of_mem (List.mem_map_of_mem hw)
      rcases hs.two b with e | e <;> omega
    intro z
    rw [z,List.length_nil] at d
    omega
  · rw [tally_drops]
    split_ifs
    · exact .inl rfl
    · exact hs.two a
  · have := letters_drop b W
    have := h.used
    omega
  · rintro i j ⟨n,a,ha,ha'⟩
    refine ⟨fun e => n ((finCongr _).injective e),?_⟩
    by_cases e : a = b
    · subst e
      obtain ⟨c,hc,h1,h2⟩ := h.other i j n ha ha'
      exact ⟨c,by rw [get,tally_drop,if_neg hc]; exact h1,by rw [get,tally_drop,if_neg hc]; exact h2⟩
    · exact ⟨a,by rw [get,tally_drop,if_neg e]; exact ha,by rw [get,tally_drop,if_neg e]; exact ha'⟩

lemma tally_letter (f : Slice W) : 0 < tally (letter W f).label (W.get f.1) :=
  List.count_pos_iff.mpr (List.mem_map_of_mem (List.get_mem _ f.2))

lemma letter_tally {b : ℕ} {i : Fin W.length} (h : 0 < tally b (W.get i)) :
    ∃ f : Slice W, f.1 = i ∧ (letter W f).label = b := by
  obtain ⟨m,hm,e⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
  obtain ⟨k,hk⟩ := List.get_of_mem hm
  exact ⟨⟨i,k⟩,rfl,(congrArg Mark.label hk).trans e⟩

section Corners
variable (hs : Sealed W)

/-- The corner on the other side of the border that starts here. -/
def right (x : Slice W) : Slice W :=
  if (letter W (mate hs x)).along = (letter W x).along then mate hs x else follow W (mate hs x)

/-- The corner on the other side of the border that ends here. -/
def left (x : Slice W) : Slice W :=
  if (letter W (mate hs (before x))).along = (letter W (before x)).along
    then follow W (mate hs (before x)) else mate hs (before x)

lemma nook_follow (f : Slice W) : place W (f,true) = nook W (follow W f) := place_iff.mpr (Quot.sound (.turn f))

lemma nook_right (x : Slice W) : nook W (right hs x) = nook W x := by
  have k : place W (x,false) = place W (mate hs x,false ^^ ((letter W x).along ^^ (letter W (mate hs x)).along)) :=
    place_iff.mpr (Quot.sound (.glue false (mate_label hs x).symm))
  unfold right
  split_ifs with h
  · rw [h,Bool.xor_self] at k; exact k.symm
  · have : ((letter W x).along ^^ (letter W (mate hs x)).along) = true := by
      revert h; generalize (letter W x).along = p; generalize (letter W (mate hs x)).along = q
      revert p q; decide
    rw [this] at k
    exact (k.trans (nook_follow _)).symm

lemma nook_left (x : Slice W) : nook W (left hs x) = nook W x := by
  have k : place W (before x,true) = place W (mate hs (before x),true ^^
      ((letter W (before x)).along ^^ (letter W (mate hs (before x))).along)) :=
    place_iff.mpr (Quot.sound (.glue true (mate_label hs (before x)).symm))
  have k' : place W (before x,true) = nook W x := by rw [nook_follow,follow_before]
  unfold left
  split_ifs with h
  · rw [h,Bool.xor_self] at k; exact (k'.symm.trans (k.trans (nook_follow _))).symm
  · have : ((letter W (before x)).along ^^ (letter W (mate hs (before x))).along) = true := by
      revert h; generalize (letter W (before x)).along = p; generalize (letter W (mate hs (before x))).along = q
      revert p q; decide
    rw [this] at k
    exact (k'.symm.trans k).symm

lemma follow_inj : Injective (follow W) := LeftInverse.injective before_follow

lemma follow_ne (x : Slice W) (two : 2 ≤ (W.get x.1).length) : follow W x ≠ x := by
  intro h
  obtain ⟨j,k⟩ := x
  change 2 ≤ (W.get j).length at two
  have e : (k.val+1)%(W.get j).length = k.val := congrArg (fun z : Slice W => z.2.val) h
  have := k.isLt
  rcases lt_or_ge (k.val+1) (W.get j).length with l | l
  · rw [Nat.mod_eq_of_lt l] at e; omega
  · rw [show k.val+1 = (W.get j).length by omega,Nat.mod_self] at e; omega

lemma follow_twice_ne (x : Slice W) (three : 3 ≤ (W.get x.1).length) : follow W (follow W x) ≠ x := by
  intro h
  obtain ⟨j,k⟩ := x
  change 3 ≤ (W.get j).length at three
  have e : ((k.val+1)%(W.get j).length+1)%(W.get j).length = k.val := congrArg (fun z : Slice W => z.2.val) h
  rw [Nat.mod_add_mod] at e
  have := k.isLt
  rcases lt_or_ge (k.val+1+1) (W.get j).length with l | l
  · rw [Nat.mod_eq_of_lt l] at e; omega
  · rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_of_lt (by omega)] at e; omega

lemma opposite {f : Slice W} (h : ¬ (letter W (mate hs f)).along = (letter W f).along) :
    letter W (mate hs f) = ⟨(letter W f).label,!(letter W f).along⟩ :=
  (letter_mate hs f).resolve_left fun e => h (congrArg Mark.along e)

lemma equal {f : Slice W} (h : (letter W (mate hs f)).along = (letter W f).along) :
    letter W (mate hs f) = letter W f := by
  refine (letter_mate hs f).resolve_right fun e => ?_
  rw [e] at h
  exact (Bool.not_ne_self _) h

/-- A side whose partner follows it is spare. -/
lemma fold_spare (f : Slice W) (three : 3 ≤ (W.get f.1).length) (m : mate hs f = follow W f)
    (o : ¬ (letter W (mate hs f)).along = (letter W f).along) : Spare (letter W f).label W := by
  refine ⟨by rw [tally_two hs]; norm_num,fold_side hs f three m (m ▸ opposite hs o),fun i j n hi hj => ?_⟩
  have k {i : Fin W.length} (h : 0 < tally (letter W f).label (W.get i)) : i = f.1 := by
    obtain ⟨g,rfl,e⟩ := letter_tally h
    rcases mate_only hs e with rfl | rfl
    · rfl
    · rw [m]; rfl
  exact (n ((k hi).trans (k hj).symm)).elim

lemma both_spare (f g : Slice W) (d : (letter W f).label ≠ (letter W (follow W f)).label)
    (i1 : (letter W g).label = (letter W f).label ∨ (letter W (follow W g)).label = (letter W f).label)
    (i2 : (mate hs (follow W f)).1 = g.1) (sl : Slims (letter W (follow W f)).label W) :
    Spare (letter W (follow W f)).label W := by
  refine ⟨by rw [tally_two hs]; norm_num,sl,fun i j _ hi hj => ⟨_,d,?_⟩⟩
  have k {i : Fin W.length} (h : 0 < tally (letter W (follow W f)).label (W.get i)) :
      0 < tally (letter W f).label (W.get i) := by
    obtain ⟨x,rfl,e⟩ := letter_tally h
    rcases mate_only hs e with rfl | rfl
    · exact tally_letter f
    · rw [i2]
      rcases i1 with e | e
      · rw [← e]; exact tally_letter g
      · rw [← e]; exact tally_letter (follow W g)
  exact ⟨k hi,k hj⟩

/-- At a junction of fewer than three corners there is a spare label. -/
theorem few_corners (three : ∀ w ∈ W, 3 ≤ w.length) (x : Slice W)
    (h : right hs x = x ∨ left hs x = x ∨ left hs x = right hs x) : ∃ b, Spare b W := by
  have l (f : Slice W) : 3 ≤ (W.get f.1).length := three _ (W.get_mem _)
  have l2 (f : Slice W) : 2 ≤ (W.get f.1).length := (by norm_num : 2 ≤ 3).trans (l f)
  have fb := follow_before x
  by_cases h1 : right hs x = x
  · unfold right at h1
    split_ifs at h1 with a
    · exact (mate_ne hs x h1).elim
    · refine ⟨_,fold_spare hs (mate hs x) (l _) ((mate_mate hs x).trans h1.symm) ?_⟩
      rw [mate_mate]; exact fun e => a e.symm
  by_cases h2 : left hs x = x
  · unfold left at h2
    split_ifs at h2 with a
    · exact (mate_ne hs _ (follow_inj (h2.trans fb.symm))).elim
    · exact ⟨_,fold_spare hs (before x) (l _) (h2.trans fb.symm) a⟩
  have h3 := (h.resolve_left h1).resolve_left h2
  unfold left at h2
  unfold right left at h3
  rw [← fb] at h3
  rw [before_follow] at h3
  rw [← fb,before_follow] at h2
  generalize before x = f at h2 h3
  split_ifs at h2 h3 with a b b
  · have d : (letter W f).label ≠ (letter W (follow W f)).label := by
      intro e
      rcases mate_only hs e.symm with k | k
      · exact follow_ne f (l2 f) k
      · rw [k,mate_mate] at h3
        rw [← k] at h3
        exact follow_twice_ne f (l f) h3
    exact ⟨_,both_spare hs f (mate hs f) d (.inl (mate_label hs f)) (by rw [← h3]; rfl)
      (repeated hs f (mate hs f) (l f) (l2 _) rfl h3 d (equal hs a) (h3 ▸ equal hs b))⟩
  · have := mate_mate hs f
    rw [follow_inj h3,mate_mate] at this
    exact (follow_ne f (l2 f) this).elim
  · have := mate_mate hs f
    rw [h3,mate_mate] at this
    exact (follow_ne f (l2 f) this).elim
  · have d : (letter W f).label ≠ (letter W (follow W f)).label := by
      intro e
      rcases mate_only hs e.symm with k | k
      · exact follow_ne f (l2 f) k
      · exact h2 k.symm
    exact ⟨_,both_spare hs f (mate hs (follow W f)) d (.inr (by rw [← h3]; exact mate_label hs f)) rfl
      (turned hs f (mate hs (follow W f)) (l f) (l2 _) rfl h3.symm d (opposite hs b) (h3 ▸ opposite hs a))⟩

end Corners
end

end Kinsey.TopologyOfSurfaces.Chapter05.Seven
