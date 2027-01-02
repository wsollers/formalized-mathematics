import Kinsey.TopologyOfSurfaces.Chapter05.JunctionCorners
import Kinsey.TopologyOfSurfaces.Chapter05.SevenAround

/-! Seven countries that all meet each other, on a surface of Euler number zero and with no spare border:
every country has six sides, one for each other country, and three corners come together everywhere. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Function Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

structure Tight (W : List Word) : Prop where
  closed : Sealed W
  seven : W.length = 7
  meet : ∀ i j, i ≠ j → (touch W).Adj i j
  plain : ∀ b, ¬ Spare b W
  flat : pileEuler W = 0

/-- Each other country lies across some side. -/
lemma meets_all {W : List Word} (hs : Sealed W) (meet : ∀ i j, i ≠ j → (touch W).Adj i j) (i : Fin W.length) :
    univ.erase i ⊆ univ.image fun k => (mate hs ⟨i,k⟩).1 := fun j hj => by
  obtain ⟨_,a,ha,hb⟩ := meet i j (mem_erase.mp hj).1.symm
  obtain ⟨⟨i,k⟩,rfl,rfl⟩ := letter_tally ha
  obtain ⟨g,rfl,e⟩ := letter_tally hb
  rcases mate_only hs e with rfl | rfl
  · exact ((mem_erase.mp hj).1 rfl).elim
  · exact mem_image.mpr ⟨k,mem_univ _,rfl⟩

/-- Among seven countries that all meet, each has six sides or more. -/
lemma long {W : List Word} (hs : Sealed W) (seven : W.length = 7) (meet : ∀ i j, i ≠ j → (touch W).Adj i j)
    (i : Fin W.length) : 6 ≤ (W.get i).length := by
  have : (univ.erase i).card = 6 := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,seven]
  rw [← this]
  exact ((card_le_card (meets_all hs meet i)).trans card_image_le).trans_eq (by simp)

namespace Tight
variable {W : List Word} (h : Tight W)
include h

/-- The country across a side. -/
def nb (f : Slice W) : Fin W.length := (mate h.closed f).1

lemma covers (i : Fin W.length) : univ.erase i ⊆ univ.image fun k => h.nb ⟨i,k⟩ := meets_all h.closed h.meet i

lemma others_card (i : Fin W.length) : (univ.erase i).card = 6 := by
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,h.seven]

lemma six (i : Fin W.length) : 6 ≤ (W.get i).length := long h.closed h.seven h.meet i

lemma three (w : Word) (hw : w ∈ W) : 3 ≤ w.length := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hw
  exact (by norm_num : 3 ≤ 6).trans (h.six i)

lemma right_ne (x : Slice W) : right h.closed x ≠ x := fun e => by
  obtain ⟨b,hb⟩ := few_corners h.closed h.three x (.inl e)
  exact h.plain b hb
lemma left_ne (x : Slice W) : left h.closed x ≠ x := fun e => by
  obtain ⟨b,hb⟩ := few_corners h.closed h.three x (.inr (.inl e))
  exact h.plain b hb
lemma left_right (x : Slice W) : left h.closed x ≠ right h.closed x := fun e => by
  obtain ⟨b,hb⟩ := few_corners h.closed h.three x (.inr (.inr e))
  exact h.plain b hb

omit h in
/-- The corners at the junction where a side starts. -/
def corners (x : Slice W) : Finset (Slice W) := univ.filter fun g => nook W g = nook W x

lemma trio (x : Slice W) : ({x,left h.closed x,right h.closed x} : Finset (Slice W)) ⊆ corners x ∧
    ({x,left h.closed x,right h.closed x} : Finset (Slice W)).card = 3 := by
  refine ⟨fun g hg => ?_,card_eq_three.mpr ⟨_,_,_,(h.left_ne x).symm,(h.right_ne x).symm,h.left_right x,rfl⟩⟩
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · exact mem_filter.mpr ⟨mem_univ _,nook_left _ _⟩
  · exact mem_filter.mpr ⟨mem_univ _,nook_right _ _⟩

/-- All sides and corners are used up by the six neighbors and the groups of three. -/
theorem shape : (∀ i, (W.get i).length = 6) ∧ ∀ x : Slice W, (corners x).card = 3 := by
  have a : ∑ i : Fin W.length, (W.get i).length = (labels W).card*2 := by
    have : Fintype.card (Slice W) = ∑ i : Fin W.length, (W.get i).length := by
      rw [Fintype.card_sigma]; simp
    rw [← this,← card_univ,card_eq_sum_card_image (fun f => (letter W f).label)]
    refine sum_const_nat fun c hc => ?_
    obtain ⟨f,_,rfl⟩ := mem_image.mp hc
    exact (tally_sides _ W).trans (tally_two h.closed f)
  have nk : nooks W = univ.image (nook W) := by ext x; simp [nooks]
  have b : ∑ c ∈ nooks W, (univ.filter fun g => nook W g = c).card = (labels W).card*2 := by
    rw [← a,nk,← card_eq_sum_card_image,card_univ,Fintype.card_sigma]; simp
  have c : 7*6 ≤ ∑ i : Fin W.length, (W.get i).length := by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin W.length))) => h.six i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at this
    exact (congrArg (· * 6) h.seven).ge.trans this
  have d3 (v) (hv : v ∈ nooks W) : 3 ≤ (univ.filter fun g => nook W g = v).card := by
    rw [nk] at hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact (h.trio x).2.ge.trans (card_le_card (h.trio x).1)
  have d : (nooks W).card*3 ≤ ∑ c ∈ nooks W, (univ.filter fun g => nook W g = c).card := by
    have := sum_le_sum d3
    rwa [sum_const] at this
  have f : ((nooks W).card : ℤ) - (labels W).card + W.length = 0 := h.flat
  have sv := h.seven
  constructor
  · intro i
    have e := (sum_eq_sum_iff_of_le fun i (_ : i ∈ (univ : Finset (Fin W.length))) => h.six i).mp (by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; omega)
    exact (e i (mem_univ i)).symm
  · intro x
    have e := (sum_eq_sum_iff_of_le d3).mp (by rw [sum_const,smul_eq_mul]; omega)
    exact (e (nook W x) (by rw [nk]; exact mem_image_of_mem _ (mem_univ x))).symm

lemma thrice {x g : Slice W} (e : nook W g = nook W x) : g = x ∨ g = left h.closed x ∨ g = right h.closed x := by
  have := eq_of_subset_of_card_le (h.trio x).1 (by rw [h.shape.2,(h.trio x).2])
  have m : g ∈ corners x := mem_filter.mpr ⟨mem_univ _,e⟩
  rw [← this] at m
  simpa using m

lemma exactly (i : Fin W.length) : univ.image (fun k => h.nb ⟨i,k⟩) = univ.erase i :=
  (eq_of_subset_of_card_le (h.covers i) (by
    rw [h.others_card]; exact card_image_le.trans_eq ((card_univ.trans (Fintype.card_fin _)).trans (h.shape.1 i)))).symm

lemma nb_ne (f : Slice W) : h.nb f ≠ f.1 :=
  (mem_erase.mp ((h.exactly f.1).le (mem_image_of_mem _ (mem_univ f.2)))).1

lemma nb_inj (i : Fin W.length) : Injective fun k => h.nb ⟨i,k⟩ := by
  have k : (univ.image fun k => h.nb ⟨i,k⟩).card = (univ : Finset (Fin (W.get i).length)).card := by
    rw [h.exactly,h.others_card]; exact ((card_univ.trans (Fintype.card_fin _)).trans (h.shape.1 i)).symm
  exact fun a b e => card_image_iff.mp k (mem_univ a) (mem_univ b) e

lemma right_in (x : Slice W) : (right h.closed x).1 = h.nb x := by unfold right; split_ifs <;> rfl
lemma left_in (x : Slice W) : (left h.closed x).1 = h.nb (before x) := by unfold left; split_ifs <;> rfl

/-- At the corner between two sides the other two countries also meet. -/
theorem corner (f : Slice W) :
    ((letter W (mate h.closed (follow W f))).along ≠ (letter W (follow W f)).along ∧
      h.nb (follow W (mate h.closed (follow W f))) = h.nb f) ∨
    ((letter W (mate h.closed (follow W f))).along = (letter W (follow W f)).along ∧
      h.nb (before (mate h.closed (follow W f))) = h.nb f) := by
  have l : (left h.closed (follow W f)).1 = h.nb f := by rw [h.left_in,before_follow]
  generalize follow W f = x at l ⊢
  by_cases s : (letter W (mate h.closed x)).along = (letter W x).along
  · refine .inr ⟨s,?_⟩
    have y : right h.closed x = mate h.closed x := if_pos s
    have r : right h.closed (right h.closed x) = x := by
      rw [y]; unfold right; rw [mate_mate,if_pos s.symm]
    have k := h.thrice ((nook_left h.closed (right h.closed x)).trans (nook_right h.closed x))
    have a : left h.closed (right h.closed x) = left h.closed x :=
      (k.resolve_left fun e => h.left_right _ (e.trans r.symm)).resolve_right (h.left_ne _)
    rw [← l,← a,h.left_in,y]
  · refine .inl ⟨s,?_⟩
    have y : right h.closed x = follow W (mate h.closed x) := if_neg s
    have r : left h.closed (right h.closed x) = x := by
      rw [y]; unfold left; rw [before_follow,mate_mate,if_neg fun e => s e.symm]
    have k := h.thrice ((nook_right h.closed (right h.closed x)).trans (nook_right h.closed x))
    have a : right h.closed (right h.closed x) = left h.closed x :=
      (k.resolve_left fun e => h.left_right _ (r.trans e.symm)).resolve_right (h.right_ne _)
    rw [← l,← a,h.right_in,y]

/-- The seven countries can be turned over so that every border is read in opposite directions. -/
theorem senses : ∃ ε : Fin W.length → Bool, ∀ f : Slice W,
    (letter W (mate h.closed f)).along ≠ (letter W f).along ↔ ε f.1 = ε (h.nb f) := by
  have L := h.shape.1
  let cell (i : Fin W.length) (k : Fin 6) : Slice W := ⟨i,Fin.cast (L i).symm k⟩
  have onto (f : Slice W) : ∃ k, cell f.1 k = f := ⟨Fin.cast (L f.1) f.2,rfl⟩
  have step (i k) : follow W (cell i k) = cell i (k+1) := by
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    change (k.val+1) % (W.get i).length = (k+1 : Fin 6).val
    rw [L,Fin.val_add]; rfl
  have cinj (i) : Injective fun k => h.nb (cell i k) := (h.nb_inj i).comp (Fin.cast_injective _)
  let i0 : Fin W.length := ⟨0,by rw [h.seven]; norm_num⟩
  let σ0 : Fin 7 → Fin W.length := Fin.cons i0 fun k => h.nb (cell i0 k)
  have σi : Injective σ0 := Fin.cons_injective_iff.mpr ⟨fun ⟨k,e⟩ => h.nb_ne _ e,cinj i0⟩
  let σ : Fin 7 ≃ Fin W.length := Equiv.ofBijective σ0
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨σi,by simp [h.seven]⟩)
  let c (i : Fin 7) (k : Fin 6) : Fin 7 := σ.symm (h.nb (cell (σ i) k))
  let s (i l : Fin 7) : Bool := decide (∃ f : Slice W, f.1 = σ i ∧ h.nb f = σ l ∧
    (letter W (mate h.closed f)).along ≠ (letter W f).along)
  have one {f g : Slice W} (e : f.1 = g.1) (e' : h.nb f = h.nb g) : f = g := by
    obtain ⟨i,a⟩ := f
    obtain ⟨j,b⟩ := g
    change i = j at e
    subst e
    exact congrArg _ (h.nb_inj i e')
  have sv (i k) : s i (c i k) = decide ((letter W (mate h.closed (cell (σ i) k))).along ≠ (letter W (cell (σ i) k)).along) := by
    refine decide_eq_decide.mpr ⟨fun ⟨f,a,b,d⟩ => ?_,fun d => ⟨_,rfl,(σ.apply_symm_apply _).symm,d⟩⟩
    rw [σ.apply_symm_apply] at b
    rwa [one (f := f) (g := cell (σ i) k) a b] at d
  have cm (i k) : σ (c i k) = (mate h.closed (cell (σ i) k)).1 := σ.apply_symm_apply _
  obtain ⟨ε,hε⟩ := turn_together c (fun i => σ.symm.injective.comp (cinj _))
    (fun i k e => h.nb_ne (cell (σ i) k) (by
      have := congrArg σ e
      rwa [cm] at this)) s (fun k => σ.symm_apply_eq.mpr rfl) (fun i k => by
      have q := h.corner (cell (σ i) k)
      rw [step] at q
      have at' : ∃ m, cell (σ (c i (k+1))) m = mate h.closed (cell (σ i) (k+1)) := by
        rw [cm]; exact onto _
      obtain ⟨m,hm⟩ := at'
      have back' : h.nb (mate h.closed (cell (σ i) (k+1))) = σ i := by
        change (mate h.closed (mate h.closed _)).1 = _
        rw [mate_mate]
      rw [← hm] at q back'
      rw [sv]
      rcases q with ⟨a,b⟩ | ⟨a,b⟩
      · refine .inl ⟨decide_eq_true (by rw [← hm]; exact a),m,?_,?_⟩
        · exact σ.symm_apply_eq.mpr back'
        · rw [step] at b
          exact congrArg σ.symm b
      · refine .inr ⟨decide_eq_false (by rw [← hm]; exact not_not.mpr a),m-1,?_,?_⟩
        · have : before (cell (σ (c i (k+1))) m) = cell (σ (c i (k+1))) (m-1) :=
            follow_inj (by rw [follow_before,step,sub_add_cancel])
          rw [this] at b
          exact congrArg σ.symm b
        · rw [sub_add_cancel]
          exact σ.symm_apply_eq.mpr back')
  refine ⟨fun i => ε (σ.symm i),fun f => ?_⟩
  obtain ⟨i,hi⟩ := σ.surjective f.1
  obtain ⟨k,hk⟩ := onto f
  rw [← hi] at hk
  have a := hε i (c i k) fun e => h.nb_ne f (by
    have := congrArg σ e
    rw [cm,hk] at this
    exact this.symm.trans hi)
  rw [sv,hk] at a
  have b : c i k = σ.symm (h.nb f) := by rw [← hk]
  rw [b] at a
  change _ ↔ ε (σ.symm f.1) = _
  rw [← hi,σ.symm_apply_apply]
  have := congrArg (· = true) a
  simpa using this

end Tight
end

end Kinsey.TopologyOfSurfaces.Chapter05.Seven
