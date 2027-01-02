import Kinsey.TopologyOfSurfaces.Chapter11.IndexDiscs

/-! The sign by which one embedded ball lies in another. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07.Signs
open Chapter02 Chapter10 Chapter11 Chapter11.Counting Chapter11.Octahedra Metric Set Function
open scoped Topology
noncomputable section

variable {m : ℕ}

private lemma zero_small : ‖(0 : Space m)‖ < 1 := by rw [norm_zero]; exact one_pos

lemma centre : (clip (0 : Space m)).val = 0 := clip_small zero_small.le

lemma inner_small {h : Ball m → Ball m} (ch : Continuous h) (ih : Injective h) {z : Ball m}
    (hz : ‖z.val‖ < 1) : ‖(h z).val‖ < 1 := by
  have near := covers_near (continuous_subtype_val.comp ch) (Subtype.val_injective.comp ih) hz
  have a : closedBall (0 : Space m) 1 ∈ 𝓝 (h z).val :=
    Filter.mem_of_superset near (by rintro _ ⟨z,rfl⟩; exact (h z).2)
  have b := mem_interior_iff_mem_nhds.mpr a
  rwa [interior_closedBall _ one_ne_zero,mem_ball_zero_iff] at b

/-- The sign of a composition is the product of the signs. -/
theorem turn_comp {g : Ball m → Space m} (cg : Continuous g) (ig : Injective g)
    {h : Ball m → Ball m} (ch : Continuous h) (ih : Injective h) :
    turn (fun z => g (h z)) = turn g * turn (fun z => (h z).val) := by
  let p := h (clip 0)
  have small : ‖p.val‖ < 1 := inner_small ch ih (by rw [centre]; exact zero_small)
  have cp : clip p.val = p := Subtype.ext (clip_small small.le)
  let w (y : Space m) := g (clip y) - g p
  have cw : Continuous w := (cg.comp clip_cont).sub continuous_const
  have wz (y) (e : w y = 0) : y = p.val :=
    clip_mid small (congrArg Subtype.val (ig (sub_eq_zero.mp e)))
  have k := index_through (h := fun z => (h z).val) (continuous_subtype_val.comp ch)
    (Subtype.val_injective.comp ih) cw (z := 0) zero_small one_pos (fun z _ e => wz z e)
  have one : turn g = index w p.val := by
    rw [← round_only cw small wz,round_disc,← turn_at cg ig small]
    refine congrArg spin (funext fun x => ?_)
    change _ = g (clip x.val) - g p
    rw [clip_rim,cp]
  have two : turn (fun z => g (h z)) = index (fun y => w (h (clip y)).val) 0 := by
    have cu : Continuous fun y => w (h (clip y)).val :=
      cw.comp (continuous_subtype_val.comp (ch.comp clip_cont))
    rw [← round_only cu zero_small fun z e => ?_,round_disc]
    · refine congrArg spin (funext fun x => ?_)
      change _ = g (clip (h (clip x.val)).val) - g p
      rw [clip_rim,show clip (h (includeSkin x)).val = h (includeSkin x) from clip_fixed _]
    · exact clip_mid zero_small ((congrArg Subtype.val (ih (Subtype.ext (wz _ e)))).trans centre)
  rw [two,one]
  exact k

/-- The reflection of the ball in the first coordinate. -/
def flip (z : Ball m) : Ball m :=
  ⟨WithLp.toLp 2 fun i => if i = 0 then -z.val i else z.val i,by
    have h := mem_closedBall_zero_iff.mp z.2
    refine mem_closedBall_zero_iff.mpr (le_of_eq_of_le ?_ h)
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by by_cases e : i = 0 <;> simp [e]⟩

lemma flip_cont : Continuous (flip (m := m)) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  by_cases h : i = 0 <;> simp only [h,if_true,if_false] <;> fun_prop

lemma flip_flip (z : Ball m) : flip (flip z) = z := by
  apply Subtype.ext; ext i
  by_cases h : i = 0 <;> simp [flip,h]

lemma flip_inj : Injective (flip (m := m)) := LeftInverse.injective flip_flip

lemma turn_flip : turn (fun z : Ball m => (flip z).val) = -1 := by
  have two : twist (mirror (m := m)) = -1 :=
    theorem_11_4 (octahedron (m+1)) (topCount m).symm 0
  have k := spin_comp (m := m) (u := fun x => x.val) continuous_subtype_val sphere_ne
    ⟨mirror,mirror.continuous⟩
  rw [spin_id,one_mul] at k
  refine Eq.trans (congrArg spin (funext fun x => ?_)) (k.trans two)
  ext i
  have c : (clip (0 : Space m)).val i = 0 := by rw [centre]; rfl
  by_cases h : i = 0
  · subst h; simp [flip,Chapter11.mirror,reflect,changeSigns,includeSkin,c]
  · simp [flip,Chapter11.mirror,reflect,changeSigns,includeSkin,h,c]

/-- A shrunken and shifted ball has the sign of the ball. -/
lemma turn_shift (w : Space m) {r : ℝ} (hr : 0 < r) :
    turn (fun z : Ball m => w + r • z.val) = 1 := by
  refine Eq.trans (congrArg spin (funext fun x => ?_))
    ((spin_scale (m := m) continuous_subtype_val sphere_ne continuous_const fun _ => hr).trans spin_id)
  change w + r • x.val - (w + r • (clip (0 : Space m)).val) = r • x.val
  rw [centre,smul_zero,add_zero,add_sub_cancel_left]

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The sign of `h` read in the ball `k`. -/
def side (k h : Ball m → X) : ℤˣ :=
  if ∃ g : Ball m → Ball m, Continuous g ∧ Injective g ∧ (∀ z, h z = k (g z)) ∧
    turn (fun z => (g z).val) = 1 then 1 else -1

omit [TopologicalSpace X] in
lemma side_eq {k h : Ball m → X} (ik : Injective k) {g : Ball m → Ball m} (cg : Continuous g)
    (ig : Injective g) (e : ∀ z, h z = k (g z)) :
    ((side k h : ℤˣ) : ℤ) = turn fun z => (g z).val := by
  unfold side
  split_ifs with H
  · obtain ⟨f,_,_,ef,tf⟩ := H
    rw [← show f = g from funext fun z => ik ((ef z).symm.trans (e z)),tf]; rfl
  · rcases turn_sign (continuous_subtype_val.comp cg) (Subtype.val_injective.comp ig) with a | a
    · exact (H ⟨g,cg,ig,e,a⟩).elim
    · exact (Units.val_neg _).trans a.symm

lemma factor [T2Space X] {k h : Ball m → X} (ck : Continuous k) (ik : Injective k)
    (ch : Continuous h) (ih : Injective h) (sub : range h ⊆ range k) :
    ∃ g : Ball m → Ball m, Continuous g ∧ Injective g ∧ ∀ z, h z = k (g z) := by
  choose g hg using fun z => sub (mem_range_self z)
  refine ⟨g,(ck.isClosedEmbedding ik).isInducing.continuous_iff.mpr
    (ch.congr fun z => (hg z).symm),fun a b e => ih ?_,fun z => (hg z).symm⟩
  rw [← hg a,← hg b,e]

lemma side_comp [T2Space X] {k h j : Ball m → X} (ck : Continuous k) (ik : Injective k)
    (ch : Continuous h) (ih : Injective h) (cj : Continuous j) (ij : Injective j)
    (hk : range h ⊆ range k) (jh : range j ⊆ range h) : side k h * side h j = side k j := by
  obtain ⟨f,cf,jf,ef⟩ := factor ck ik ch ih hk
  obtain ⟨g,cg,jg,eg⟩ := factor ch ih cj ij jh
  apply Units.ext
  rw [Units.val_mul,side_eq ik cf jf ef,side_eq ih cg jg eg,
    side_eq ik (cf.comp cg) (jf.comp jg) fun z => (eg z).trans (ef _)]
  exact (turn_comp (continuous_subtype_val.comp cf) (Subtype.val_injective.comp jf) cg jg).symm

lemma side_flip [T2Space X] {k h : Ball m → X} (ck : Continuous k) (ik : Injective k)
    (ch : Continuous h) (ih : Injective h) (hk : range h ⊆ range k) :
    side (k ∘ flip) h = -side k h := by
  obtain ⟨f,cf,jf,ef⟩ := factor ck ik ch ih hk
  apply Units.ext
  rw [Units.val_neg,side_eq ik cf jf ef,side_eq (ik.comp flip_inj) (flip_cont.comp cf)
    (flip_inj.comp jf) fun z => by simp only [comp_apply,flip_flip,ef]]
  refine (turn_comp (continuous_subtype_val.comp flip_cont)
    (Subtype.val_injective.comp flip_inj) cf jf).trans ?_
  rw [show turn (Subtype.val ∘ flip (m := m)) = -1 from turn_flip,neg_one_mul]

end
end Kinsey.TopologyOfSurfaces.Chapter07.Signs
