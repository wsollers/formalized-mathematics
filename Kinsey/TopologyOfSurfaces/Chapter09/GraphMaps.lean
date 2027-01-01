import Kinsey.TopologyOfSurfaces.Chapter01.Strokes
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps
open Chapter01 Chapter01.Drawing Chapter01.Drawing.Point Set Topology Filter
open scoped unitInterval ContinuousMap
open unitInterval (sigmoid)
noncomputable section

variable {G : Drawing} {Y : Type*} [TopologicalSpace Y]

/-- A map of a drawing is given by the images of the nodes and a path for each stroke. -/
def draw (n : Fin G.vertices → Y) (p : ∀ k, Path (n (G.attach (k,false))) (n (G.attach (k,true)))) :
    C(G.Point,Y) where
  toFun
    | node v => n v
    | edge k t => p k (sigmoid t)
  continuous_toFun := continuous_def.mpr fun U hU => by
    change G.OpenDrawing _
    refine ⟨fun k => hU.preimage ((p k).continuous.comp unitInterval.continuous_sigmoid),?_⟩
    rintro ⟨k,(_|_)⟩ hi
    · have h : ∀ᶠ t in atBot, p k (sigmoid t) ∈ U :=
        ((p k).continuous.tendsto' 0 _ (p k).source |>.comp
          unitInterval.tendsto_sigmoid_atBot).eventually (hU.mem_nhds hi)
      obtain ⟨r,hr⟩ := eventually_atBot.mp h
      refine ⟨max 1 (-r),lt_max_of_lt_left one_pos,?_⟩
      change Iio (-max 1 (-r)) ⊆ _
      intro t ht
      exact hr t (by have := le_max_right 1 (-r); have := mem_Iio.mp ht; linarith)
    · have h : ∀ᶠ t in atTop, p k (sigmoid t) ∈ U :=
        ((p k).continuous.tendsto' 1 _ (p k).target |>.comp
          unitInterval.tendsto_sigmoid_atTop).eventually (hU.mem_nhds hi)
      obtain ⟨r,hr⟩ := eventually_atTop.mp h
      refine ⟨max 1 r,lt_max_of_lt_left one_pos,?_⟩
      change Ioi (max 1 r) ⊆ _
      intro t ht
      exact hr t ((le_max_right 1 r).trans (mem_Ioi.mp ht).le)

open Classical in
/-- A stroke together with its two ends. -/
def strokeFun (k : Fin G.strokes) (t : I) : G.Point :=
  if t = 0 then node (G.attach (k,false)) else if t = 1 then node (G.attach (k,true))
  else edge k (Function.invFun sigmoid t)

lemma stroke_inner (k : Fin G.strokes) (s : ℝ) : strokeFun k (sigmoid s) = edge k s := by
  rw [strokeFun,if_neg (unitInterval.sigmoid_pos s).ne',if_neg (unitInterval.sigmoid_lt_one s).ne,
    Function.leftInverse_invFun unitInterval.sigmoid_injective]

lemma inner (t : I) : t = 0 ∨ t = 1 ∨ ∃ s, sigmoid s = t := by
  rcases eq_or_ne t 0 with h | h
  · exact .inl h
  rcases eq_or_ne t 1 with k | k
  · exact .inr (.inl k)
  · have : t ∈ range sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact ⟨lt_of_le_of_ne unitInterval.nonneg' h.symm,lt_of_le_of_ne unitInterval.le_one' k⟩
    exact .inr (.inr this)

lemma stroke_cont (k : Fin G.strokes) : Continuous (strokeFun k) := by
  have emb : IsOpenEmbedding sigmoid := ⟨isEmbedding_sigmoid,by
    rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  have shift {t : I} {s : ℝ} (h : sigmoid s = t) (U : Set G.Point) :
      strokeFun k t ∈ U ↔ edge k s ∈ U := by rw [← h,stroke_inner]
  rw [continuous_iff_continuousAt]
  intro t
  rcases inner t with rfl | rfl | ⟨s,rfl⟩
  · intro U hU
    obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp hU
    change G.OpenDrawing V at oV
    have e : strokeFun k 0 = node (G.attach (k,false)) := if_pos rfl
    rw [e] at mV
    obtain ⟨r,-,hr⟩ := oV.2 (k,false) mV
    change Iio (-r) ⊆ _ at hr
    rw [mem_map]
    filter_upwards [Iio_mem_nhds (unitInterval.sigmoid_pos (-r))] with x hx
    apply hV
    rcases inner x with rfl | rfl | ⟨u,rfl⟩
    · rw [e]; exact mV
    · exact absurd hx (not_lt.mpr unitInterval.le_one')
    · exact (shift rfl V).mpr (hr (unitInterval.sigmoid_lt_iff.mp hx))
  · intro U hU
    obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp hU
    change G.OpenDrawing V at oV
    have e : strokeFun k 1 = node (G.attach (k,true)) := by
      rw [strokeFun,if_neg one_ne_zero,if_pos rfl]
    rw [e] at mV
    obtain ⟨r,-,hr⟩ := oV.2 (k,true) mV
    change Ioi r ⊆ _ at hr
    rw [mem_map]
    filter_upwards [Ioi_mem_nhds (unitInterval.sigmoid_lt_one r)] with x hx
    apply hV
    rcases inner x with rfl | rfl | ⟨u,rfl⟩
    · exact absurd hx (not_lt.mpr unitInterval.nonneg')
    · rw [e]; exact mV
    · exact (shift rfl V).mpr (hr (unitInterval.sigmoid_lt_iff.mp hx))
  · rw [emb.continuousAt_iff.symm]
    have : strokeFun k ∘ sigmoid = edge k := funext (stroke_inner k)
    rw [this]
    exact (edge_continuous k).continuousAt

def stroke (k : Fin G.strokes) : Path (node (G := G) (G.attach (k,false))) (node (G.attach (k,true))) where
  toFun := strokeFun k
  continuous_toFun := stroke_cont k
  source' := if_pos rfl
  target' := by rw [strokeFun,if_neg one_ne_zero,if_pos rfl]

lemma draw_stroke (n : Fin G.vertices → Y)
    (p : ∀ k, Path (n (G.attach (k,false))) (n (G.attach (k,true)))) (k : Fin G.strokes) :
    (stroke k).map (draw n p).continuous = p k := by
  ext t
  change draw n p (strokeFun k t) = p k t
  rcases inner t with rfl | rfl | ⟨s,rfl⟩
  · rw [show strokeFun k 0 = _ from (stroke k).source,(p k).source]; rfl
  · rw [show strokeFun k 1 = _ from (stroke k).target,(p k).target]; rfl
  · rw [stroke_inner]; rfl

lemma same {Z : Type*} {f g : G.Point → Z} (hn : ∀ v, f (node v) = g (node v))
    (hs : ∀ k t, f (stroke k t) = g (stroke k t)) : f = g := by
  funext x
  cases x with
  | node v => exact hn v
  | edge k s =>
    have := hs k (sigmoid s)
    rwa [show stroke k (sigmoid s) = edge k s from stroke_inner k s] at this

/-- Squares with matching sides over all strokes give a homotopy. -/
lemma squares {f g : C(G.Point,Y)} (l : ∀ v, Path (f (node v)) (g (node v)))
    (S : Fin G.strokes → C(I × I,Y)) (low : ∀ k t, S k (0,t) = f (stroke k t))
    (high : ∀ k t, S k (1,t) = g (stroke k t))
    (left : ∀ k s, S k (s,0) = l (G.attach (k,false)) s)
    (right : ∀ k s, S k (s,1) = l (G.attach (k,true)) s) : f.Homotopic g := by
  let K : C(G.Point,C(I,Y)) := draw (fun v => (l v).toContinuousMap) fun k =>
    { toContinuousMap := ((S k).comp ContinuousMap.prodSwap).curry
      source' := by ext s; exact left k s
      target' := by ext s; exact right k s }
  have hK (k t s) : K (stroke k t) s = S k (s,t) := by
    have := congrArg (fun p => p t) (draw_stroke (G := G) (fun v => (l v).toContinuousMap) (fun k =>
      { toContinuousMap := ((S k).comp ContinuousMap.prodSwap).curry
        source' := by ext s; exact left k s
        target' := by ext s; exact right k s }) k)
    exact congrArg (fun p : C(I,Y) => p s) this
  refine ⟨⟨K.uncurry.comp ContinuousMap.prodSwap,?_,?_⟩⟩
  · refine congrFun (same (fun v => (l v).source) fun k t => ?_)
    exact (hK k t 0).trans (low k t)
  · refine congrFun (same (fun v => (l v).target) fun k t => ?_)
    exact (hK k t 1).trans (high k t)

/-- Move the nodes along `l` and carry every stroke along. -/
lemma carried (f : C(G.Point,Y)) {n : Fin G.vertices → Y} (l : ∀ v, Path (f (node v)) (n v)) :
    f.Homotopic (draw n fun k => ((l _).symm.trans ((stroke k).map f.continuous)).trans (l _)) := by
  let P (k) := ((l _).symm.trans ((stroke k).map f.continuous)).trans (l (G.attach (k,true)))
  let φ : C(I × I,I) := ⟨fun x => ⟨(1-x.1)/4+((1+x.1)/2-(1-x.1)/4)*x.2,by
    have a := x.1.2; have b := x.2.2
    have c : 0 ≤ (1+(x.1:ℝ))/2-(1-x.1)/4 := by linarith [a.1]
    constructor
    · have := mul_nonneg c b.1; linarith [a.2]
    · have := mul_le_mul_of_nonneg_left b.2 c; linarith [a.2]⟩,by fun_prop⟩
  refine squares (g := draw n P) l (fun k => (P k).toContinuousMap.comp φ) ?_ ?_ ?_ ?_
  · intro k t
    change P k (φ (0,t)) = _
    have e : ((φ (0,t) : I) : ℝ) = 1/4+t/4 := by simp [φ]; ring
    have ht := t.2
    rw [Path.trans_apply,dif_pos (by rw [e]; linarith [ht.2]),Path.trans_apply]
    split_ifs with h
    · have z : t = 0 := Subtype.ext (le_antisymm (by
        have : 2*((φ (0,t) : I) : ℝ) ≤ 1/2 := h
        rw [e] at this; change (t:ℝ) ≤ 0; linarith) ht.1)
      subst z
      rw [(stroke k).source]
      convert (l (G.attach (k,false))).symm.target
      change 2*(2*((φ (0,0) : I) : ℝ)) = 1
      rw [e]; norm_num
    · change f (stroke k _) = _
      congr 2
      refine Subtype.ext ?_
      change 2*(2*((φ (0,t) : I) : ℝ))-1 = t
      rw [e]; ring
  · intro k t
    change P k (φ (1,t)) = _
    have e : φ (1,t) = t := Subtype.ext (by simp [φ])
    rw [e]
    exact (congrArg (fun p => p t) (draw_stroke n P k)).symm
  · intro k s
    change P k (φ (s,0)) = _
    have e : ((φ (s,0) : I) : ℝ) = (1-s)/4 := by simp [φ]
    have hs := s.2
    rw [Path.trans_apply,dif_pos (by rw [e]; linarith [hs.1]),Path.trans_apply,dif_pos (by
      change 2*((φ (s,0) : I) : ℝ) ≤ 1/2
      rw [e]; linarith [hs.1])]
    refine congrArg (l (G.attach (k,false))) (Subtype.ext ?_)
    change 1-2*(2*((φ (s,0) : I) : ℝ)) = s
    rw [e]; ring
  · intro k s
    change P k (φ (s,1)) = _
    have e : ((φ (s,1) : I) : ℝ) = (1+s)/2 := by simp [φ]
    have hs := s.2
    rw [Path.trans_apply]
    split_ifs with h
    · have z : s = 0 := Subtype.ext (le_antisymm (by
        rw [e] at h; change (s:ℝ) ≤ 0; linarith) hs.1)
      subst z
      refine Eq.trans ?_ (l _).source.symm
      refine Eq.trans ?_ ((l (G.attach (k,false))).symm.trans ((stroke k).map f.continuous)).target
      refine congrArg _ (Subtype.ext ?_)
      change 2*((φ (0,1) : I) : ℝ) = 1
      rw [e]; norm_num
    · congr 1
      refine Subtype.ext ?_
      change 2*((φ (s,1) : I) : ℝ)-1 = s
      rw [e]; ring

open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

/-- Maps of a drawing are homotopic when the strokes agree in the fundamental groupoid
after moving the nodes. -/
theorem homotopic {f g : C(G.Point,Y)} (l : ∀ v, Path (f (node v)) (g (node v)))
    (h : ∀ k, (((stroke k).map f.continuous).trans (l _)).Homotopic
      ((l _).trans ((stroke k).map g.continuous))) : f.Homotopic g := by
  refine (carried f l).trans ?_
  have rel (k) : (((l _).symm.trans ((stroke k).map f.continuous)).trans (l _)).Homotopic
      ((stroke k).map g.continuous) := by
    rw [← Path.Homotopic.Quotient.eq]
    have := Path.Homotopic.Quotient.eq.mpr (h k)
    simp only [Path.Homotopic.Quotient.mk_trans] at this ⊢
    rw [Path.Homotopic.Quotient.trans_assoc,this,← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  let K := fun k => Nonempty.some (rel k)
  refine squares (fun v => Path.refl _) (fun k => (K k).toContinuousMap) ?_ ?_ ?_ ?_
  · intro k t
    refine ((K k).apply_zero t).trans ?_
    exact (congrArg (fun p => p t) (draw_stroke (fun v => g (node v)) (fun k =>
      ((l _).symm.trans ((stroke k).map f.continuous)).trans (l _)) k)).symm
  · exact fun k t => (K k).apply_one t
  · intro k s; exact ((K k).source s)
  · intro k s; exact ((K k).target s)

end
end Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps
