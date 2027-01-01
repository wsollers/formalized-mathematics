import Kinsey.TopologyOfSurfaces.Chapter04.Joins
import Kinsey.TopologyOfSurfaces.Chapter04.Reduction
import Kinsey.TopologyOfSurfaces.Chapter04.NormalForms

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function

lemma Surface.pull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Surface Y) : Surface X := by
  letI : T2Space Y := h.1
  exact ⟨e.symm.t2Space,fun x => by
    simpa only [Homeomorph.symm_apply_apply] using
      round_push e.symm.isOpenEmbedding (h.2 (e x))⟩

namespace Words

/-- A block that may be released from between two opposing sides. -/
def Unwinds (v : Word) : Prop := ∀ (U : Word) (c : ℕ), Free c U → Free c v →
  (∀ m ∈ v, Free m.label U) →
  Same [U ++ ([Mark.mk c true] ++ (v ++ [Mark.mk c false]))] [U ++ v]

lemma handle_unwinds (i : ℕ) : Unwinds (handle i) := by
  intro U c cU cv vU
  exact unwind (by dsimp only; omega) (cv ⟨2*i,true⟩ (by simp [handle])) (cv ⟨2*i+1,true⟩ (by simp [handle]))
    (vU ⟨2*i,true⟩ (by simp [handle])) (vU ⟨2*i+1,true⟩ (by simp [handle])) cU
    (by simp) (by simp) (by simp)

lemma twin_unwinds (i : ℕ) : Unwinds [⟨i,true⟩,⟨i,true⟩] := by
  intro U c cU cv vU
  exact untwist (cv ⟨i,true⟩ (by simp)) (vU ⟨i,true⟩ (by simp)) cU (by simp) (by simp)

/-- Two slit polygons sharing the edge `k` fuse into one unslit polygon. -/
lemma fuse {w v : Word} {c d k : ℕ} (cw : Free c w) (cv : Free c v) (dw : Free d w)
    (dv : Free d v) (kw : Free k w) (kv : Free k v) (cd : c ≠ d) (ck : c ≠ k) (dk : d ≠ k)
    (wv : ∀ m ∈ v, Free m.label w) (hv : Unwinds v) :
    Same [w ++ [Mark.mk c true,Mark.mk k true,Mark.mk c false],
      v ++ [Mark.mk d true,Mark.mk k false,Mark.mk d false]] [w ++ v] := by
  have r1 := roll (w ++ [Mark.mk c true,Mark.mk k true]) [Mark.mk c false]
    [v ++ [Mark.mk d true,Mark.mk k false,Mark.mk d false]]
  have sw (a b : Word) : Same [a,b] [b,a] := shuffle (List.Perm.swap _ _ _)
  have r2 := roll (v ++ [Mark.mk d true,Mark.mk k false]) [Mark.mk d false]
    [[Mark.mk c false] ++ (w ++ [Mark.mk c true,Mark.mk k true])]
  have s := (cut (A := [Mark.mk c false] ++ (w ++ [Mark.mk c true]))
    (B := [Mark.mk d false] ++ (v ++ [Mark.mk d true])) (R := []) (d := k) (by simp) (by simp)
    (by simp [free_append,free_cons,free_nil,kw,ck]) (by simp [free_append,free_cons,free_nil,kv,dk])
    (by simp)).symm
  have r3 := roll [Mark.mk c false] (w ++ ([Mark.mk c true] ++ ([Mark.mk d false] ++
    (v ++ [Mark.mk d true])))) []
  have f4 := flip_top (a := d) (w := w ++ ([Mark.mk c true] ++ ([Mark.mk d false] ++
    (v ++ [Mark.mk d true]))) ++ [Mark.mk c false]) (R := [])
    (v := w ++ ([Mark.mk c true] ++ ([Mark.mk d true] ++ (v ++ [Mark.mk d false]))) ++
      [Mark.mk c false]) (by simp) (by
      simp only [List.map_append,flip_free dw,flip_free dv]
      simp [paint,cd])
  have r5 := roll (w ++ ([Mark.mk c true] ++ ([Mark.mk d true] ++ (v ++ [Mark.mk d false]))))
    [Mark.mk c false] []
  have u6 := hv ([Mark.mk c false] ++ (w ++ [Mark.mk c true])) d
    (by simp [free_append,free_cons,free_nil,dw,cd]) dv
    (fun m hm => by simp [free_append,free_cons,free_nil,wv m hm,(cv m hm).symm])
  have r7 := roll [Mark.mk c false] (w ++ ([Mark.mk c true] ++ v)) []
  have u8 := hv w c cw cv wv
  simp only [List.append_assoc,List.cons_append,List.nil_append] at *
  exact r1.trans ((sw _ _).trans (r2.trans ((sw _ _).trans (s.trans (r3.trans (f4.trans
    (r5.trans (u6.trans (r7.trans u8)))))))))

/-- Concatenating words sums the surfaces, when the second block releases enclosing pairs. -/
theorem add_word {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {w v : Word}
    (hw : w ≠ []) (hv : v ≠ []) (wv : ∀ m ∈ v, Free m.label w) (uv : Unwinds v)
    (e : Pasted [w] ≃ₜ X) (f : Pasted [v] ≃ₜ Y) (hX : Surface X) (hY : Surface Y) :
    Surface (Pasted [w ++ v]) ∧ ∃ p q, Nonempty (Pasted [w ++ v] ≃ₜ
      ConnectedSum hX hY p q (Homeomorph.inv Circle)) := by
  letI := hX.1
  letI := hY.1
  letI : CompactSpace X := e.compactSpace
  letI : CompactSpace Y := f.compactSpace
  obtain ⟨k,hk⟩ := fresh [w,v]
  obtain ⟨c,hc⟩ := fresh [w,v,[Mark.mk k true]]
  obtain ⟨d,hd⟩ := fresh [w,v,[Mark.mk k true],[Mark.mk c true]]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,free_single]
    at hk hc hd
  have h : Meets (collar e) (collar f) _ _ := glue_joined (collar e).edge_inj
    ((collar f).edge_inj.comp (Homeomorph.inv Circle).injective)
  have vw : ∀ m ∈ w, Free m.label v := fun m hm n hn e => wv n hn m hm e.symm
  obtain ⟨g⟩ := annex hw hv hc.1 hc.2.1 hd.1 hd.2.1 hk.1 hk.2 hd.2.2.2 hc.2.2.symm hd.2.2.1.symm
    vw e f h
  obtain ⟨s⟩ := fuse hc.1 hc.2.1 hd.1 hd.2.1 hk.1 hk.2 hd.2.2.2 hc.2.2.symm hd.2.2.1.symm wv uv
  exact ⟨Surface.pull (s.symm.trans g) (h.surface hX hY),_,_,⟨s.symm.trans g⟩⟩

/-- Recognizing a space as a polygon with its edges pasted. -/
theorem modelled {X : Type*} [TopologicalSpace X] [T2Space X] {w : Word}
    (f : C(Chapter01.Disc,X)) (hs : Surjective f)
    (compat : ∀ x y c t, Marks w x c t → Marks w y c t → f x = f y)
    (fib : ∀ x y, f x = f y → top w [] x = top w [] y) : Nonempty (Pasted [w] ≃ₜ X) := by
  let F : Pasted [w] → X := Quot.lift (fun p => f p.2) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨c,t,hx,hy⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact compat x y c t hx hy)
  have cF : Continuous F := continuous_quot_lift _ (f.continuous.comp continuous_snd)
  have inj : Injective F := by
    intro p q
    obtain ⟨a,x,rfl⟩ := tile_cover _ p
    obtain ⟨b,y,rfl⟩ := tile_cover _ q
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact fib x y
  have surj : Surjective F := fun z => by
    obtain ⟨x,rfl⟩ := hs z
    exact ⟨top w [] x,rfl⟩
  exact ⟨cF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,surj⟩)⟩

end Words
end Kinsey.TopologyOfSurfaces.Chapter04
