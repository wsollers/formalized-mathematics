import Kinsey.TopologyOfSurfaces.Chapter04.Reduction

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words

instance (d : ℕ) (w : Word) : Decidable (Free d w) := inferInstanceAs (Decidable (∀ m ∈ w, _))

/-- One recorded step of cutting, turning and regluing a list of polygons. -/
inductive Move
  | pick (j : ℕ)
  | roll (k : ℕ)
  | over
  | flip (a : ℕ)
  | name (a b : ℕ)
  | split (k d : ℕ)
  | join (a : ℕ)
  | zip (a : ℕ)
  | gather (a k : ℕ)
  | assemble (a b i j k : ℕ)
  | trade (a b c : ℕ)

/-- A move is carried out only when its side conditions hold. -/
def Move.act : Move → List Word → Option (List Word)
  | .pick j, W => (W[j]?).map fun w => w :: W.eraseIdx j
  | .roll k, w :: R => some ((w.drop k ++ w.take k) :: R)
  | .over, w :: R => some (back w :: R)
  | .flip a, W => some (W.map (List.map (paint (Equiv.refl ℕ) fun c => decide (c ≠ a))))
  | .name a b, W => some (W.map (List.map (paint (Equiv.swap a b) fun _ => true)))
  | .split k d, w :: R =>
      if w.take k ≠ [] ∧ w.drop k ≠ [] ∧ Free d w ∧ ∀ v ∈ R, Free d v then
        some ((w.take k ++ [Mark.mk d true]) :: (w.drop k ++ [Mark.mk d false]) :: R) else none
  | .join a, w :: v :: R =>
      if w = w.dropLast ++ [Mark.mk a true] ∧ v = v.dropLast ++ [Mark.mk a false] ∧
          w.dropLast ≠ [] ∧ v.dropLast ≠ [] ∧ Free a w.dropLast ∧ Free a v.dropLast ∧
          ∀ u ∈ R, Free a u then
        some ((w.dropLast ++ v.dropLast) :: R) else none
  | .zip a, w :: R =>
      let B := w.take (w.length - 2)
      if w = B ++ [Mark.mk a true,Mark.mk a false] ∧ B ≠ [] ∧ Free a B ∧ ∀ u ∈ R, Free a u then
        some (B :: R) else none
  | .gather a k, w :: R =>
      let U := w.take k
      let P := (w.drop (k+1)).dropLast
      if w = U ++ [Mark.mk a true] ++ P ++ [Mark.mk a true] ∧ Free a U ∧ Free a P ∧
          ∀ u ∈ R, Free a u then
        some ((back U ++ P ++ [Mark.mk a true,Mark.mk a true]) :: R) else none
  | .assemble a b i j k, w :: R =>
      let U := w.take i
      let X := (w.drop (i+1)).take j
      let Y := (w.drop (i+1+j+1)).take k
      let Z := (w.drop (i+1+j+1+k+1)).dropLast
      if a ≠ b ∧ w = U ++ [Mark.mk a true] ++ X ++ [Mark.mk b true] ++ Y ++ [Mark.mk a false] ++ Z ++
            [Mark.mk b false] ∧
          Free a U ∧ Free a X ∧ Free a Y ∧ Free a Z ∧ Free b U ∧ Free b X ∧ Free b Y ∧ Free b Z ∧
          (∀ u ∈ R, Free a u) ∧ ∀ u ∈ R, Free b u then
        some ((U ++ Z ++ Y ++ X ++
          [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]) :: R) else none
  | .trade a b c, w :: R =>
      let U := w.take (w.length - 6)
      if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ w = U ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,
            Mark.mk b false,Mark.mk c true,Mark.mk c true] ∧
          Free a U ∧ Free b U ∧ Free c U ∧
          (∀ u ∈ R, Free a u) ∧ (∀ u ∈ R, Free b u) ∧ ∀ u ∈ R, Free c u then
        some ((U ++ [Mark.mk b true,Mark.mk b true,Mark.mk a true,Mark.mk a true,
          Mark.mk c true,Mark.mk c true]) :: R) else none
  | _, _ => none

theorem Move.sound (m : Move) {W V : List Word} (h : m.act W = some V) : Same W V := by
  cases m with
  | pick j =>
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hw
    exact shuffle (List.getElem_cons_eraseIdx_perm hj).symm
  | flip a => cases h; exact Words.flip W
  | name a b => cases h; exact recolor _ _ _
  | roll k =>
    cases W with
    | nil => cases h
    | cons w R =>
      cases h
      simpa only [List.take_append_drop] using Words.roll (w.take k) (w.drop k) R
  | over =>
    cases W with
    | nil => cases h
    | cons w R => cases h; exact overturn w R
  | split k d =>
    cases W with
    | nil => cases h
    | cons w R =>
      simp only [act] at h
      split_ifs at h with c
      cases h
      obtain ⟨c1,c2,c3,c4⟩ := c
      rw [← List.take_append_drop k w,free_append] at c3
      simpa only [List.take_append_drop] using cut c1 c2 c3.1 c3.2 c4
  | join a =>
    rcases W with _ | ⟨w,_ | ⟨v,R⟩⟩
    · cases h
    · cases h
    · simp only [act] at h
      split_ifs at h with c
      cases h
      obtain ⟨c1,c2,c3,c4,c5,c6,c7⟩ := c
      have := (cut c3 c4 c5 c6 c7).symm
      rwa [← c1,← c2] at this
  | zip a =>
    cases W with
    | nil => cases h
    | cons w R =>
      simp only [act] at h
      split_ifs at h with c
      cases h
      obtain ⟨c1,c2,c3,c4⟩ := c
      have := Words.zip c2 c3 c4
      rwa [← c1] at this
  | gather a k =>
    cases W with
    | nil => cases h
    | cons w R =>
      simp only [act] at h
      split_ifs at h with c
      cases h
      obtain ⟨c1,c2,c3,c4⟩ := c
      have := Words.gather c2 c3 c4
      rwa [← c1] at this
  | assemble a b i j k =>
    cases W with
    | nil => cases h
    | cons w R =>
      simp only [act] at h
      split_ifs at h with c
      cases h
      obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11⟩ := c
      have := Words.assemble c0 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      rwa [← c1] at this
  | trade a b c =>
    cases W with
    | nil => cases h
    | cons w R =>
      simp only [act] at h
      split_ifs at h with c
      cases h
      obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := c
      have := Words.trade c0 c1 c2 c4 c5 c6 c7 c8 c9
      rwa [← c3] at this

def run : List Move → List Word → Option (List Word)
  | [], W => some W
  | m :: l, W => (m.act W).bind (run l)

/-- A complete record of moves that runs without failing certifies a homeomorphism. -/
theorem run_same (l : List Move) {W V : List Word} (h : run l W = some V) : Same W V := by
  induction l generalizing W with
  | nil => cases h; exact .refl _
  | cons m l ih =>
    obtain ⟨U,hU,h⟩ := Option.bind_eq_some_iff.mp h
    exact (m.sound hU).trans (ih h)

end Kinsey.TopologyOfSurfaces.Chapter04.Words
