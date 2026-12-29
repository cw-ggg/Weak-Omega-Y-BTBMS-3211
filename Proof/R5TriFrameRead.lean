import R5TriFrameClose

namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
open scoped Classical
noncomputable section
variable {K x y z d n i j m p q v c Q P h : ℕ} {F : Frame} {X Y : Diagram} {M : Marks}
variable {s t : Row} {r C U : Line}

theorem line_source (p : IBLP.Path IBLP.D X) (l : 0 < v) (u : v ≤ X.length) :
    Source (line X v) v :=
  let a := sound030.ofPath p
  ⟨a.rows v l u,(a.indexed v l u).window,(Shift.clean p v l u).1⟩

theorem Fan.three_eq (a : Fan X q p v d c) (path : IBLP.Path IBLP.D X)
    (l : 0 < v) (u : v ≤ X.length) : line X v = three q p v := by
  refine Shift.line_ext a.period a.pts ((line_source path l u).nostar ?_)
  rw [Line.count,a.pts,a.period]
  exact le_rfl

theorem Fan.quad_eq (a : Fan X q p v d c) (path : IBLP.Path IBLP.D X)
    (l : 0 < i) (b : i < d) (u : v+i ≤ X.length) : line X (v+i) = quad q p v (v+i) := by
  obtain ⟨f,g⟩ := a.siblings i l b
  refine Shift.line_ext g f ((line_source path (by omega) u).nostar ?_)
  rw [Line.count,f,g]
  exact le_rfl

structure Control (X : Diagram) (r : Line) (h q p v Q P : ℕ) : Prop where
  pivot : r.pivot = v
  low : h ≤ r.minPt
  left : Shift.move X r q = Q
  right : Shift.move X r p = P

theorem Control.step {a b e f : ℕ} (g : Control X C h q p v Q P)
    (w : Rewind X C U) (r : Relay (line X v) a b e f q p)
    (l : f < h) : Control X U a b e f Q P := by
  rw [←g.pivot] at r
  have t := r.left.lt w.src.sh
  have u := r.right.lt w.src.sh
  have op := l.trans_le g.low
  refine ⟨by rw [w.pivot,r.pivot,move_low _ op],?_,?_,?_⟩
  · rw [w.min,move_low _ (lt_of_le_of_lt (w.src.sh.minimum.trans_eq r.pivot) op)]
    exact r.low
  · exact (w.out.active_point (w.forward r.left (by omega) (by omega))).trans g.left
  exact (w.out.active_point (w.forward r.right (by omega) op)).trans g.right

/-- Re-read along decreasing source columns, through an arbitrary number
of remote rows. Only the old prefix X is used to look up the next row. -/
theorem resolve {S : ℕ → Prop} {head q p v cap : ℕ → ℕ}
    (ok : OK X r)
    (data : ∀ x, S x → 0 < v x ∧ v x ≤ X.length ∧
      (Fan (X++[r]) (q x) (p x) (v x) d (cap x) ∨
        ∃ z, S z ∧ z < x ∧ v z < head x ∧
          Relay (line (X++[r]) (v x)) (head z) (q z) (p z) (v z) (q x) (p x)))
    {y : ℕ} (sy : S y) (seek : Seek X r C)
    (g : Control X C (head y) (q y) (p y) (v y) Q P) :
    ∃ x U, S x ∧ Seek X r U ∧ Control X U (head x) (q x) (p x) (v x) Q P ∧
      Fan (X++[r]) (q x) (p x) (v x) d (cap x) := by
  induction y using Nat.strong_induction_on generalizing C with
  | h y ih =>
    obtain ⟨pos,bnd,h⟩ := data _ sy
    rcases h with f|⟨z,hz,l,e,h⟩
    · exact ⟨_,_,sy,seek,g,f⟩
    rw [lineInitial (List.prefix_append _ _) bnd pos] at h
    obtain ⟨V,w⟩ := (ok.read seek.reads).rewind (show 0 < C.pivot by rw [g.pivot];exact pos)
    exact ih z l hz (seek.trans (.one w)) (g.step w h e)

theorem Control.triple (g : Control X C h q p v Q P) (a : OK X C) (l : 0 < v)
    (b : line X v = three q p v) : Seek X C (three Q P (X.length+1)) := by
  obtain ⟨U,w⟩ := a.rewind (show 0 < C.pivot by rw [g.pivot];exact l)
  have z := w.triple (by rw [g.pivot,b];rfl) (by rw [g.pivot,b])
  rw [g.pivot,b] at z
  change U = three (Shift.move X C q) (Shift.move X C p) _ at z
  rw [g.left,g.right] at z
  rw [←z]
  exact .one w

theorem Layout.readStar (a : Layout K F (X++[r]) M) (w : y < F.width)
    (h : Star F (X++[r]) M y) (e : M.starB y = X.length+1) :
    Seek X r (three (M.B y F.limit) (M.starA y) (X.length+1)) := by
  have ok : OK X r := a.path
  have top : line (X++[r]) (M.starB y) = r := by rw [e,last_new _ _ rfl]
  rcases h.extra with f|⟨x,l,u⟩
  · have eq := f.three_eq a.path (Nat.zero_lt_of_lt h.second.lt) h.second.bound
    rw [top,e] at eq
    rw [←eq]
    exact .refl _
  have b (z) (m : z < y) : 0 < M.starB z ∧ M.starB z ≤ X.length := by
    have g := (a.star (show z+1 < F.width by omega)).second.lt
    have j := (a.gap m w).1.trans ((a.below w (.inl rfl)).1.trans (h.first.lt.trans h.second.lt))
    omega
  rw [top] at u
  have ctrl : Control X r (M.B x 0) (M.B x F.limit) (M.starA x) (M.starB x)
      (M.B y F.limit) (M.starA y) :=
    ⟨u.pivot,u.low,ok.active_point u.left,ok.active_point u.right⟩
  have data (z) (m : z < y) : 0 < M.starB z ∧ M.starB z ≤ X.length ∧
      (Fan (X++[r]) (M.B z F.limit) (M.starA z) (M.starB z) 1 (M.starB z + 1) ∨
       ∃ k, k < y ∧ k < z ∧ M.starB k < M.B z 0 ∧
         Relay (line (X++[r]) (M.starB z)) (M.B k 0) (M.B k F.limit) (M.starA k)
           (M.starB k) (M.B z F.limit) (M.starA z)) := by
    refine ⟨(b z m).1,(b z m).2,?_⟩
    rcases (a.star (show z+1 < F.width by omega)).extra with f|⟨k,t,v⟩
    · exact .inl f
    exact .inr ⟨k,t.trans m,t,(a.gap t (m.trans w)).1,v⟩
  obtain ⟨z,U,m,s,g,f⟩ := resolve (S:=fun z => z < y) (head:=fun z => M.B z 0)
    (q:=fun z => M.B z F.limit) (p:=M.starA) (v:=M.starB) (cap:=fun z => M.starB z+1)
    (d:=1) ok data l (.refl _) ctrl
  obtain ⟨pos,bnd⟩ := b z m
  have j := f.three_eq a.path pos (bnd.trans (List.prefix_append X [r]).length_le)
  rw [lineInitial (List.prefix_append _ _) bnd pos] at j
  exact s.trans (g.triple (ok.read s.reads) pos j)

end
end R5TriFrame
