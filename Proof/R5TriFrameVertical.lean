import R5TriFrameLoad

namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
open scoped Classical
noncomputable section
variable {K x y z d n i j m p q u c : ℕ} {F : Frame} {X Y : Diagram} {M : Marks}
variable {s t : Row} {r C U : Line} {v : ℕ → ℕ}

theorem Layout.toLast (a : Layout K F X M) (w : y < F.width) :
    Under X (M.B y F.limit) (M.B (F.width-1) F.limit) := by
  rcases (show y ≤ F.width-1 by omega).eq_or_lt with rfl|l
  · exact .refl
  have g := a.star (show y+1 < F.width by omega)
  have h := a.gap l (show F.width-1 < F.width by omega)
  exact ((Under.one g.first).step g.second).trans (h.2.trans (a.below (by omega) (.inl rfl)).2)

theorem Layout.reachB (a : Layout K F (X++[r]) M) (w : y < F.width)
    (e : Site F y s) (tail : Tails F (X++[r]) M m v) :
    M.B y s ≤ X.length ∧ Under X (M.B y s) r.father := by
  have b : Under (X++[r]) (M.B y s) (M.B y F.limit) := by
    rcases e with f|rfl
    · exact (a.below w (.inr f)).2
    exact .refl
  have g := b.trans (a.toLast w)
  have t := g.le.trans_lt tail.terminal.1
  have ok : OK X r := a.path
  have f : Qedge (X++[r]) r.father (X++[r]).length := by
    rw [List.length_append,List.length_singleton]
    exact ⟨ok.form.left,by simp,by rw [last_new _ _ rfl]⟩
  have q := ((g.trans tail.terminal.2).pop f t).trim (List.prefix_append X [r])
    (Nat.le_of_lt_succ ok.form.left)
  exact ⟨q.le.trans (Nat.le_of_lt_succ ok.form.left),q⟩

structure ToA (F : Frame) (M : Marks) (X : Diagram) (C : Line) (y u : ℕ) (s : Row) : Prop where
  pivot : C.pivot = M.A y s
  low : M.B y 0 ≤ C.minPt
  left : ∀ t, In F y t → t ≤ s → Shift.move X C (M.prior F y t) = M.prior F u t
  right : ∀ t, In F y t → t < s → Shift.move X C (M.A y t) = M.A u t

theorem ToA.next (b : ToA F M X C y u s) (w : Rewind X C U)
    (a : StraightA F M x y s (line X (M.A y s)))
    (ord : F.Ordered) (e : F.arrow s x y) (l : M.B x s < M.B y 0) :
    StraightA F M x u s U := by
  rw [←b.pivot] at a
  have lo : (line X C.pivot).center < C.minPt := a.center.trans_lt (l.trans_le b.low)
  have v := w.src.sh.pivotCenter.trans lo
  have cell {i j z k} (f : Cell (line X C.pivot) i j z) (g : Shift.move X C z = k) :
      Cell U i j k := by
    have hj := (f.le w.src.sh).trans_lt v
    rw [←g]
    exact w.forward f ((f.lt w.src.sh).trans hj) hj
  refine ⟨⟨?_,?_,?_,?_⟩,?_,(w.fixed_center a.large lo).trans a.center⟩
  · rw [w.first,((w.family a.large).parts (Nat.zero_le _)).1]
    have := (w.family a.large).size
    omega
  · rw [w.min,move_low _ (w.src.sh.minimum.trans_lt v),a.head]
  · intro t h q
    exact cell (a.left t h q) (b.left t (ord.shape (ord.lower e h q)).2.2.2 q)
  · intro t h q
    exact cell (a.right t h q) (b.right t (ord.shape (ord.lower e h q.le)).2.2.2 q)
  rw [w.pivot,move_low _ v,a.pivot]

theorem StraightA.toA (g : StraightA F M x u s C) (ok : OK X C) : ToA F M X C x u s :=
  ⟨g.pivot,g.head.ge,fun t e l => ok.active_point (g.left t e l),
    fun t e l => ok.active_point (g.right t e l)⟩

theorem Layout.traceA (a : Layout K F (X++[r]) M) (tail : Tails F (X++[r]) M m v)
    (e : F.arrow s c y) (seek : Seek X r C) (b : ToA F M X C y u s) :
    ∃ U, Seek X r U ∧ StraightA F M c u s U := by
  have ok : OK X r := a.path
  induction y using Nat.strong_induction_on generalizing C with
  | h y ih =>
    obtain ⟨_,w,_,rsy⟩ := a.frame.shape e
    rcases a.frame.toOrdered.parent_cases s y with q|⟨x,p⟩
    · exact (q c e).elim
    obtain ⟨l,_,rsx,_⟩ := a.frame.shape p.edge
    have g := ((a.leaf w rsy).parent x p).1
    have k := (a.leaf w rsy).pair
    have pos := Nat.zero_lt_of_lt k.first.lt
    have hi := k.second.lt.le.trans (a.reachB w (.inl rsy) tail).1
    rw [lineInitial (List.prefix_append _ _) hi pos] at g
    obtain ⟨U,d⟩ := (ok.read seek.reads).rewind (show 0 < C.pivot by rw [b.pivot];exact pos)
    have f := b.next d g a.frame.toOrdered p.edge
      ((a.below (l.trans w) (.inr rsx)).1.trans (a.earlier l w))
    have j := seek.trans (.one d)
    rcases p.factor a.frame.toOrdered e with rfl|q
    · exact ⟨_,j,f⟩
    exact ih x l q j (f.toA d.out)

theorem Layout.vertical (a : Layout K F (X++[r]) M) (tail : Tails F (X++[r]) M m v)
    (e : F.arrow s c u) : ∃ C, Seek X r C ∧ StraightA F M c u s C := by
  obtain ⟨_,w,_,rs⟩ := a.frame.shape e
  have ok : OK X r := a.path
  obtain ⟨l,b⟩ := a.reachB w (.inl rs) tail
  have f := ((a.leaf w rs).pair.second.initial (List.prefix_append X [r]) l)
  have seek := Seek.ancestor ok ((Under.one f).trans b)
  refine a.traceA tail e seek ⟨rfl,(a.head w (.inl rs)).le,?_,?_⟩
  · intro t rt h
    apply move_pair
    have z := (a.leaf w rt).pair
    rcases h.eq_or_lt with rfl|q
    · exact z.first.lt
    exact z.first.lt.trans (z.second.lt.trans (a.toSite w (.inl rs) (.inr rt) q).1)
  intro t rt h
  exact move_pair _ _ _ ((a.leaf w rt).pair.second.lt.trans (a.toSite w (.inl rs) (.inr rt) h).1)

end
end R5TriFrame
