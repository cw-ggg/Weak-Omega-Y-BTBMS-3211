import R5ZRaiseGridY
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

theorem predict_input (h : Input s) (p : Prediction (code s) (code t) r d) (l : 2 ≤ r) : Input t := by
  have c := p.pre.restrict (by omega : 3 ≤ r+d+1)
  have a := slot_four h.strong h.first
  have b : AnchorFour (code t) := by
    refine ⟨(c.restrict (by decide)).trans h.strong.pre,(c (by decide : 2 < 3)).mpr a.1,
      fun y => a.2 _ ((c (by decide : 2 < 3)).mp y),?_⟩
    intro j k w
    rcases le_or_gt j (r+d) with y|y
    · exact touch ((p.pre (Nat.lt_succ_of_le y)).mpr (linked h k ((y.trans_lt p.inside).trans_eq (code_n _))))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have z := p.width
    rcases l.eq_or_lt with rfl|l
    · have bit := p.slide.carry (by omega : i < (code s).n) (linked h (by omega) (by rw [←code_n];omega))
      rw [push_right (by omega : 2 ≤ i),push_at] at bit
      exact (touch ((p.pre (Nat.lt_succ_self _)).mpr (linked h (by have := p.pos;omega) (p.inside.trans_eq (code_n _))))).trans (touch bit)
    exact touch ((p.slide.late (by omega : i < (code s).n) (by omega) l).mpr (linked h (by omega) (by rw [←code_n];omega)))
  obtain ⟨w,e⟩ := (thin_predict h.strong.toThin p (by omega)).start
  exact input_raw (d:=t.val.drop 2) (by rw [e];rfl) b.double

theorem copy_child (p : Prediction (code s) (code t) r d) (h : (code s).Child b i) (l : r < i) :
    (code t).Child (push r d b) (i+d) := by
  obtain ⟨⟨_,v⟩,z⟩ := h
  rw [←push_right l.le]
  refine ⟨touch (p.slide.carry (bound v) v),?_⟩
  rintro j a ⟨_,w⟩
  obtain ⟨k,u,g⟩ := Span.push_range l (lt w)
  obtain ⟨_,q,y,_⟩ := p.slide.back (bound v) u g w
  exact z ((pushMono r d).lt_iff_lt.mp (a.trans_le g.1)) (touch y)

theorem stop_copy (p : Prediction (code s) (code t) r d) (a : b < x) (l : r < x)
    (h : ¬ (code s).Touch b x) (u : (code s).Touch b (x-1)) :
    R5ZZoneYRun.Stop (num t.val (push r d b)) (t.val.drop (x+d)) := by
  intro i w;rw [List.head?_drop] at w
  obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp w
  rw [←val_num k];apply le_of_not_gt;intro e
  have y := p.width;rw [code_n,code_n] at y;change x+d < len t at k
  have bit := under_digits (by unfold push;split <;> omega : push r d b < x+d) k (by
    intro j i v;rcases v.eq_or_lt with rfl|v
    · exact e
    obtain ⟨_,w⟩ := u
    have z := p.slide.carry (bound w) w
    rw [push_right (by omega : r ≤ x-1)] at z
    exact larger ((code_order _).interval (touch z) i (by omega)))
  obtain ⟨_,q⟩ := bit
  rw [←push_right l.le] at q
  obtain ⟨_,q',v,_⟩ := p.slide.back (by rw [code_n];omega : x < (code s).n) a (Scale.Group.last p.slide.strict b) q
  exact h (touch v)

theorem child_owner (h : Input s) (q : (code s).Child b i) (l : 2 < i) :
    owner (s.val.take i) (num s.val i) = some (num s.val b) := by
  have w := q.path.bound.trans_eq (code_n _)
  obtain ⟨m,o,k,_⟩ := owner_test h.strong.toThin (link_one h.strong) l.le w
  obtain ⟨v,e⟩ := h.strong.start
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i from l.le)
  have eq : s.val.take (j+2) = 1 :: 2 :: v.take j := by rw [e];rfl
  have l' := h.body l w
  have f := R5ZRenameY.strip_one List.mem_cons_self (by omega : 2 < num s.val (j+2)) (eq ▸ o : owner (1::2::v.take j) _ = some m)
  have e' : s.val = ([1] ++ 2::v.take j) ++ num s.val (j+2) :: s.val.drop (j+2+1) := by
    rw [val_num w,←List.drop_eq_getElem_cons w,show [1] ++ 2::v.take j = s.val.take (j+2) from eq.symm,List.take_append_drop]
  obtain ⟨a,_,y,z,_,g⟩ := owner_at f e' (by decide)
  have c : ([1] ++ 2::v.take j).length = j+2 := by rw [show [1] ++ 2::v.take j = s.val.take (j+2) from eq.symm,List.length_take,min_eq_left w.le]
  rw [c] at y g
  have d : (code s).Child a (j+2) := by
    refine ⟨under_digits y w ?_,?_⟩
    · intro i l v;rcases v.eq_or_lt with rfl|v
      · omega
      have := g _ l v;omega
    intro i r q;exact (larger q).not_ge (g _ r q.lt)
  rw [unique_child q d,z,o]

theorem second_high (h : Input s) (a : (code s) second 2 i) (c : (code s).Child b i) :
    num s.val b + 2 < num s.val i := by
  have l := lt a
  have w := (bound a).trans_eq (code_n _)
  have r := c.path.lt
  have b₀ : 2 ≤ b := le_of_not_gt fun v => c.last v (touch a)
  have mid : ∀ j, b < j → j < i → num s.val b < num s.val j :=
    fun _ y z => larger ((code_order _).interval c.path y z.le)
  have m := larger c.path
  by_contra! z
  rcases (show num s.val b + 1 ≤ num s.val i from m).eq_or_lt with e|e
  · exact gap.not_ge ((weak_peak r w mid e.symm h.strong.toThin (by omega)).high a).1
  let t := Dynamics.take s (i+1)
  have k : len t = i+1 := List.length_take.trans (min_eq_left w)
  have v : Same (code t) (code s) (i+1) := by unfold t;rw [code_take];exact take_same _ _
  have u := (v (Nat.lt_succ_self _)).mpr a
  obtain ⟨g,j,p⟩ := (split_last _ _).resolve_left (fun y => y u)
  have j₀ : 1 < j := by
    by_contra! y
    rcases early h (by omega : j < 2) ((v (Nat.lt_succ_self _)).mp p.bit) with rfl|rfl
    · exact gap.not_ge (p.high u).1
    have := (p.high u).2 rfl;omega
  have hi := (p.left_iff j₀).mpr ((v (Nat.lt_succ_of_lt p.left)).mpr (by
    have w := (v (Nat.lt_succ_self _)).mp p.bit
    exact (branch w j₀ (p.high u).1).mp (Table.trans (slot_four h.strong h.first).1 a)))
  obtain ⟨t',w',q,f,d⟩ := Figure.Affine.reduce k p
  rw [←q] at hi
  have eq (x) (y : x < i) : num t'.val x = num s.val x := (f x y).trans (same_num v k.ge w (by omega))
  have ni := same_num v k.ge w (Nat.lt_succ_self _)
  have low : num t'.val i = num t'.val b + 1 := by rw [eq _ r];omega
  have j := h.strong.high b₀ (r.trans w);rw [←val_num (r.trans w)] at j
  have thin : Letter.Thin t' := by
    have y : Same (code t') (code s) i := by rw [q];exact p.down_same.trans (v.restrict (Nat.le_succ _))
    have eq' : t'.val.take i = s.val.take i := congrArg Subtype.val (show Dynamics.take t' i = Dynamics.take s i from
      code_injective (by rw [code_take,code_take];exact y.cuts (by rw [code_n];omega) (by rw [code_n];omega)))
    obtain ⟨o,e₀⟩ := h.strong.start
    obtain ⟨n,i'⟩ := Nat.exists_eq_add_of_le' l.le
    have sh : s.val.take i = 1 :: 2 :: o.take n := by rw [i',e₀];rfl
    refine ⟨⟨_,by rw [snip w',eq',sh];rfl⟩,?_⟩
    have d' : 1 ∉ o := by have := h.strong.tail;rw [e₀,List.tail_cons] at this;exact fun h => this (.tail _ h)
    rw [snip w',eq',sh,List.cons_append,List.tail_cons]
    simp [show 1 ∉ o.take n from fun h => d' (List.mem_of_mem_take h),show 1 ≠ num t'.val i by omega]
  exact gap.not_ge ((weak_peak r (by omega) (by intro j y z;rw [eq _ r,eq _ z];exact mid _ y z) low thin (by omega)).high hi).1

end R5ZRaisedInsideY
