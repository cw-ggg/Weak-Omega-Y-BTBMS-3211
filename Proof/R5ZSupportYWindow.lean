import R5ZSupportYDebit
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {g h : Addr} {q : ℕ}

theorem Minimum.pre (f : Minimum t s) (k : Direct s t r) (b : t.val ≤ r.val) :
    Same (code r) (code t) (len s) := by
  have w := k.width
  have y := f.1.1
  rcases first_difference (code r) (code t) (len s) with e|⟨j,m,z,c⟩
  · exact e
  have l : 3 ≤ j := le_of_not_gt (by
    intro a
    exact c.elim (fun d => d.2 (k.start.match_col (by omega : j < 3) _))
      (fun d => d.2 (k.start.symm.match_col (by omega : j < 3) _)))
  rcases c with c|c
  · exact (b.not_gt (show r.val < t.val from short_lex (by omega) (by omega) z c)).elim
  let a := Dynamics.take s j
  let v := Dynamics.take r (j+1)
  have h : Strong s := k.source.resolve_left (by intro e;unfold len at m;rw [e] at m;simp at m;omega)
  have a' : len a = j := List.length_take.trans (min_eq_left m.le)
  have v' : len v = j+1 := List.length_take.trans (min_eq_left (by change j+1 ≤ len r;omega))
  have g : Same (code v) (code r) (j+1) := by unfold v;rw [code_take];exact take_same _ _
  apply False.elim
  refine (f.2 a ?_).not_gt (show a.val < s.val from prefix_strict (List.take_prefix _ _) (by change len a < len s;omega))
  refine ⟨by omega,v,⟨.inr (h.take l m.le),?_,by omega,(g.restrict (by omega)).trans k.start⟩,?_⟩
  · rw [a'];unfold a;rw [code_take]
    apply ((k.slide.restrict m.le).source (take_same _ _)).target g.symm
    intro i d;unfold push;split <;> omega
  exact le_of_lt (show t.val < v.val from short_lex (by omega : j < len t) (by omega)
    (z.symm.trans (g.symm.restrict (Nat.le_succ _))) (c.trans_dom (g.symm.match_col (Nat.lt_succ_self _) _).dom))

structure Window (s t r : Expr) (x : ℕ) : Prop where
  source : Strong s
  raw : Strong t
  left : len s = x+1
  right : len r = x+1+1
  fits : x+1 < len t
  slide : (code s).Slide (code r) 1 1 (x+1)
  pre : Same (code r) (code t) (x+1)
  min : Minimum t s
  strict : (code t).Short (x+1) (code r) (x+1) (x+1)
  first : t.val.take 3 = [1,2,4]

theorem Window.cut (g : Window s t r x) : 1 < x := by have := g.source.wide;have := g.left;omega


theorem four_peak (u : Strong s) (l : len s = x+1) (z : num s.val x = 4) : (code s).Peak x second 1 := by
  have h : 1 < x := by have := u.wide;omega
  have m : s.val = s.val.take x ++ [4] := by
    rw [←z,val_num (by omega : x < len s),←List.take_succ_eq_append_getElem,←l];exact List.take_length.symm
  have f : ∀ {i g}, 1 < i → ¬(code s) g i x := fun y => four_drop u l m h y
  obtain ⟨g,i,v,y,b⟩ := u.upper h (by rw [code_n];omega)
  obtain rfl := y.eq_or_lt.resolve_right (fun t => f t v)
  have k := above_min u.toThin v (b.resolve_left (lt_irrefl _))
  obtain ⟨H,i,p⟩ := (split_last _ _).resolve_left (fun b => b v)
  have a := u.cross.active p le_rfl v
  obtain rfl := a.eq_or_lt.resolve_right (fun t => f t p.bit)
  have e : second = H := (k.trans (p.high v).1).eq_or_lt.resolve_right (fun b =>
    four_low u l m h p ⟨_,_,p.edge_iff.mpr ⟨Loc.head _ _ _,b⟩,le_rfl,.inr gap⟩)
  rwa [←e] at p

theorem slot_four (u : Strong t) (z : t.val.take 3 = [1,2,4]) : Slot (code t) 1 2 (some second) := by
  have p := four_peak (u.take (by decide : 2 < 3) u.wide) (x:=2) (List.length_take.trans (min_eq_left u.wide))
    (by change num (t.val.take 3) 2 = _;rw [z];rfl)
  rw [code_take] at p
  exact ⟨(take_bit.mp p.bit).2,fun _ v => (p.high (take_bit.mpr ⟨by decide,v⟩)).1⟩

theorem Window.anchor (g : Window s t r x) : Slot (code r) 1 2 (some second) := by
  have e := g.pre (by have := g.cut;omega : 2 < x+1) (i:=1) (h:=second)
  have u := slot_four g.raw g.first
  exact ⟨e.mpr u.1,fun _ a => u.2 _ ((g.pre (by have := g.cut;omega : 2 < x+1)).mp a)⟩

theorem slide_large (k : (code s).Slide (code t) 1 1 (len s)) (h : 1 < len s) (n : ℕ) :
    ∃ m, 3 ≤ m ∧ ∃ v : Expr, Moved (code (snoc s (by omega) m)) (code t) (code v) 1 1 (len s) ∧
      n ≤ num v.val (len s+1) := by
  induction n with
  | zero =>
    obtain ⟨_,g⟩ := move_last (k.source (snoc_pre (by omega) 3)) h
    obtain ⟨v,rfl⟩ := (g.ordered (code_order _) (code_order _)).represent
    exact ⟨3,le_rfl,_,g,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨m,y,r,p,b⟩ := ih
    obtain ⟨_,g⟩ := move_last (k.source (snoc_pre (by omega) (m+1))) h
    obtain ⟨v,rfl⟩ := (g.ordered (code_order _) (code_order _)).represent
    have z := p.pre.trans g.pre.symm
    have f := Slide.strict_lt p.slide g.slide h z (snoc_inc _ _)
    exact ⟨_,by omega,v,g,b.trans_lt (num_short z ((code_n _).symm.trans p.width).ge ((code_n _).symm.trans g.width).ge f)⟩

theorem snoc_strong (u : Strong s) (b : 3 ≤ m) : Strong (snoc s (by have := u.wide;omega) m) := by
  obtain ⟨a,e⟩ := u.start
  have y := u.tail
  rw [e] at y
  have h := u.wide
  have d : (snoc s (by omega) m).val = s.val ++ [m+1] := rfl
  refine ⟨⟨⟨a ++ [m+1],by rw [d,e];rfl⟩,by rw [d,e];simp at y ⊢;exact ⟨y,by omega⟩⟩,
    by unfold len;rw [d,List.length_append];unfold len at h;omega,?_⟩
  intro i l k
  have t := congrArg (fun v => v[i]?) d
  rw [List.getElem?_eq_getElem k] at t
  rcases lt_or_ge i (len s) with f|f
  · rw [List.getElem?_append_left f,List.getElem?_eq_getElem f] at t;exact (Option.some.inj t).symm ▸ u.high l f
  have z : i = len s := by unfold len at k;rw [d,List.length_append,List.length_singleton] at k;unfold len at f ⊢;omega
  rw [List.getElem?_append_right f,show i-s.val.length = 0 by exact Nat.sub_eq_zero_of_le z.le] at t
  have y' := Option.some.inj t;change _ = m+1 at y';omega
theorem Window.pred (g : Window s t r x) (y : 4 < num s.val x) (p : (code s).Peak x h a)
    (b : p.down.Slide B 1 1 (x+1)) (o : B.Ordered) (w : B.n = x+1+1)
    (e : Same B (code t) (x+1)) : B.Short (x+1) (code t) (x+1) (x+1) := by
  obtain ⟨u,l,z,k,m⟩ := Figure.Affine.reduce g.left p
  have j := g.cut
  have no : BaseStrong u := by
    have eq : u.val.take x = s.val.take x := by
      have f : Dynamics.take u x = Dynamics.take s x := code_injective (by
        rw [code_take,code_take,z];exact p.down_same.cuts (by rw [p.down_n];omega) p.bound.le)
      exact congrArg Subtype.val f
    have t' := g.source
    have v := g.left
    have a : 4 ≤ u.val[x]'(by change x < len u;omega) := by rw [←val_num];omega
    have start : u.val.take 2 = [1,2] := by
      obtain ⟨_,e⟩ := t'.start
      have d := congrArg (List.take 2) eq
      rw [List.take_take,List.take_take,min_eq_left j,e] at d;exact d
    have upper : ∀ ⦃i⦄, 2 ≤ i → ∀ b : i < len u, 4 ≤ u.val[i] := by
      intro i h b
      rcases (show i ≤ x by omega).eq_or_lt with rfl|y
      · exact a
      rw [←val_num,k _ y,val_num (by omega : i < len s)]
      exact t'.high h _
    have d : u.val = 1 :: 2 :: u.val.drop 2 := (List.take_append_drop 2 _).symm.trans (by rw [start];rfl)
    refine .inr ⟨⟨⟨_,d⟩,?_⟩,by omega,upper⟩
    rw [d,List.tail_cons,List.mem_cons]
    rintro (a|a)
    · contradiction
    obtain ⟨i,w,k⟩ := List.mem_drop_iff_getElem.mp a
    have b := upper (by omega : 2 ≤ 2+i) (by unfold len;omega);omega
  obtain ⟨v,rfl⟩ := o.represent
  have width := (code_n _).symm.trans w
  have t' := g.fits
  have z' : u.val < s.val := short_lex (by omega : x < len u) (by rw [g.left];omega)
    (by rw [z];exact p.down_same) (by rw [z];exact p.lt_down)
  have h : ¬t.val ≤ v.val := fun d => (g.min.2 _ ⟨by omega,v,⟨no,by rw [z,l];exact b,by omega,e.restrict (by omega)⟩,d⟩).not_gt z'
  rcases e.tri with d|d|d
  · exact d
  · have pre := word_prefix (s:=v) (t:=t) (by rw [width];exact e.column d) (by omega)
    have w' : len u+1 < len t := by
      by_contra! a
      exact h (pre.eq_of_length (by change len v = len t;omega)).ge
    have u' := no.resolve_left (by intro n;unfold len at l;rw [n] at l;simp at l;omega)
    rw [←z,←l] at b
    have e' : Same (code v) (code t) (len u+1) := by rw [l];exact e.column d
    obtain ⟨i,hi,a,m',y'⟩ := slide_large (b.target e' (by intro i h;unfold push;split <;> omega))
      (by omega) (num t.val (len u+1)+1)
    let r' := snoc u (by omega) i
    have w'' : len r' = len u+1 := by change (u.val ++ [i+1]).length = _;rw [List.length_append];rfl
    have a' := (code_n _).symm.trans m'.width
    have q : Covers t r' := by
      refine ⟨by omega,a,⟨.inr (snoc_strong u' hi),by rw [w''];exact m'.slide,by omega,m'.pre.restrict (by omega)⟩,?_⟩
      exact le_of_lt (show t.val < a.val from short_lex w' (by omega) m'.pre.symm (num_cmp m'.pre.symm w' (by omega) y'))
    have v' := (snoc_pre (s:=u) (by omega) i)
    change Same (code r') (code u) (len u) at v';rw [l,z] at v'
    exact ((g.min.2 _ q).not_gt (show r'.val < s.val from short_lex (by omega : x < len r')
      (by rw [g.left];omega) ((v'.restrict (Nat.le_succ _)).trans p.down_same) (v'.symm.short p.lt_down))).elim
  exact (h (le_of_lt (show t.val < v.val from short_lex t' (by omega) e.symm d))).elim

theorem Window.second_peak (g : Window s t r x) : ∃ a, 1 ≤ a ∧ (code s).Peak x second a := by
  have j := g.cut
  have l := g.left
  have k := g.source.high j (by omega : x < len s)
  rw [←val_num] at k
  rcases k.eq_or_lt with v|v
  · exact ⟨1,le_rfl,four_peak g.source l v.symm⟩
  have m := g.source
  have z := one_link m.upper ((m.pre (by decide : 1 < 2)).mpr (base_peak 0).bit) j (by rw [code_n];omega)
  obtain ⟨h,a,p⟩ := (split_last _ _).resolve_left (fun b => b z)
  have e := m.cross.active p le_rfl z
  by_cases b : h = second
  · exact ⟨_,e,b ▸ p⟩
  have stop : StopBelow (code s) (code r) (push 1 1) a h := by
    rcases e.eq_or_lt with rfl|t
    · apply g.slide.below_of_early (by omega)
      intro k i y u;rw [push_at] at u
      obtain rfl : i = 1 := by have := lt u;omega
      obtain ⟨_,_,w,t,u⟩ := m.upper j p.bound
      have a := u.elim (fun l => (minG w).trans_lt (p.above w l)) (fun l => l.trans_le (p.high w).1)
      exact (g.anchor.2 _ (by assumption)).trans_lt ((above_min m.toThin p.bit a).lt_of_ne (Ne.symm b))
    exact Slide.stop_of_ne _ _ t.ne'
  have op : OpenBelow (code s) (code r) (push 1 1) a h := by
    by_cases y : h.q = 1
    · have t := root p.bit
      rw [y] at t
      rcases low_or_own m.cross t with ⟨n,rfl⟩|rfl
      · exact OpenBelow.of_degree (g.slide.round (Nat.lt_succ_of_lt p.left)) g.slide.strict
          (valid p.bit) (show 0 < n from Nat.pos_of_ne_zero (by rintro rfl;contradiction))
      contradiction
    exact g.slide.open_of_ne (Nat.lt_succ_of_lt p.left) (valid p.bit) y
  have q := g.slide.peak (Single.push j 1) p
  have d := g.slide.down (Single.push j 1) p q stop op
  have q' : (code r).Peak (x+1) (h.map (push 1 1)) (a+1) := by rwa [push_right j.le,push_right e] at q
  rw [move_down (push_right j.le) (push_right e) q q'] at d
  obtain ⟨_,_,z,_,_⟩ := Figure.Affine.reduce g.right q'
  have w := g.pred v p d (by rw [←z];exact code_order _) q'.down_n (q'.down_same.trans g.pre)
  exact (w.not_ge (q'.no_between g.pre.symm (code_order _) g.strict)).elim
end R5Z.Letter.SupportY
