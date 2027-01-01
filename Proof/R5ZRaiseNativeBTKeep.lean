import R5ZRaiseNativeBTAnchor
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Before cursorAt Head Law Ticket Rule col_mem in_height in_return high_ticket)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem high (l : Align R s t f n cs ds) (h : Link s t f) (w : Live s p)
    (a : ∀ C ∈ cs, stays p C = true) : ∀ D ∈ ds, stays (f p) D = true := by
  induction l with
  | nil => simp
  | @keep s t f n cs ds es _ _ b _ _ _ it =>
    obtain ⟨j,u⟩ := List.forall_mem_cons.mp a
    have v := it (h.push _) (w.append _) u
    rw [extend,if_pos w.lt] at v
    refine List.forall_mem_cons.mpr ⟨?_,v⟩
    cases es with
    | nil => contradiction
    | cons x xs =>
      have y : p ≤ x.1 := of_decide_eq_true j
      exact decide_eq_true (not_lt.mp (mt (live_cmp h w (b _ (.head _))).gt.mpr y.not_gt))
  | @gap s t f n cs ds q C xs ys w b trig _ _ _ _ _ it =>
    rw [List.forall_mem_cons,List.forall_mem_append] at a ⊢
    have y : p ≤ q := by rcases trigger_iff.mp trig with rfl|⟨_,rfl⟩ <;> exact of_decide_eq_true a.1
    have e : f p ≤ f q := not_lt.mp (mt (live_cmp h w b).gt.mpr y.not_gt)
    refine ⟨decide_eq_true e,?_,it (h.skip _ _) (w.append _) a.2.2⟩
    intro C m;obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    cases u with
    | nil => exact decide_eq_true e
    | cons x u => rw [paint_cons];exact decide_eq_true ((e.trans (h.live b).lt.le).trans (Nat.le_add_left _ x.1))

theorem Place.get (l : Place R E F c z s t f n es) (a : F.entryAt ⟨z,i⟩ = some (p,Y)) :
    ∃ q X, E.entryAt ⟨c,i⟩ = some (q,X) ∧ Live s q ∧ f q = p ∧ Height R s t f n X Y := by
  rw [Tree.entryAt,l.target,Option.bind_some,dst,List.getElem?_map] at a
  obtain ⟨⟨q,X,Y⟩,k,e⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨q,X,by rw [Tree.entryAt,l.source,Option.bind_some,src,List.getElem?_map,k];rfl,
    l.live _ (List.mem_of_getElem? k),rfl,l.high _ (List.mem_of_getElem? k)⟩

theorem Place.order (l : Place R E F c z s t f n es) (ord : Preserves R) (a : InL E)
    {x y : ℕ × Forest} (e : (R5Z.Phys.raw F z)[i]? = some x)
    (b : (R5Z.Phys.raw F z)[i+1]? = some y) : EntryLe y x := by
  have byEnt {j} {v : ℕ × Forest} (t : (R5Z.Phys.raw F z)[j]? = some v) : F.entryAt ⟨z,j⟩ = some v := by
    rw [Tree.entryAt,l.target];rw [R5Z.Phys.raw,l.target] at t;exact t
  obtain ⟨p,X,t,u,g,h⟩ := l.get (byEnt e)
  obtain ⟨q,Y,r,v,j,k⟩ := l.get (byEnt b)
  have d := a.2.2.1 _ (col_mem l.source) i (p,X) (q,Y)
  rw [Tree.entryAt,l.source] at t r;rw [l.source] at d
  rcases d t r with w|⟨w,m⟩
  · exact .inl (by rw [← j,← g];exact l.link.lt _ _ v u w)
  exact .inr ⟨by rw [← j,← g];exact congrArg _ w,
    not_lt.mp (mt (forest_cmp ord l.link h k).lt.mpr m.not_gt)⟩

theorem Place.path (l : Place R E F c z s t f n es) (ord : Preserves R) (a : InL E)
    (e : Entry R E F c z s t f) (t : (parents F z)[i]? = some p) : Along F z i p := by
  have len := (List.getElem?_eq_some_iff.mp t).1
  rw [(l.slot (Before.refl _ _ _) i).1] at t
  obtain ⟨q,v,rfl⟩ := Option.map_eq_some_iff.mp t
  have lq := (l.slot (Before.refl _ _ _) i).2 _ v
  cases i with
  | zero => exact e.first lq v a
  | succ i =>
    obtain ⟨u,y⟩ := l.begin (Nat.succ_pos _) len.le
    apply of_along rfl;rw [y]
    exact (forward ord l e.bank a e.anchor.one e.anchor.fix u (above e.link e.anchor.one e.anchor.fix lq) (k:=i+1) (to_along (a.2.2.2.1 _ (col_mem l.source) _ _ v) rfl)).2

theorem keep_back (l : Place R E F c z s t f n es) (ord : Preserves R) (a : Law E)
    (e : Entry R E F c z s t f) (up : IsUpward F z k (f p)) (path : Along E c k p)
    (lp : Live s p) (off : port (dst f es) = none) (r : z.resolve 0 (f p) = some w) : Ticket F z w k (f p) := by
  have p0 : 0 < p := above e.link e.anchor.one e.anchor.fix lp
  have up' : IsUpward E c k p := by
    obtain ⟨_,t,j⟩ := isUpward_iff_parents_D7.mp up
    refine isUpward_iff_parents_D7.mpr ⟨col_mem l.source,t.trans_eq l.len.symm,?_⟩
    intro q d
    obtain ⟨v,u⟩ := l.slot (Before.refl _ _ _) k
    exact (live_cmp l.link (u q d) lp).lt.mpr (j _ (by rw [v,d];rfl))
  rcases Nat.eq_zero_or_pos (f p) with v0|pos
  · have ep := (live_cmp l.link lp e.anchor.one).eq.mpr (v0.trans e.anchor.fix.symm)
    subst p;rw [e.anchor.fix] at up r ⊢
    obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
    exact anchor_pay l ord a e off up (a.cuts _ p0 up' path e.anchor.first)
  obtain ⟨o,w',u,v,g,m,us,x,y,b,h,_⟩ := e.bank p lp pos
  obtain rfl := Option.some.inj (y.symm.trans r)
  have t := a.cuts _ p0 up' path x
  have g := (suffix_cmp ord h l b (cursorAt E c o k) k).lt
  rw [ColAddr.resolve_num x,ColAddr.resolve_num y,cursor_at ord h l b] at g
  unfold Ticket at t;rw [cursor_at ord h l b] at t;exact g.mp t

/-- 分开证明正父严格比较和向新零的弱比较。 -/
structure Total (F : Forest) (z : ColAddr) : Prop where
  rule : Rule F z
  zero : CondV F → ∀ {k w}, IsUpward F z k 0 → Along F z k 0 → z.resolve 0 0 = some w →
    suffix F z k ≤ shift 0 (z.num 0-0) (suffix F w (cursorAt F z w k))

theorem keep_cuts (l : Place R E F c z s t f n es) (ord : Preserves R) (a : Law E)
    (e : Entry R E F c z s t f) (off : port (dst f es) = none) (vF : CondV F)
    (up : IsUpward F z k p) (path : Along F z k p) (r : z.resolve 0 p = some w) : Ticket F z w k p := by
  cases k with
  | zero =>
    obtain ⟨q,s⟩ := a.nonempty c (col_mem l.source) (by rw [l.old];exact l.pos)
    have t : Head F z (f q) := by rw [Head,(l.slot (Before.refl _ _ _) 0).1,s];rfl
    rcases e.back vF t path r with h|⟨_,u,v,rfl⟩
    · exact high_ticket t h _
    exact keep_back l ord a e up v u off r
  | succ k =>
    obtain ⟨u,t⟩ := l.begin (Nat.succ_pos _) (isUpward_iff_parents_D7.mp up).2.1
    have j := to_along path rfl;rw [t] at j
    obtain ⟨_,u,v,rfl⟩ := backward ord l e.bank vF u (k:=k+1) j
    exact keep_back l ord a e up (of_along rfl v) u off r

theorem keep_rule (l : Place R E F c z s t f n es) (ord : Preserves R) (a : Law E)
    (e : Entry R E F c z s t f) (off : port (dst f es) = none) : Total F z := by
  refine ⟨?_,fun v _ _ up h r => (keep_cuts l ord a e off v up h r).le⟩
  constructor
  · intro i p H t
    obtain ⟨_,_,_,v,rfl,_⟩ := l.get t;exact (l.link.live v).lt.trans_eq l.new.symm
  · intro i p H t
    obtain ⟨_,_,r,_,_,v⟩ := l.get t
    have k := high v (l.link.push _) (p:=s.length) ⟨_,List.getElem?_concat_length⟩
    rw [extend,if_neg (lt_irrefl _),← l.old,← l.new] at k
    exact k (fun _ m => in_height a.legal r m)
  · exact fun _ _ _ x y => l.order ord a.legal x y
  · exact fun _ _ t => l.path ord a.legal e t
  · intro i p H w j q G v r h t
    obtain ⟨p,X,b,u,rfl,k⟩ := l.get v
    have pos : 0 < f p := by
      by_contra! k
      have eq := Nat.eq_zero_of_le_zero k
      rw [eq] at r
      obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
      rw [Tree.entryAt,e.anchor.newcol,Option.bind_some,List.getElem?_nil] at t;contradiction
    obtain ⟨o,w',s',t',f',n',es',x,y,d,m,_,w⟩ := e.bank p u pos
    obtain rfl := Option.some.inj (y.symm.trans r)
    obtain ⟨q,Y,i',_,_,j'⟩ := m.get t
    have cmp := key_cmp ord m.link l.link d m.pos j' k
    rw [← m.old,← m.new,← l.old,← l.new] at cmp
    exact cmp.gt.mp (in_return a.legal b x (w j h) i')
  exact fun vF _ _ _ _ up path r => keep_cuts l ord a e off vF up path r
end R5ZRaiseNativeBT
