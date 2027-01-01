import R5ZRaiseImageBTRoute
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem left_get (l : Place R E F c z s t f n es) (h : E.entryAt ⟨c,i⟩ = some (p,X)) :
    ∃ Y, F.entryAt ⟨z,i⟩ = some (f p,Y) ∧ Live s p ∧ Height R s t f n X Y := by
  rw [Tree.entryAt,l.source,Option.bind_some,src,List.getElem?_map] at h
  obtain ⟨⟨q,U,V⟩,k,e⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨V,by rw [Tree.entryAt,l.target,Option.bind_some,dst,List.getElem?_map,k];rfl,
    l.live _ (List.mem_of_getElem? k),l.high _ (List.mem_of_getElem? k)⟩

theorem back_high (ord : Preserves R) (l : Align R s t f n cs ds) (h : Link s t f) (w : Live s p)
    (a : ∀ D ∈ ds, stays (f p) D = true) : ∀ C ∈ cs, stays p C = true := by
  induction l with
  | nil => simp
  | @keep s t f n cs ds es _ _ b _ _ _ it =>
    obtain ⟨j,u⟩ := List.forall_mem_cons.mp a
    refine List.forall_mem_cons.mpr ⟨?_,it (h.push _) (w.append _) (by rw [extend,if_pos w.lt];exact u)⟩
    cases es with
    | nil => contradiction
    | cons x xs =>
      have y : f p ≤ f x.1 := of_decide_eq_true j
      exact decide_eq_true (not_lt.mp (mt (live_cmp h w (b _ (.head _))).gt.mp y.not_gt))
  | @gap s t f n cs ds q C xs ys piece b _ eq rel _ _ _ it =>
    rw [List.forall_mem_cons,List.forall_mem_append] at a
    have y : f p ≤ f q := of_decide_eq_true a.1
    have e : p ≤ q := not_lt.mp (mt (live_cmp h w b).gt.mp y.not_gt)
    have bl := (ord.ready rel).shape.blocks;rw [(ord.ready rel).back] at bl
    rw [← List.cons_append,← eq,List.forall_mem_append]
    refine ⟨?_,it (h.skip _ _) (w.append _) a.2.2⟩
    intro d m;have hi := R5ZTreeBT.put_high b.lt bl d m
    cases d with
    | nil => contradiction
    | cons => exact decide_eq_true (e.trans (of_decide_eq_true hi))

theorem left_order (l : Place R E F c z s t f n es) (ord : Preserves R) (a : InL F)
    {x y : ℕ × Forest} (e : (R5Z.Phys.raw E c)[i]? = some x)
    (b : (R5Z.Phys.raw E c)[i+1]? = some y) : EntryLe y x := by
  have byEnt {j} {v : ℕ × Forest} (t : (R5Z.Phys.raw E c)[j]? = some v) : E.entryAt ⟨c,j⟩ = some v := by
    rw [Tree.entryAt,l.source];rw [R5Z.Phys.raw,l.source] at t;exact t
  obtain ⟨U,t,u,h⟩ := left_get l (byEnt e)
  obtain ⟨V,r,v,k⟩ := left_get l (byEnt b)
  have d := a.2.2.1 _ (col_mem l.target) i (f x.1,U) (f y.1,V)
  rw [Tree.entryAt,l.target] at t r;rw [l.target] at d
  rcases d t r with w|⟨w,m⟩
  · exact .inl ((live_cmp l.link v u).lt.mpr w)
  exact .inr ⟨(live_cmp l.link v u).eq.mpr w,not_lt.mp (mt (forest_cmp ord l.link h k).lt.mp m.not_gt)⟩

theorem left_path (l : Place R E F c z s t f n es) (ord : Preserves R) (a : InL F)
    (e : Route R E F c z s t f) (t0 : (parents E c)[i]? = some p) : Along E c i p := by
  obtain ⟨eq,live⟩ := l.slot (Before.refl _ _ _) i
  have lt := live p t0
  have t1 : (parents F z)[i]? = some (f p) := by rw [eq,t0];rfl
  cases i with
  | zero => exact e.first a lt t1
  | succ i =>
    obtain ⟨u,y⟩ := l.begin (Nat.succ_pos _) (List.getElem?_eq_some_iff.mp t1).1.le
    have j := to_along (a.2.2.2.1 _ (col_mem l.target) _ _ t1) rfl;rw [y] at j
    obtain ⟨q,k,g,w⟩ := R5ZRaiseNativeBT.backward ord l e.forwardBank a.1 u (k:=i+1) j
    obtain rfl := (live_cmp l.link k lt).eq.mpr w
    exact of_along rfl g

theorem left_ticket (l : Place R E F c z s t f n es) (ord : Preserves R) (a : Law F)
    (e : Route R E F c z s t f) (up : IsUpward E c k p) (path : Along F z k (f p))
    (lp : Live s p) (pos : 0 < p) (r : c.resolve 0 p = some o) : Ticket E c o k p := by
  have up' : IsUpward F z k (f p) := by
    obtain ⟨_,t,j⟩ := isUpward_iff_parents_D7.mp up
    refine isUpward_iff_parents_D7.mpr ⟨col_mem l.target,t.trans_eq l.len,?_⟩
    intro q d
    obtain ⟨v,u⟩ := l.slot (Before.refl _ _ _) k
    rw [v] at d;obtain ⟨i,b,rfl⟩ := Option.map_eq_some_iff.mp d
    exact (live_cmp l.link (u _ b) lp).lt.mp (j _ b)
  obtain ⟨o',w',u,v,g,m,us,x,y,b,h,_⟩ := e.bank p lp pos
  obtain rfl := Option.some.inj (x.symm.trans r)
  have t := a.cuts _ ((e.pos lp).mpr pos) up' path y
  have g := (suffix_cmp ord h l b (cursorAt E c o' k) k).lt
  rw [ColAddr.resolve_num x,ColAddr.resolve_num y,cursor_at ord h l b] at g
  unfold Ticket;rw [cursor_at ord h l b];exact g.mpr t

theorem left_rule (l : Place R E F c z s t f n es) (ord : Preserves R) (a : Law F)
    (e : Route R E F c z s t f) (root : E.colAt (outer 0) = some []) : Rule E c := by
  constructor
  · intro i p H t
    obtain ⟨_,_,v,_⟩ := left_get l t;exact v.lt.trans_eq l.old.symm
  · intro i p H t
    obtain ⟨_,r,_,v⟩ := left_get l t
    have k := back_high ord v (l.link.push _) (p:=s.length) ⟨_,List.getElem?_concat_length⟩
    rw [extend,if_neg (lt_irrefl _),← l.old,← l.new] at k
    exact k (fun _ m => in_height a.legal r m)
  · exact fun _ _ _ x y => left_order l ord a.legal x y
  · exact fun _ _ t => left_path l ord a.legal e t
  · intro i p H w j q G v r h t
    obtain ⟨X,b,u,k⟩ := left_get l v
    have pos : 0 < p := by
      by_contra! h0
      obtain rfl := Nat.eq_zero_of_le_zero h0
      obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
      rw [Tree.entryAt,root,Option.bind_some,List.getElem?_nil] at t;contradiction
    obtain ⟨o,w',s',t',f',n',es',x,y,d,m,_,_,_,w⟩ := e.bank p u pos
    obtain rfl := Option.some.inj (x.symm.trans r)
    obtain ⟨Y,i',_,j'⟩ := left_get m t
    have cmp := key_cmp ord m.link l.link d m.pos j' k
    rw [← m.old,← m.new,← l.old,← l.new] at cmp
    exact cmp.gt.mpr (in_return a.legal b y (w j h) i')
  intro ve o k p hp up path r
  cases k with
  | zero =>
    obtain ⟨q,h⟩ := a.nonempty z (col_mem l.target) (by rw [l.new];exact Nat.zero_lt_of_lt (l.link.live e.zero).lt)
    rw [Head,(l.slot (Before.refl _ _ _) 0).1] at h
    obtain ⟨j,t,_⟩ := Option.map_eq_some_iff.mp h
    rcases e.back ve t path r with h|⟨u,v⟩
    · exact high_ticket t h _
    exact left_ticket l ord a e up v u hp r
  | succ k =>
    obtain ⟨u,t⟩ := l.begin (Nat.succ_pos _) ((isUpward_iff_parents_D7.mp up).2.1.trans_eq l.len)
    obtain ⟨m,j⟩ := e.moveTrail ord l ve u (k:=k+1) (to_along path rfl)
    rw [← t] at j;exact left_ticket l ord a e up (of_along rfl j) m hp r
end R5ZRaiseImageBT
