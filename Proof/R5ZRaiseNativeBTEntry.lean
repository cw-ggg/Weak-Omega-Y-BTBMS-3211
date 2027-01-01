import R5ZRaiseNativeBTPath
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Before Head Above Lead base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

structure Anchor (R : Layer → Forest → Prop) (E F : Forest) (c : ColAddr) (u v : Forward) (g : ℕ → ℕ) : Prop where
  one : Live u 1
  fix : g 1 = 0
  oldcol : E.colAt (outer 1) = some doubleRoot
  newcol : F.colAt (outer 0) = some []
  first : c.resolve 0 1 = some (outer 1)
  tail : Align R [none,some 0] [some 0] (·-1) 1 (follow E (outer 1)) (follow F (outer 0))

theorem Anchor.next (h : Anchor R E F c s t f) (a : Before s t f u v g) (x : ColAddr) :
    Anchor R E F (underCol c x) u v g := by
  have l := (ColAddr.resolve_spec _ _ _ _).mp h.first
  exact ⟨a.live _ h.one,(a.eq _ h.one).trans h.fix,h.oldcol,h.newcol,
    (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr (.inl l.1),l.2⟩,
    h.tail⟩

theorem above (h : Link u v g) (one : Live u 1) (fix : g 1 = 0) (l : Live u p) : 1 ≤ p := by
  exact not_lt.mp fun a => (Nat.not_lt_zero _ ((h.lt _ _ l one a).trans_eq fix))

structure Entry (R : Layer → Forest → Prop) (E F : Forest) (c z : ColAddr) (u v : Forward) (g : ℕ → ℕ)
    : Prop where
  bank : Bank R E F c z u v g
  link : Link u v g
  old : c.num 0 = u.length
  new : z.num 0 = v.length
  anchor : Anchor R E F c u v g
  start : ∃ p, Live u p ∧ Base E c (c.num 0-1) p ∧ Lead F z (g p) ∧
    (∀ q, Head E c q → q ≤ p) ∧ (∀ i o q, Head F z q → Base F z (z.num 0-1) i →
      z.resolve 0 i = some o → Base F z (g p) i ∨ Above F o q)

theorem base_forward (b : Bank R E F c z u v g) (a : InL E) (h : Link u v g) (an : Anchor R E F c u v g) (hq : 1 ≤ q) (l : Live u p) (j : Base E c p q) :
    Live u q ∧ Base F z (g p) (g q) := by
  induction j with
  | refl => exact ⟨l,.refl⟩
  | tail _ y ih =>
    have lt := hq.trans_lt (edge_lt a.1 y)
    specialize ih lt.le
    obtain ⟨o,res,d⟩ := y
    rw [Scan.resp_eq_parents,cursor_nil_right] at d
    obtain ⟨w,v,s,t,f,n,es,x,z,b,h',_⟩ := b _ ih.1 (by rw [← an.fix];exact h.lt _ _ an.one ih.1 lt)
    obtain rfl := Option.some.inj (res.symm.trans x)
    have m := h'.slot b 0
    exact ⟨m.2 _ d,ih.2.tail (base_step z (by rw [Head,m.1,d];rfl))⟩

theorem Entry.first (e : Entry R E F c z u v g) (live : Live u q) (h : Head E c q) (a : InL E) :
    Base F z (z.num 0-1) (g q) := by
  obtain ⟨p,l,r,t,k,_⟩ := e.start
  have j := base_interval a (previous_paid a h) (k _ h) (path_le a.1 r)
  exact t.path.trans (base_forward e.bank a e.link e.anchor (above e.link e.anchor.one e.anchor.fix live) l j).2

theorem Entry.back (e : Entry R E F c z u v g) (vF : CondV F) (h : Head F z q) (path : Base F z (z.num 0-1) i)
    (r : z.resolve 0 i = some w) :
    Above F w q ∨ ∃ j, Live u j ∧ Base E c (c.num 0-1) j ∧ g j = i := by
  obtain ⟨p,l,r',_,_,y⟩ := e.start
  rcases y i w q h path r with x|t
  · right;clear y r path
    induction x with
    | refl => exact ⟨p,l,r',rfl⟩
    | tail _ b ih =>
      obtain ⟨j,r,k,rfl⟩ := ih
      have pos := (Nat.zero_le _).trans_lt (edge_lt vF b)
      obtain ⟨o,res,d⟩ := b
      rw [Scan.resp_eq_parents,cursor_nil_right] at d
      obtain ⟨w,v,s,t,f,n,es,x,z,b,h',_⟩ := e.bank _ r pos
      obtain rfl := Option.some.inj (res.symm.trans z)
      rw [(h'.slot b 0).1] at d
      obtain ⟨_,d₁,rfl⟩ := Option.map_eq_some_iff.mp d
      exact ⟨_,(h'.slot b 0).2 _ d₁,k.tail (base_step x d₁),rfl⟩
  exact .inl t

theorem entry_direct (a : InL E) (b : Bank R E F c z u v g) (h : Link u v g)
    (x : c.num 0 = u.length) (y : z.num 0 = v.length) (an : Anchor R E F c u v g)
    (p : Live u (c.num 0-1)) (e : g (c.num 0-1) = z.num 0-1) : Entry R E F c z u v g := by
  refine ⟨b,h,x,y,an,_,p,.refl,by rw [e];exact R5ZRenameBTFull.direct _,?_,?_⟩
  · intro q j;have := parent_lt a.1 j;omega
  intro i o q _ path _;rw [e];exact .inl path

theorem Entry.push (a : InL E) (e : Entry R E F c z s t f) (l : Place R E F c z s t f n es)
    (k : port (dst f es) = none) {x : ColAddr} (h : x = outer 1 ∨ ∃ i, x = R5ZRenameBTFull.down i) :
    Entry R E F (underCol c x) (underCol z x) (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  have nx : x.num 0 = 1 := by rcases h with rfl|⟨i,rfl⟩ <;> rfl
  refine entry_direct a (e.bank.push l k h) (l.link.push n) ?_ ?_ (e.anchor.next ⟨by simp,by simp,fun _ t => t.append _,fun _ h => if_pos h.lt⟩ _) ?_ ?_
  · simp [num_underCol,nx,l.old]
  · simp [num_underCol,nx,l.new]
  · rw [num_underCol,nx,l.old,Nat.add_sub_cancel];exact ⟨_,List.getElem?_concat_length⟩
  simp [num_underCol,nx,l.old,l.new,extend]
end R5ZRaiseNativeBT
