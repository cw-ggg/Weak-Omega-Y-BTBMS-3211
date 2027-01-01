import R5ZRaiseImageBTLocality
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 同时给两侧保留首双裸。旧号 0 仅在双裸首列和反装整片中使用。 -/
def Mirror (R : Layer → Forest → Prop) (E F : Forest) (c z : ColAddr) (u v : Forward) (g : ℕ → ℕ) :=
  ∀ p, Live u p → 0 < p → ∃ o w s t f n es,
    c.resolve 0 p = some o ∧ z.resolve 0 (g p) = some w ∧
    Before s t f u v g ∧ Place R E F o w s t f n es ∧ port (dst f es) = none ∧
    (1 < p → trigger true (src es) = none ∧ ∀ e ∈ es, 0 < e.1) ∧
    (∀ j, w.container z = some ⟨w,j⟩ → o.container c = some ⟨o,j⟩) ∧
    (∀ j, o.container c = some ⟨o,j⟩ → w.container z = some ⟨w,j⟩)

structure Route (R : Layer → Forest → Prop) (E F : Forest) (c z : ColAddr) (u v : Forward) (g : ℕ → ℕ) : Prop where
  bank : Mirror R E F c z u v g
  link : Link u v g
  old : c.num 0 = u.length
  new : z.num 0 = v.length
  zero : Live u 0
  fix : g 0 = 0
  one : Live u 1
  same : g 1 = 1
  start : ∃ p, Live u p ∧ Lead E c p ∧ Base F z (z.num 0-1) (g p) ∧
    (∀ q, Head F z q → q ≤ g p) ∧ (∀ i o q, Head E c q → Base E c (c.num 0-1) i →
      c.resolve 0 i = some o → Base E c p i ∨ Above E o q)

theorem Route.pos (e : Route R E F c z u v g) (l : Live u p) : 0 < g p ↔ 0 < p := by
  have h := (live_cmp e.link e.zero l).lt;rw [e.fix] at h;exact h.symm

theorem Route.forwardBank (e : Route R E F c z u v g) : Bank R E F c z u v g := by
  intro p l k
  obtain ⟨o,w,s,t,f,n,es,x,y,b,h,r,_,a,_⟩ := e.bank p l ((e.pos l).mp k)
  exact ⟨o,w,s,t,f,n,es,x,y,b,h,r,a⟩

theorem Route.first (e : Route R E F c z u v g) (a : InL F) (l : Live u q) (h : Head F z (g q)) :
    Base E c (c.num 0-1) q := by
  obtain ⟨p,y,r,t,k,_⟩ := e.start
  have j := base_interval a (previous_paid a h) (k _ h) (path_le a.1 t)
  apply r.path.trans
  have aux {i} (b : Base F z (g p) i) : ∃ j, Live u j ∧ Base E c p j ∧ g j = i := by
    induction b with
    | refl => exact ⟨_,y,.refl,rfl⟩
    | tail _ edge ih =>
      obtain ⟨j,r,v,rfl⟩ := ih
      obtain ⟨o,w,s,t,f,n,es,x,y,b,m,_⟩ := e.forwardBank j r ((Nat.zero_le _).trans_lt (edge_lt a.1 edge))
      obtain ⟨w',res,d⟩ := edge
      obtain rfl := Option.some.inj (res.symm.trans y)
      rw [Scan.resp_eq_parents,cursor_nil_right,(m.slot b 0).1] at d
      obtain ⟨_,g₁,rfl⟩ := Option.map_eq_some_iff.mp d
      exact ⟨_,(m.slot b 0).2 _ g₁,v.tail (base_step x g₁),rfl⟩
  obtain ⟨i,r,v,k⟩ := aux j
  rwa [← (live_cmp e.link r l).eq.mpr k]

theorem Route.back (e : Route R E F c z u v g) (ve : CondV E) (h : Head E c q)
    (path : Base E c (c.num 0-1) i) (r : c.resolve 0 i = some o) :
    Above E o q ∨ Live u i ∧ Base F z (z.num 0-1) (g i) := by
  obtain ⟨p,l,_,t,_,y⟩ := e.start
  rcases y i o q h path r with x|v
  · right;clear y r path
    induction x with
    | refl => exact ⟨l,t⟩
    | tail _ b ih =>
      obtain ⟨o,w,s,t,f,n,es,x,y,a,m,_⟩ := e.bank _ ih.1 ((Nat.zero_le _).trans_lt (edge_lt ve b))
      obtain ⟨_,res,d⟩ := b
      obtain rfl := Option.some.inj (res.symm.trans x)
      rw [Scan.resp_eq_parents,cursor_nil_right] at d
      exact ⟨(m.slot a 0).2 _ d,ih.2.tail (base_step y (by rw [Head,(m.slot a 0).1,d];rfl))⟩
  exact .inl v

theorem Route.moveTrail (e : Route R E F c z u v g) (ord : Preserves R)
    (h : Place R E F c z u v g m us) (ve : CondV E) (l : Live u p) (path : Trail E c k p q) :
    Live u q ∧ Trail F z k (g p) (g q) := by
  induction path with
  | refl => exact ⟨l,.refl⟩
  | tail _ t ih =>
    obtain ⟨_,j,x,y⟩ := R5ZRaiseNativeBT.step ord h e.forwardBank ih.1
      ((e.pos ih.1).mpr ((Nat.zero_le _).trans_lt (edge_lt ve t))) k
    have eq := (x _).mp t
    exact ⟨j _ eq,ih.2.tail ((y _).mpr (by rw [eq];rfl))⟩
end R5ZRaiseImageBT
