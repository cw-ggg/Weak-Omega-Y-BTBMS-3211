import R5ZFeeRelay
/-! (10.6) 首败整链归纳。只有同档结束且目标严格未满时才查私料。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A B : Table} {g H h K : Addr}
  {m q r d x j i n : ℕ} {R : Receipts α} {X Y : List ℕ}

/-- 必须查私片的两个真实直接发出。移动后在整表中的位置是 r+d+1。 -/
structure Couple (R : Receipts α) (A : Table) (q d j r m : ℕ) (H g : Addr) : Prop where
  entry : Entry A q d j r m H
  next : r+1 < j
  pos : 0 < H.deg
  level : 0 < g.deg
  left : Band A H r g
  right : Band A H (r+d) (g.map (push q d))
  endL : LastPaid A (r+1) r g
  endR : LastPaid A (r+d+1) (r+d) (g.map (push q d))
  openR : Unfilled R (r+d) (R.name (q+d))

def PrivateRule (R : Receipts α) (A : Table) (q d j : ℕ) :=
  ∀ ⦃r m H g⦄, Couple R A q d j r m H g → Later R A q d j r H →
    Unfilled R r (R.name q) ∧
    (R.packet (r+1) < R.packet (r+d+1) ∨ R.packet (r+1) = R.packet (r+d+1) ∧
      cutTail (R.name q) (R.atRow r H).later ≤ cutTail (R.name (q+d)) (R.atRow (r+d) H).later)

namespace Accounts
variable (c : Accounts R A q d j) (p : Entry A q d j r m H) (t : 0 < H.deg)
include c p t

theorem closed (u : PrivateRule R A q d j) (ih : Later R A q d j r H)
    (k : r+1 < j) (s : Band A H r g) (s' : Band A H (r+d) (g.map (push q d)))
    (a : LastPaid A (r+1) r g) (a' : LastPaid A (r+d+1) (r+d) (g.map (push q d))) :
    Compared R q d r m H := by
  obtain ⟨l,v⟩ := c.rows p t
  have ll := R.mono.monotone p.fromQ
  have vv := R.mono.monotone (Nat.add_le_add_right p.fromQ d)
  by_cases z : (g.map (push q d)).deg = 0 ∨ ¬ Unfilled R (r+d) (R.name (q+d))
  · rw [Compared,v.close p.right s' a' (R.pos _) vv z,Addr.deg_map]
    exact l.ended_le p.left s a (R.pos _) ll
  obtain ⟨d0,v0⟩ := not_or.mp z
  have w := Nat.pos_of_ne_zero d0
  have w' := w
  rw [Addr.deg_map] at w'
  obtain ⟨v1,e⟩ := u (g:=g) (m:=m) ⟨p,k,t,w',s,s',a,a',not_not.mp v0⟩ ih
  rw [Compared,l.opened p.left s a (R.pos _) ll w' v1,
    v.opened p.right s' a' (R.pos _) vv w (not_not.mp v0),Addr.deg_map]
  rcases e with e|⟨e,b⟩
  · exact le_of_lt (List.Lex.rel (mark_strict _ (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,e⟩))))
  rw [e];exact List.cons_le_cons _ b

theorem above (e : H < h) (v : A h (r+d) (r+1+d)) : Compared R q d r m H := by
  obtain ⟨l,u⟩ := c.rows p t
  rw [show r+1+d = r+d+1 by omega] at v
  rw [Compared,u.full_read e v _ (R.pos _)]
  exact (l.bound m (R.pos _)).2

theorem higher (s : Band A H r g) (v : SlotMax A (r+1+d) (r+d) h)
    (y : g.map (push q d) < h) : Compared R q d r m H := by
  have l : H.tip (r+d) 0 ≤ h := by
    have e : H.tip r 0 ≤ g := by
      cases s with
      | mid _ z _ => exact z
      | top => exact (Addr.tip_lt _ _ _).le
    have b := (Addr.strict (pushMono q d)).monotone e
    rw [Addr.map_tip,early_map p.left.paid.1 p.old,push_right p.fromQ] at b
    exact b.trans y.le
  rcases lt_or_ge H h with k|k
  · exact c.above p t k v.bit
  rw [show r+1+d = r+d+1 by omega] at v
  have v' : Band A H (r+d) h := k.eq_or_lt.elim (fun z => by subst h;exact .top v)
    (fun z => .mid v l z)
  obtain ⟨a,b⟩ := c.rows p t
  exact (tier_rise (a.tier p.left s c.pos (R.pos _) (R.mono.monotone p.fromQ))
    (b.tier p.right v' c.pos (R.pos _) (R.mono.monotone (Nat.add_le_add_right p.fromQ d)))
    (Band.rise p s v' y)).le

theorem at_top (w : Forecast A B q d j) (u : PrivateRule R A q d j)
    (ih : Later R A q d j r H) (s : H ≤ g) (v : A g r (r+1)) : Compared R q d r m H := by
  have a := Table.lower v (Table.dest p.left.paid.1) s
  obtain ⟨g',z⟩ := slotMax (show A.BelowCol r (r+1) from ⟨_,a⟩)
  have e := early_map (d:=d) p.left.paid.1 p.old
  rcases (z.high a).eq_or_lt with y|y
  · subst g'
    rcases w.slot_cases p.fromQ p.before z with ⟨_,b,v,k⟩|b
    · exact c.higher p t (.top z) v k
    rw [e] at b
    have k := top_before w p z b
    rw [show r+1+d = r+d+1 by omega] at b
    exact c.closed p t u ih k (.top z) (by rw [e];exact .top b) (top_end p.left z)
      (by rw [e];exact top_end p.right b)
  have h := Addr.strict w.matchAll.strict y
  rw [e] at h
  exact c.above p t h (w.next p.before p.fromQ z.bit)

end Accounts

/-- 沿原生 `Trail` 验证全部直接转交和末档。遇实际私人项方转入 `PrivateRule`。 -/
theorem Accounts.chain (c : Accounts R A q d j) (f : First A q d j) (o : A.Ordered)
    (start : A h q (q+d)) (u : PrivateRule R A q d j) (p : Entry A q d j r m H)
    (t : 0 < H.deg) : Compared R q d r m H := by
  obtain ⟨_,w⟩ := f.forecast
  suffices ∀ N, j ≤ r + N → Compared R q d r m H from this j (by omega)
  intro N
  induction N generalizing r m H with
  | zero => have := p.before;omega
  | succ N aux =>
    intro bound
    have ih : Later R A q d j r H := fun ⦃_ _ _⦄ y _ e a => aux e a (by omega)
    cases w.trail p with
    | pass _ l v s s' X ne a b _ rest =>
      have k : r+1 < j := by
        cases rest with
        | stop z _ => exact z.before
        | pass z => exact z.before
      exact c.direct f o start p t ih l v s s' a b (.inr ⟨rfl,k⟩) ne
    | stop _ endAt =>
      cases endAt with
      | low e =>
        obtain ⟨a,b⟩ := c.rows p t
        rw [Compared,a.low_read e _ (R.pos _)]
        exact (b.bound m (R.pos _)).1
      | full g s v _ => exact c.at_top p t w u ih s v
      | higher g b l v s s' y _ => exact c.higher p t (.mid s l v) s' y
      | strict g l v s s' X Y a b lt _ =>
        exact c.direct f o start p t ih l v s s' a b (.inl lt)
          (fun e => List.not_lt_nil X (e ▸ lt))
      | no_turn g l v s s' a b k =>
        obtain ⟨l',v'⟩ := turn_rise w p l v
        rw [show r+1+d = r+d+1 by omega] at s' b
        exact c.closed p t u ih k (.mid s l v) (.mid s' l' v')
          (no_out p.left s l v a) (no_out p.right s' l' v' b)

/-- (10.6) 在 q 及 z 上分别按本名已截，故两端结余本身有序。 -/
theorem Accounts.first (c : Accounts R A q d j) (f : First A q d j) (o : A.Ordered)
    (start : A h q (q+d)) (u : PrivateRule R A q d j) (p : LastPaid A q m H)
    (t : 0 < H.deg) (miss : ¬ A H q (q+d)) : R.owed q m H ≤ R.owed (q+d) m H := by
  have e := f.entry o p miss
  obtain ⟨a,b⟩ := c.rows e t
  have z := c.chain f o start u e t
  rw [Compared,Receipts.read,Receipts.read,Receipts.owed,Receipts.owed,
    Advance.fixed (R.pos _) a.valid,Advance.fixed (R.pos _) b.valid] at z
  exact z

end
end R5Z.Fee
