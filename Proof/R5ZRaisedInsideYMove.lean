import R5ZRaisedInsideYGrid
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

theorem mark_copy (p : Prediction (code s) (code u) r d) (l : 2 ≤ r)
    (h : (code s) second 2 (r+d)) (a : (code s) second 2 i) : (code u) second 2 (push r d i) := by
  rcases lt_or_ge i r with y|y
  · rw [push_left y];exact (p.pre (by omega : i < r+d+1)).mpr a
  have v := p.slide.carry (bound a) a
  rw [show second.map (push r d) = second by unfold second Table.bare;simp [Addr.map,push_left (by omega : 1 < r)]] at v
  rcases l.eq_or_lt with rfl|l
  · rw [push_at] at v;exact Table.trans ((p.pre (Nat.lt_succ_self _)).mpr h) v
  rwa [push_left l] at v

theorem high_mark (h : Input s) (a : (code s) second 2 i) : 7 ≤ num s.val i := by
  have l := lt a
  have w := (bound a).trans_eq (code_n _)
  obtain ⟨b,c⟩ := get_child h.strong.toThin (by omega) w
  have b₀ : 2 ≤ b := le_of_not_gt fun v => c.last v (touch a)
  have j := h.strong.high b₀ (c.path.lt.trans w);rw [←val_num (c.path.lt.trans w)] at j
  have := second_high h a c;omega

structure Moves (s t u v : Expr) (r e d k : ℕ) : Prop where
  src : Input s
  tgt : Input t
  left : Prediction (code s) (code u) r d
  right : Prediction (code t) (code v) e k
  low : 2 ≤ r
  low' : 2 ≤ e
  endmark : (code s) second 2 (r+d)

/-- 截口前仍有后代的等值祖先，按两套预测搬移后数字仍相等。 -/
def Sync (s t : Expr) (F H : ℕ → ℕ) (i j : ℕ) : Prop :=
  ∀ ⦃a b x y⦄, a < i → b < j → i ≤ x → j ≤ y → (code s).Touch a x → (code t).Touch b y →
    num s.val a = num t.val b → F a = H b

variable {F H : ℕ → ℕ}

theorem Sync.keep (q : Sync s t F H i j) (eq : num s.val i = num t.val j) (h : F i = H j) :
    Sync s t F H (i+1) (j+1) := by
  intro a b x y c d l r u v e
  rcases (Nat.le_of_lt_succ c).eq_or_lt with rfl|c <;> rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|d
  · exact h
  · have := larger ((code_order _).interval v d (by omega : j ≤ y));omega
  · have := larger ((code_order _).interval u c (by omega : i ≤ x));omega
  exact q c d (by omega) (by omega) u v e

theorem Sync.hole (q : Sync s t F H i j) (c : Parcel s t book i j x y b a ds w z) : Sync s t F H x y := by
  intro c₀ d₀ x₀ y₀ g h m n u v
  exact q (lt_of_not_ge (fun l => c.left.free l g m u)) (lt_of_not_ge (fun l => grip_free c.right l h n v))
    (c.left.live.le.trans m) (c.right.end_lt.le.trans n) u v


theorem Moves.keep (p : Moves s t u v r e d k) (l : r < i) (l' : e < j)
    (a : (code s) second 2 i) (eq : num u.val (push r d i) = num v.val (push e k j)) (w : j < len t)
    (rest : Trace book (u.val.take (i+1+d)) (u.val.drop (i+1+d)) (v.val.drop (j+1+k))) :
    Trace book (u.val.take (i+d)) (u.val.drop (i+d)) (v.val.drop (j+k)) := by
  have h := predict_input p.src p.left p.low
  have bit := mark_copy p.left p.low p.endmark a
  rw [push_right l.le] at eq bit;rw [push_right l'.le] at eq
  have y := (bound bit).trans_eq (code_n _)
  have z := p.right.width;rw [code_n,code_n] at z
  obtain ⟨b,c⟩ := get_child h.strong.toThin (by have := p.low;omega) y
  rw [List.drop_eq_getElem_cons y,List.drop_eq_getElem_cons (by omega : j+k < len v),←val_num y,←val_num (by omega : j+k < len v),←eq]
  rw [show i+1+d=i+d+1 by omega,show j+1+k=j+k+1 by omega,List.take_succ_eq_append_getElem y,←val_num y] at rest
  exact .keep (child_owner h c (lt bit)) (second_high h bit c) rest

theorem Moves.hole (p : Moves s t u v r e d k) (l : r < i) (l' : e < j)
    (c : Parcel s t book i j x y b a ds w z) (q : Sync s t (fun i => num u.val (push r d i)) (fun j => num v.val (push e k j)) i j)
    (rest : Trace book (u.val.take (x+d)) (u.val.drop (x+d)) (v.val.drop (y+k))) :
    Trace book (u.val.take (i+d)) (u.val.drop (i+d)) (v.val.drop (j+k)) := by
  have h := predict_input p.src p.left p.low
  have g := c.left
  have f := c.right
  have hi := high_mark h (mark_copy p.left p.low p.endmark c.marked)
  have eq : num u.val (push r d b) = num v.val (push e k a) :=
    q g.first.path.lt f.peak.left le_rfl le_rfl g.first.path (touch f.peak.bit) c.eq
  have left := c.move p.left p.low l hi
  have right := f.piece p.tgt.strong.toThin p.right (by have := p.low';omega) l' c.old
  have rstop := (f.copy p.right (by have := p.low';omega) l').stop
  rw [←eq] at right rstop
  have lstop := stop_copy p.left (g.first.path.lt.trans g.live) (l.trans g.live) g.exit
    (g.hold _ (by have := g.live;omega) (by have := g.live;omega))
  have v₀ : R5ZZoneYRun.Valid true (num u.val (push r d b)) ds w := by
    refine ⟨c.valid.pieces,c.valid.plain,c.valid.point,?_⟩
    intro y f;exact c.valid.live y ((empty_iff c.valid.point _).mpr ((empty_iff c.valid.point _).mp f))
  have o := child_owner h (copy_child p.left g.first l) (by have := p.low;omega)
  obtain ⟨tail,j₀⟩ := v₀.data.2.1
  have ix := Nat.add_le_add_right g.live.le d
  have jy := Nat.add_le_add_right f.end_lt.le k
  have first : u.val = u.val.take (i+d) ++ leading (num u.val (push r d b)) ds :: (tail ++ u.val.drop (x+d)) := by
    conv => lhs;rw [←List.take_append_drop (i+d) u.val,split_part ix,left,j₀,List.cons_append]
  have t₀ := at_append first
  rw [List.length_take,min_eq_left (((copy_child p.left g.first l).path.bound.trans_eq (code_n _)).le)] at t₀
  rw [t₀] at o
  rw [split_part ix,split_part jy,left,right]
  apply Trace.hole c.paid hi v₀ o lstop rstop
  rw [←left,split_pre ix];exact rest

end R5ZRaisedInsideY
