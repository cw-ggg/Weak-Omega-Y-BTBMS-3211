import R5ZRaisedInsideYMove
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

theorem Route.walk (q : Route s t book i j n f g) (p : Moves s t u v r e d k)
    (sync : Sync s t (fun i => num u.val (push r d i)) (fun j => num v.val (push e k j)) i j)
    (same : ∀ a, a < n → num u.val (push r d (f a)) = num v.val (push e k (g a))) (li : r < i) (lj : e < j) :
    Trace book (u.val.take (i+d)) (u.val.drop (i+d)) (v.val.drop (j+k)) := by
  induction q with
  | done =>
    have a := p.left.width;have b := p.right.width;rw [code_n,code_n] at a b
    rw [←a,←b,len,len,List.drop_length,List.drop_length];exact .done _
  | @keep i j n f g eq mark _ rest ih =>
    have w := (rest.lines.2.start.trans (rest.lines.2.mono.monotone (Nat.zero_le _))).trans_eq rest.lines.2.size
    have z : num u.val (push r d i) = num v.val (push e k j) := same 0 (by omega)
    exact p.keep li lj (mark (p.low.trans_lt li)) z w (ih (sync.keep eq z)
      (fun a l => same (a+1) (by omega)) (by omega) (by omega))
  | hole c _ ih =>
    exact p.hole li lj c sync (ih (sync.hole c) same (li.trans c.left.live) (lj.trans c.right.end_lt))

theorem Route.predict (q : Route s t book i j n f g) (p : Moves s t u v r e d k)
    (sync : Sync s t (fun i => num u.val (push r d i)) (fun j => num v.val (push e k j)) i j)
    (same : ∀ a, a < n → num u.val (push r d (f a)) = num v.val (push e k (g a)))
    (l : a < n) (fr : f a = r) (ge : g a = e) :
    Trace book (u.val.take (r+d+1)) (u.val.drop (r+d+1)) (v.val.drop (e+k+1)) := by
  induction q generalizing a with
  | done => omega
  | @keep i j n f g eq _ _ rest ih =>
    have z : num u.val (push r d i) = num v.val (push e k j) := same 0 (by omega)
    have w := sync.keep eq z
    have H : ∀ a, a < n → num u.val (push r d (f a)) = num v.val (push e k (g a)) := fun a l => same (a+1) (by omega)
    cases a with
    | zero =>
      change i = r at fr;change j = e at ge;subst i j
      rw [show r+d+1=r+1+d by omega,show e+k+1=e+1+k by omega]
      exact rest.walk p w H (by omega) (by omega)
    | succ a => exact ih w H (by omega : a < n) fr ge
  | hole c _ ih => exact ih (sync.hole c) same l fr ge

theorem Route.compare (q : Route s t book 0 0 n f g) (a : Grid s n f) (b : Grid t n g)
    (o : Cantor.Named.BookOrder Cantor.Codec.words Cantor.Y book) (h : Input s) (h' : Input t)
    (r₀ : 2 ≤ r) (d₀ : 0 < d) (l : r+d < n) (y : f (r+d) = f r+k) (z : g (r+d) = g r+e)
    (pu : Prediction (code s) (code u) (f r) k) (pv : Prediction (code t) (code v) (g r) e) :
    u.val < s.val ↔ v.val < t.val := by
  have fr := r₀.trans (a.mono.le_apply (x:=r))
  have gr := r₀.trans (b.mono.le_apply (x:=r))
  have hit := q.kept l
  rw [y,z] at hit
  have moves : Moves s t u v (f r) (g r) k e := ⟨h,h',pu,pv,fr,gr,hit.2.1 (by have := pu.pos;omega)⟩
  have p := q.predict moves (by intro a b x y z;omega) (q.pred_digits a b d₀ l y z pu pv)
    (show r < n by omega) rfl rfl
  rw [pred_pre pu] at p
  rw [pred_tail pu,pred_tail pv]
  exact p.order o (hit.2.2 (by omega))

/-- 由装后失败定位两个保留点，在原词重建同一返回并反传失败。 -/
theorem Route.transfer (q : Route s t book 0 0 n f g) (a : Grid s n f) (b : Grid t n g) (one : g 1 = 1)
    (o : Cantor.Named.BookOrder Cantor.Codec.words Cantor.Y book) (h : Input s) (h' : Input t)
    (safe : Failure.Local (code s) 2) (l : 2 ≤ i) (u₀ : (code t) second 1 i)
    (v₀ : (code t) second 1 (i+k)) (y : (code t).Over i k j) : False := by
  obtain ⟨r,rn,gr⟩ := q.locate h'.strong.toThin (Nat.zero_le _) u₀
  obtain ⟨x,xn,gx⟩ := q.locate h'.strong.toThin (Nat.zero_le _) v₀
  have r₀ : 2 ≤ r := b.mono.lt_iff_lt.mp (by rw [one,gr];exact l : g 1 < g r)
  have w := y.width
  have rx := b.mono.lt_iff_lt.mp (show g r < g x by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le rx.le
  have rr := a.mono rx
  obtain ⟨L,fl⟩ := Nat.exists_eq_add_of_le rr.le
  obtain ⟨_,left,right⟩ := q.common a b
  have ret : (code t).Return (g r) (g (r+d)) := by rw [gr,gx];exact R5Z.Thin.over_return y
  have old := left.forward (right.back rn xn ret)
  have end₀ := (a.mono xn).trans_eq (a.size.trans (code_n _).symm)
  rw [fl] at old end₀
  obtain ⟨u,pu⟩ := prediction (code_order _) (by omega : 0 < L) end₀ old
  obtain ⟨v,pv⟩ := prediction (code_order _) y.width (bound v₀) (R5Z.Thin.over_return y)
  have bad := pv.fails.mp ⟨_,y⟩
  rw [←gr] at pv
  have cmp := q.compare a b o h h' r₀ (by omega) xn fl (by omega) pu pv
  obtain ⟨_,over⟩ := pu.fails.mpr (cmp.mpr bad)
  exact safe (r₀.trans a.mono.le_apply) over

end R5ZRaisedInsideY
