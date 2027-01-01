import R5ZSelfPeakWindow
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZSelfPeak
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO Native Native.Blocks R5ZHZYMountain
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (gen)
local notation "C" => R5PointAnchor.code
variable {s : ZeroY.Expr} {z : RootAddress} {i u r v p n b j : ℕ} {H W : ℕ → Prop} {B D : Cut}

def Charge (s : ZeroY.Expr) (H : ℕ → Prop) (v p r : ℕ) : Prop :=
  r < T s 1 p v ∨ H v ∧ T s 1 v v = T s 1 p v + 1

structure Paid (s : ZeroY.Expr) (H : ℕ → Prop) (B : Cut) : Prop where
  guard : Guard (T s) H (length s)
  cold : Cold (T s) H (length s)
  shape : Shape (C B)
  size : (C B).columns.length = length s
  levels : ∀ {i u v p}, v < length s → Edge s i u v p → i ≤ 2
  low : ∀ {u v p}, v < length s → Edge s 0 u v p → Path (C B) (need s 1 0 u v) v p
  mid : ∀ {u v p}, v < length s → Edge s 1 u v p → ∀ r, Charge s H v p r → Path (C B) (high 1 r) v p
  high : ∀ {u v p}, v < length s → Edge s 2 u v p → ∀ r, Path (C B) (R5ZHZYMountain.high 1 r) v p

theorem payEdge (e : Edge s i u v p) : u < T s i p v :=
  (score_iff (graph s i) (((graph s i).row u).parent_left e).ne).mpr (.direct e)

theorem controller (h : Bad s z) : z.row < T s z.layer z.column (last s) := payEdge (control h)

theorem payRoot (h : Bad s z) (g : Paid s H B) :
    Pay (T s) H (last s) z.column z.layer z.row :=
  ⟨(dim h) ▸ g.guard,h.left,g.levels (by rw [dim h];omega) (control h),controller h⟩

theorem sameMid (h : Bad s z) (g : Paid s H B) (pv : p < v) (vx : v < last s)
    (w : shifted s z b v < length (expand s n)) (f : W (shifted s z b v) ↔ H v)
    (q : Charge (expand s n) W (shifted s z b v) (shifted s z b p) r) : Charge s H v p r := by
  have m := g.guard.M.strict pv (by unfold last at vx;omega)
  rw [Charge,same_score h pv.le vx w,same_score h le_rfl vx w,f] at q
  have a := payRoot h g
  rw [Charge]
  unfold lifted Blocks.raised at q
  split at q
  · next u =>
    have k : z.layer = 2 := by have := u.1.1;have := a.level;omega
    have l := a.paid;rw [k] at l
    have t := (g.guard.M.branch_iff pv.le (by unfold last at vx;omega) u.2).mp u.1
    obtain ⟨d,e⟩ := a.roof a.left (Nat.zero_lt_of_lt l) (u.1.2.1.trans_lt pv) vx.le t.2.2
    exact .inr ⟨e,by have := u.2;omega⟩
  split at q <;> exact q.imp_right (fun t => ⟨t.1,by have := t.2;omega⟩)

theorem aligned (e : Edge s i u v p) (l : j < v) (m : u < T s i j v) : j ≤ p := by
  have a := (score_iff (graph s i) l.ne).mp m
  cases a with
  | direct h => exact le_of_eq (Option.some.inj (h.symm.trans e))
  | step a h => exact a.lt.le.trans_eq (Option.some.inj (h.symm.trans e))

theorem seamParent (h : Bad s z) (g : Paid s H B) (e : Edge s 1 u (last s) p)
    (low : 1 < z.layer ∨ 1 = z.layer ∧ u < z.row) : z.column ≤ p := by
  apply aligned e h.left
  rcases low with k|⟨k,l⟩
  · have a := payRoot h g
    have y := controller h;rw [show z.layer=2 by have := a.level;omega] at y
    have d := a.M.strict (((graph s 1).row u).parent_left e) (Nat.lt_succ_self _)
    have m := payEdge e
    have b := a.base a.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt y)
    have t := (a.cap a.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt y)).1
    omega
  rw [k];exact l.trans (controller h)

def fee (s : ZeroY.Expr) (z : RootAddress) (n : ℕ) :=
  if z.layer = 2 then T s 1 z.column z.column+n else z.row

theorem seamMid (h : Bad s z) (g : Paid s H B) (e : Edge s 1 u (last s) p)
    (low : 1 < z.layer ∨ 1 = z.layer ∧ u < z.row) (bn : b < n)
    (w : shifted s z b (last s) < length (expand s n)) (f : W (shifted s z (b+1) z.column) ↔ H z.column)
    (q : Charge (expand s n) W (shifted s z b (last s)) (shifted s z b p) r) :
    Charge s H (last s) p r ∧ r < fee s z n := by
  have a := payRoot h g
  have cp := seamParent h g e low
  have px := ((graph s 1).row u).parent_left e
  have t : shifted s z b (last s) = shifted s z (b+1) z.column := move_seam a.left _
  have w' := t ▸ w
  have m := same_score (b:=b+1) (i:=1) h le_rfl a.left
    (show shifted s z (b+1) z.column < length (expand s n) from w')
  rw [←t] at f m
  rw [Charge,seam_score h cp px w,f,m] at q
  have ctl := controller h
  rcases low with k|⟨k,_⟩
  · have eq : z.layer = 2 := by have := a.level;omega
    rw [eq] at ctl
    have top := a.top a.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt ctl)
    obtain rfl : p = z.column := by
      by_contra u
      have z' := top.2.2.1 p (lt_of_le_of_ne cp (Ne.symm u)) px
      have d := a.valid.lower (by decide : 0 < 1) (by decide) px (Nat.lt_succ_self _)
        (Nat.zero_lt_of_lt (payEdge e))
      have := a.D.diag (px.trans (Nat.lt_succ_self _));omega
    have d := a.base a.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt ctl)
    have v := a.cap a.left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt ctl)
    refine ⟨.inr ⟨v.2,by rw [d,v.1]⟩,?_⟩
    have l := (q.resolve_right (fun b => top.2.1 b.1)).trans_le (min_le_right _ _)
    rw [lifted,Blocks.raised,d,v.1, Nat.add_sub_cancel_left,Nat.mul_one] at l
    rw [fee,if_pos eq];split at l <;> omega
  rw [←k] at ctl
  simp only [lifted,←k,Score.cap,lt_self_iff_false,if_false,if_true,raised_above _ le_rfl] at q
  rw [fee,←k,if_neg (by decide : ¬1=2)]
  rcases q with q|q
  · exact ⟨.inl (lt_min_iff.mp q).2,(lt_min_iff.mp q).1⟩
  have u := g.cold a.left (by rw [dim h];omega) q.1;omega
end R5ZSelfPeak
