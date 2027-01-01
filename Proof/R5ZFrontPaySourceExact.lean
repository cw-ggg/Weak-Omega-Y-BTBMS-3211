import R5ZFrontPaySourcePhysical
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

/-- Failure of a numeric comparison produces a strict rise already at
    the current column. No choice of prices can repair this rise. -/
theorem rise {a b : Grant} (v : 2 ≤ q) (l : q ≤ i) (p : 0 < d) (bad : ¬ Allowed q i a b) :
    (a.emit i).map (moved q d) < b.emit (i+d) := by
  have name := OneY.Normalization.push_right d l
  have own (m : ℕ) : moved q d (entry i (Table.bare i m)) = entry (i+d) (Table.bare (i+d) m) := by
    simp [moved,entry,Table.bare,Addr.map,name]
  have pub : moved q d (entry i publicRow) = entry (i+d) (Table.bare (push q d 2) 0) := by
    simp [moved,entry,publicRow,Table.bare,Addr.map,name]
  cases a with
  | own n =>
    cases b with
    | back _ => exact (bad trivial).elim
    | own m =>
      simp only [Grant.emit,List.map_cons,own]
      exact List.cons_lt_cons_iff.mpr (.inl (Prod.Lex.right _ (bare_mono _ (lt_of_not_ge bad))))
  | back n =>
    cases b with
    | own m =>
      have z : Table.bare (push q d 2) 0 < Table.bare (i+d) m := by
        rcases v.eq_or_lt with rfl|h
        · rw [OneY.Normalization.push_right d le_rfl]
          rcases l.eq_or_lt with rfl|t
          · exact bare_mono _ (Nat.pos_of_ne_zero fun e => bad ⟨rfl,rfl,e⟩)
          exact Addr.tip_left .sky (by omega) _ _
        rw [show push q d 2 = 2 by simp [push,h]]
        exact Addr.tip_left .sky (by omega) _ _
      cases n <;> simp only [Grant.emit,List.map_cons,pub] <;>
        exact List.cons_lt_cons_iff.mpr (.inl (Prod.Lex.right _ z))
    | back m =>
      have u : 2 < q := v.lt_of_ne fun e => bad (.inl e.symm)
      have y : n < m := lt_of_not_ge fun t => bad (.inr t)
      have fixed : push q d 2 = 2 := by simp [push,u]
      have head : moved q d (entry i publicRow) = entry (i+d) publicRow := by rw [pub,fixed];rfl
      have tail (t : ℕ) : moved q d (entry 2 (Table.bare 2 t)) = entry 2 (Table.bare 2 t) := by
        simp [moved,entry,Table.bare,Addr.map,fixed]
      cases m with
      | zero => omega
      | succ m =>
        cases n <;> simp only [Grant.emit,List.map_cons,List.map_nil,head,tail]
        · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,List.nil_lt_cons _ _⟩)
        exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,List.cons_lt_cons_iff.mpr
          (.inl (Prod.Lex.right _ (bare_mono _ y)))⟩)

namespace Run
variable {f : ℕ → Grant} (r : Run A f)
include r in
theorem checks (o : A.Ordered) (h : Failure.Local A 2) : Checks A f := by
  intro q d g i u l _ k a
  have z := u.base
  have p := u.last.earlier
  have v := Table.bound k.choose_spec
  by_contra bad
  apply h z (k:=i+1) (L:=d)
  refine (over_iff o u.last.eq.symm (by omega)).mpr ⟨by omega,v,fun _ y t => record_slide a y t,?_⟩
  rw [r.rows (z.trans l) (by omega),show i+1+d=i+d+1 by omega,r.rows (by omega) (by omega)]
  exact rise z l (by omega) bad

variable {u : Expr} {W : Cantor.Weak.Word} (w : Written u W) (s : Run (code u) f)
include w s

theorem local_of_retreat (p : R5ZFrontYReturn.Retreat u) : Failure.Local (code u) 2 := by
  apply (R5ZFrontYReturn.local_iff w p).mpr
  intro d l
  exact (public_lt.not_ge (l.top.high (s.pub (relative w.input.first) (code_order _) l.last.earlier
    (Table.bound l.top.bit)))).elim

theorem payments_iff : Payments u ↔ Checks (code u) f :=
  ⟨fun p => s.checks (code_order _) (s.local_of_retreat w (retreat w p)),
    fun c => s.checked_payments (relative w.input.first) (code_order _) c rfl⟩

theorem visible_iff : R5ZRenameY.Visible W ↔ Checks (code u) f := by
  rw [R5ZFrontYReturn.visible_local w]
  exact ⟨s.checks (code_order _),fun c => s.local_of_retreat w (retreat w ((s.payments_iff w).mpr c))⟩

open R5Z.Cantor.Queries.LiftRun.Frontier (OutY)

theorem out_iff (P : R5ZTipDepth.Machine BTBMS.Forest Cantor.Weak.Word) (x : BTBMS.Forest) :
    OutY P x W ↔ Checks (code u) f := by
  constructor
  · rintro ⟨v,h,_,a⟩
    obtain rfl : u = v := Subtype.ext (w.eq.trans h.eq.symm)
    exact s.checks (code_order _) (s.local_of_retreat w a)
  exact fun c => ⟨u,w,s.entries (relative w.input.first) (code_order _) rfl _,retreat w ((s.payments_iff w).mpr c)⟩

end Run
end R5ZFrontPaySource
