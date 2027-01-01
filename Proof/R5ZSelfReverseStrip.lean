import R5ZSelfPeak
/-! 在同宽普通行的第一次降价后，仍保留全部低于 `[S,e]` 的路径。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfReverse
open R5ZHZYMountain
open R5ZSelfWindow (line active slots)
open R5ZSelfPeak (lengthLine size starts payRoot fee tariff)
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open OneY OneY.Numeric OneY.Normalization
local notation "C" => R5PointAnchor.code
local notation "Y" => R5ZSelfPeak.row
local notation "L" => R5ZSelfWindow.line
noncomputable section

def slim (n : ℕ) := child (L n) 1

theorem slim_code (n : ℕ) : C (slim n) = (R4Validity.enc (R5ZSelfRank.array n)).snoc
    (physical (n+1) (R5ZHZYMountain.line 0 1 n)) := by
  rw [slim,R5PointAnchor.code,slots,R5ZSelfWindow.strip,R5ZSelfWindow.append,←line_code];rfl

theorem slim_length (n : ℕ) : (C (slim n)).columns.length = n+2 := by
  rw [slim_code,TBMS.Native.Expr.columns,List.length_append,R5ZSelfWindow.width];rfl

theorem same (n : ℕ) : R5ZHZYCut.Shared (C (L n)) (C (slim n)) (n+1) := by
  intro i l
  rw [slim_code,R5ZSelfWindow.cutCode,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,
    List.getElem?_append_left (by rwa [R5ZSelfWindow.width]),
    List.getElem?_append_left (by rwa [R5ZSelfWindow.width])]

theorem terminal (n : ℕ) : (C (slim n)).columns[n+1]? = some (physical (n+1) (R5ZHZYMountain.line 0 1 n)) := by
  rw [slim_code,TBMS.Native.Expr.columns]
  exact (R5ZSelfWindow.width n) ▸ List.getElem?_concat_length

theorem shape (n : ℕ) : Shape (C (slim n)) := by
  intro u D h
  have b := (List.getElem?_eq_some_iff.mp h).1
  rw [slim_length] at b
  rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|l
  · exact ⟨_,line_read 0 1 n,Option.some.inj (h.symm.trans (terminal n))⟩
  rw [same n u l] at h;exact R5ZSelfPeak.board n _ _ h

theorem carry {n p : ℕ} {v : Word} (l : v ≤ high 1 1) (h : Path (C (L n)) v (n+1) p) :
    Path (C (slim n)) v (n+1) p := by
  rcases (R5ZHZYCut.path_le (R5ZHZYCut.route_iff.mp h)).eq_or_lt with rfl|q
  · exact .refl
  have a : Path (C (slim n)) (high 1 1) (n+1) n := .single ⟨_,line_read 0 1 n,terminal n,hit ..⟩
  have t : Path (C (L n)) [S,R5ZHZYCut.w] n p := R5ZSelfPeak.connect (by omega) (by omega)
  have f : high 1 1 ≤ [S,R5ZHZYCut.w] := (List.cons_lt_cons_self.mpr (R5ZHZYCut.smallTail 1 R5ZHZYCut.ew)).le
  exact (weaken a l).trans (weaken (R5ZHZYCut.route_iff.mpr ((same n).path (Nat.lt_succ_self _)
    (R5ZHZYCut.route_iff.mp t))) (l.trans f))

theorem lastY (n : ℕ) : last (Y n) = n+3+1 := by rw [last,size];omega

theorem cheap {n : ℕ} {z : RootAddress} (h : Bad (Y n) z) (j : ℕ) :
    tariff (Y n) z j ≤ high 1 1 := by
  have a := payRoot h (starts n)
  have pos := a.paid
  have w : last (Y n) < length (Y n) := by rw [lastY,size];omega
  have lim : z.layer < 2 := by
    by_contra! e
    rw [show z.layer = 2 by have := a.level;omega] at pos
    have e := (R5ZSelfPeak.baseHigh w a.left (Nat.zero_lt_of_lt pos)).1
    rw [lastY] at e;omega
  rw [tariff]
  split
  · exact (low (by decide : 0 < 1) _ _).le
  next e =>
    have t := a.M.strict a.left (Nat.lt_succ_self _)
    rw [show z.layer = 1 by omega] at pos
    rw [R5ZSelfPeak.Mdiag w] at t
    rw [fee,if_neg lim.ne]
    rcases (show z.row ≤ 1 by omega).eq_or_lt with f|f
    · rw [f]
    exact (high_strict 1 f).le
end
end R5ZSelfReverse
