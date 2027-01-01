import R5ZHistPrefixDomain
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

open R5Z.HistStart.Bare

theorem ladderRaw (ear : Earlier A.length b) (h : Ladder A.length n R) (k : KeyOK A.length s) : Raw A b (forest R) s := by
  intro P U V d
  have slot := h.slot d.layout
  have f := first_crown k.2.2 k.2.1 b P
  rw [slot.1] at f
  have len : A.length+P.length = A.length := Option.some.inj f
  obtain rfl := List.eq_nil_of_length_eq_zero (show P.length = 0 by omega)
  have eq : s = Bare.fee (n+3) := (reply_first ear _ k.2.2).symm.trans
    ((congrArg (firstBill A.length) slot.1).trans (bill_eq _ _))
  subst s
  obtain ⟨j,x,u⟩ := port_exists (key_fee (A.length+1) n)
  refine ⟨fun _ _ _ => empty_fixed _ _,j,x,u,?_⟩
  have tail : Ladder (A.length+1) (n+1) U := slot.2
  rw [List.length_nil,Nat.add_zero,tail.all_high,tail.stops j x u];exact le_rfl

theorem ladderStep (h : Ladder 0 n R) (eq : t.before = forest R) (w : Write [] [] t) :
    Ladder 0 (n+1) (t.result 0).cols ∧ Ladder 1 (n+1) t.read.cols := by
  have k : KeyOK 0 t.fee := ⟨w.key.2.1,w.key.2.2,w.key.1⟩
  have f := w.read
  rw [eq] at f
  have y := h.only k f.matched
  have l : 1 < R.length := by
    by_contra! l
    have u := attempted (h.idle l k)
    rw [← eq] at u;exact idle_no_write u w
  obtain ⟨a,step,record⟩ := h.tick l
  have u := attempted step
  have tick : Tick [] [] (forest R) (Bare.fee (n+3)) (some t) := .grow eq y w
  obtain rfl := Option.some.inj (u.unique tick (by
    rintro v e;obtain rfl := Option.some.inj e;simpa only [List.length_nil,HistRun.unpack] using record.shape.good.1))
  refine ⟨by rw [record.next];exact record.shape,?_⟩
  rw [y] at f
  cases h with
  | nil => contradiction
  | step tail => rw [(f.same tail.read).2.2];exact tail
end R5Z.HistPrefix
