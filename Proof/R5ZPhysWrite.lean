import R5ZPhysSettle

/-! 将实际试收接入唯一数字与前缀续写。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc code code_order snoc len)
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.OY.Physical (tag Word)
variable {E : Forest} {c : ColAddr} {S : Stack} {q : ℕ}
  {fee : ℕ → Addr → Key} {s : Expr} {w : 0 < len s}

theorem from_credit (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) fee S)
    (a : (parents E c)[0]? = some q)
    (d : Charged (code s) fee S.length (fun _ => True) q (tokens (row E c))) :
    ∃ m, Output s w fee (tokens (row E c)) m := by
  obtain ⟨h,L,X,_,r,u,g⟩ := d
  have l := (parent_lt (std_inL std).1 a).trans_eq atS.len.symm
  have t := (OY.Physical.decode_sound u).2
  have plan : OY.Physical.Plan (code s) S.length (OY.Physical.fill (code s) q h L) :=
    .inr ⟨q,h,L,l,r,(native_entry std atS old a t g).entry (r.core (code_order s) l).1,rfl⟩
  rw [width] at plan t
  obtain ⟨m,y,_⟩ := (OY.Physical.plan_digit w).mp plan
  exact ⟨m,_,by rw [Word,y];exact t,g⟩

theorem settle_digit (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) fee S)
    (full : FullHigh fee) (graded : Graded E c) (check : Checks (code s) fee S E c) :
    ∃ m, Output s w fee (tokens (row E c)) m := by
  cases e : row E c with
  | nil =>
    rw [← e];exact (append_digit w std atS width old (.inl e)).exists
  | cons v R =>
    obtain ⟨q,a⟩ := v
    have z : (parents E c)[0]? = some q := by rw [← parent_row,e];rfl
    rw [← e]
    apply from_credit w std atS width old z
    have y := (parent_lt (std_inL std).1 z).trans_eq atS.len.symm
    have p : Seen (code s) fee (tokens (row E c)) (fun _ => True) (tag q a :: tokens R) := by
      rw [e];exact .start
    rw [e]
    exact settle std atS old (code_order s) full graded check y (fun ⦃_ _⦄ _ _ => trivial)
      ⟨_,Loc.head q 0 _,trivial⟩ p

/-- `append_priced` 的同一结论。用本列真实最低行试收与严格路径上的旧价检验
    代替整个 `Readable`，同时消去原 `Allocation.step` 的全栈窗口。 -/
theorem append_local (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) fee S)
    (full : FullHigh fee) (graded : Graded E c) (check : Checks (code s) fee S E c) :
    ∃! m, Output s w fee (tokens (row E c)) m ∧
      Previous (code (snoc s w m)) fee (S ++ [raw E c]) := by
  obtain ⟨m,d⟩ := settle_digit w std atS width old full graded check
  refine ⟨m,⟨d,extend_priced width old ?_⟩,fun _ a => a.1.unique d⟩
  rw [atS.len];exact d

end R5Z.Phys
