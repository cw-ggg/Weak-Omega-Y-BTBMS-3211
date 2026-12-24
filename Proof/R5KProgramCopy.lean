import R5WCodeTree
import R5KProgramFocus

/-! Replacement and two-cursor search on the one-based raw syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R5KProgram
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R5WCode
open Primrec (fst snd const)

theorem pr_lt : PrimrecRel ExprLt :=
  Primrec.eq.comp (pr_cmp.comp fst snd) (const Ordering.lt)

abbrev Copy := (Nat × Nat) × List Column × Nat × Expr

private def lowerCopy (a : Copy) : Copy :=
  (a.1,a.2.1,a.2.2.1-1,(splitC (splitE a.2.2.2).2).2.2)

private def copyStep (a : Copy) (b : Expr) : Expr :=
  let p := splitE a.2.2.2
  let c := splitC p.2
  let y := Raw.raise a.1.1 a.1.2 p.1
  if a.2.2.2 = .nil then .nil
  else if a.2.2.1 = 0 then Expr.ofColumns (y.columns ++ a.2.1)
  else y.snoc (if p.2 = .nil then .nil else
    (raiseColumn a.1.1 a.1.2 c.1).snoc (bump a.1.1 a.1.2 c.2.1) b)

theorem pr_replace : Primrec (fun a : Copy => Raw.replace a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) := by
  refine pr_chain _ (fun a => a.2.2.1) lowerCopy copyStep (fst.comp (snd.comp snd)) ?_ ?_ ?_
  · exact fst.pair ((fst.comp snd).pair ((Primrec.nat_sub.comp (fst.comp (snd.comp snd))
      (const 1)).pair (snd.comp (snd.comp (pr_splitC.comp (snd.comp
        (pr_splitE.comp (snd.comp (snd.comp snd)))))))))
  · apply Primrec₂.mk
    have a := @fst Copy Expr _ _
    have d := fst.comp a
    have x := snd.comp (snd.comp (snd.comp a))
    have p := pr_splitE.comp x
    have c := pr_splitC.comp (snd.comp p)
    have y := pr_raise.comp d (fst.comp p)
    have last := pr_csnoc.comp (pr_raiseColumn.comp d (fst.comp c))
      ((pr_bump.comp d (fst.comp (snd.comp c))).pair snd)
    exact Primrec.ite (Primrec.eq.comp x (const Expr.nil)) (const Expr.nil)
      (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp (snd.comp a))) (const 0))
        (pr_ofColumns.comp (Primrec.list_append.comp (pr_columns.comp y) (fst.comp (snd.comp a))))
        (pr_snoc.comp y (Primrec.ite (Primrec.eq.comp (snd.comp p) (const Column.nil))
          (const Column.nil) last)))
  · rintro ⟨⟨r,n⟩,fresh,k,_|⟨p,c⟩⟩ b hb
    · cases k <;> rfl
    · cases k with
      | zero => rfl
      | succ k => rw [hb (Nat.lt_succ_self k)]; cases c <;> rfl

abbrev Scan := (Nat × Nat) × List Entry × List Entry

private def remaining (z : Scan) := z.2.1.length + z.2.2.length

private def advance (z : Scan) : Scan :=
  let x := (z.2.1.head?.getD (0,.nil)).2
  let y := (z.2.2.head?.getD (0,.nil)).2
  let o := TBMS.Native.cmp (Raw.raise z.1.1 z.1.2 x) y
  (z.1,(if o = .gt then z.2.1 else z.2.1.tail),(if o = .lt then z.2.2 else z.2.2.tail))

private def scanStep (z : Scan) (out : List Entry) :=
  if z.2.1 = [] ∨ z.2.2 = [] then z.2.1 else out

theorem pr_retain : Primrec (fun z : Scan => retain z.1.1 z.1.2 z.2.1 z.2.2) := by
  refine pr_chain _ remaining advance scanStep (Primrec.nat_add.comp
    (Primrec.list_length.comp (fst.comp snd)) (Primrec.list_length.comp (snd.comp snd))) ?_ ?_ ?_
  · have a := @Primrec.id Scan _
    have x := fst.comp (snd.comp a)
    have y := snd.comp (snd.comp a)
    have l := snd.comp (Primrec.option_getD.comp (Primrec.list_head?.comp x) (const (0,Expr.nil)))
    have r := snd.comp (Primrec.option_getD.comp (Primrec.list_head?.comp y) (const (0,Expr.nil)))
    have o := pr_cmp.comp (pr_raise.comp (fst.comp a) l) r
    exact fst.pair ((Primrec.ite (Primrec.eq.comp o (const Ordering.gt)) x
      (Primrec.list_tail.comp x)).pair
      (Primrec.ite (Primrec.eq.comp o (const Ordering.lt)) y (Primrec.list_tail.comp y)))
  · apply Primrec₂.mk
    exact Primrec.ite ((Primrec.eq.comp (fst.comp (snd.comp fst)) (const [])).or
      (Primrec.eq.comp (snd.comp (snd.comp fst)) (const []))) (fst.comp (snd.comp fst)) snd
  · rintro ⟨⟨r,n⟩,xs,ys⟩ b hb
    cases xs with
    | nil => simp [scanStep,retain]
    | cons x xs =>
      cases ys with
      | nil => simp [scanStep,retain]
      | cons y ys =>
        rw [retain]
        cases h : TBMS.Native.cmp (Raw.raise r n x.2) y.2 <;>
          simp [remaining,advance,scanStep,h] at hb ⊢ <;> first | exact hb | exact hb (by omega)

end R5KProgram
