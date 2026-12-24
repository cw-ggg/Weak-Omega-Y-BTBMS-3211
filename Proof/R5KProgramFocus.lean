import R5WCodeBase

/-! The actual seed, rightmost route and special-branch marker. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5KProgram
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R5WCode
open Primrec (fst snd const)

theorem pr_stair : Primrec₂ stair := by
  apply Primrec₂.mk
  let nxt := fun z : Nat × Nat => (z.1+1,z.2-1)
  let body := fun z : Nat × Nat => fun b : Expr =>
    if z.2 = 0 then Expr.nil else Expr.nil.snoc (Column.nil.snoc z.1 b)
  refine pr_chain _ Prod.snd nxt body snd
    ((Primrec.succ.comp fst).pair (Primrec.nat_sub.comp snd (const 1))) ?_ ?_
  · exact .mk (Primrec.ite (Primrec.eq.comp (snd.comp fst) (const 0)) (const Expr.nil)
      (pr_snoc.comp (const Expr.nil) (pr_csnoc.comp (const Column.nil) ((fst.comp fst).pair snd))))
  · rintro ⟨k,_|n⟩ b hb
    · rfl
    · rw [hb (Nat.lt_succ_self n)]; rfl

theorem pr_limitChild : Primrec limitChild := by
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (const 0)) (const one)
    (pr_snoc.comp (const one) (pr_csnoc.comp (const Column.nil)
      ((const 1).pair (pr_stair.comp (const 2) (Primrec.nat_sub.comp Primrec.id (const 1))))))).of_eq ?_
  intro n; cases n <;> rfl

def focusTuple : Focus ≃ Nat × Nat × Column × Nat × Bool :=
  ⟨fun p => (p.root,p.tail,p.below,p.level,p.special),
    fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

scoped instance : Primcodable Focus := Primcodable.ofEquiv _ focusTuple

theorem pr_focusTuple : Primrec focusTuple := Primrec.of_equiv (e := focusTuple)

theorem pr_focus {α : Type} [Primcodable α] {r t l : α → Nat} {c : α → Column} {s : α → Bool}
    (hr : Primrec r) (ht : Primrec t) (hc : Primrec c) (hl : Primrec l) (hs : Primrec s) :
    Primrec (fun a => Focus.mk (r a) (t a) (c a) (l a) (s a)) :=
  (Primrec.of_equiv_symm (e := focusTuple)).comp (hr.pair (ht.pair (hc.pair (hl.pair hs))))

theorem pr_root : Primrec Focus.root := fst.comp pr_focusTuple
theorem pr_tail : Primrec Focus.tail := fst.comp (snd.comp pr_focusTuple)
theorem pr_below : Primrec Focus.below := fst.comp (snd.comp (snd.comp pr_focusTuple))
theorem pr_level : Primrec Focus.level := fst.comp (snd.comp (snd.comp (snd.comp pr_focusTuple)))
theorem pr_special : Primrec Focus.special := snd.comp (snd.comp (snd.comp (snd.comp pr_focusTuple)))
theorem pr_above : Primrec above :=
  pr_focus pr_root pr_tail pr_below (Primrec.succ.comp pr_level) pr_special

/-- The updated owner and the last height. Both are total on the two stopping cases. -/
def descent (z : Nat × Expr) : Nat × Expr :=
  (z.1 + (splitE z.2).1.columns.length + 1, (splitC (splitE z.2).2).2.2)

theorem pr_descent : Primrec descent :=
  (Primrec.succ.comp (Primrec.nat_add.comp fst (Primrec.list_length.comp
    (pr_columns.comp (fst.comp (pr_splitE.comp snd)))))).pair
    (snd.comp (snd.comp (pr_splitC.comp (snd.comp (pr_splitE.comp snd)))))

private def marker (z : Nat × Expr) (o : Option Focus) : Option Focus :=
  let c := (splitE z.2).2
  let a := splitC c
  if c = .nil then none else
    o.casesOn (some ⟨a.2.1,(descent z).1,a.1,0,
      decide (0 < z.1 ∧ a.1 = .nil ∧ a.2.2 = .nil ∧ a.2.1 = z.1)⟩) (some ∘ above)

private theorem pr_marker : Primrec₂ marker := by
  apply Primrec₂.mk
  have z := @fst (Nat × Expr) (Option Focus) _ _
  have c := snd.comp (pr_splitE.comp (snd.comp z))
  have a := pr_splitC.comp c
  have k := fst.comp z
  have v := fst.comp (snd.comp a)
  have t := (Primrec.nat_lt.comp (const 0) k).and ((Primrec.eq.comp (fst.comp a)
    (const Column.nil)).and ((Primrec.eq.comp (snd.comp (snd.comp a)) (const Expr.nil)).and
      (Primrec.eq.comp v k)))
  exact Primrec.ite (Primrec.eq.comp c (const Column.nil)) (const none)
    (Primrec.option_casesOn snd (Primrec.option_some.comp (pr_focus v (fst.comp
      (pr_descent.comp z)) (fst.comp a) (const 0) t.decide))
      (.mk (Primrec.option_some.comp (pr_above.comp snd))))

theorem pr_locate : Primrec₂ locate := by
  apply Primrec₂.mk
  refine pr_chain _ (fun z => Encodable.encode z.2) descent marker
    (Primrec.encode.comp snd) pr_descent pr_marker ?_
  rintro ⟨k,_|⟨p,_|⟨c,v,h⟩⟩⟩ b hb
  · rfl
  · rfl
  · rw [hb (lt_height p c v h)]
    simp only [marker, splitE, splitC, descent, reduceCtorEq, if_false, locate]
    cases locate (k + p.columns.length + 1) h <;> rfl

end R5KProgram
