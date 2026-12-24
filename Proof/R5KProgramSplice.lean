import R5KProgramCopy
import R5KProgramRun

/-! Both ordinary branches with their actual displacement and continuation depth. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R5KProgram
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R5WCode
open Primrec (fst snd const)

private theorem pr_high : Primrec₂ (fun d : Nat × Nat => fun x : Entry =>
    (x.1, Raw.raise d.1 d.2 x.2)) :=
  .mk ((fst.comp snd).pair (pr_raise.comp fst (snd.comp snd)))

private theorem pr_raised : Primrec₂ (fun d : Nat × Nat => Raw.raised d.1 d.2) :=
  .mk ((pr_bump.comp fst (fst.comp snd)).pair (pr_raise.comp fst (snd.comp snd)))

abbrev Insert := (Nat × Nat) × Nat × List Column × List Entry

theorem pr_insert : Primrec (fun z : Insert => insertHigh z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2) := by
  have z := @Primrec.id Insert _
  have d := fst.comp z
  have col := pr_ofEntries.comp (snd.comp (snd.comp (snd.comp z)))
  have c := pr_splitC.comp col
  have init := Primrec.list_map (pr_entries.comp (fst.comp c)) (pr_high.comp (d.comp fst) snd).to₂
  have last := (fst.comp (snd.comp c)).pair (pr_replace.comp (d.pair
    ((fst.comp (snd.comp (snd.comp z))).pair
      ((Primrec.nat_sub.comp (fst.comp (snd.comp z)) (const 1)).pair (snd.comp (snd.comp c))))))
  refine (Primrec.ite (Primrec.eq.comp col (const Column.nil)) (const [])
    (Primrec.list_concat.comp init last)).of_eq ?_
  rintro ⟨⟨r,n⟩,depth,fresh,s⟩
  simp only [id, insertHigh]
  cases Column.ofEntries s <;> rfl

abbrev Block := Focus × Expr × List Entry
abbrev LoopState := Block × Nat × Nat

private theorem pr_prepend : Primrec₂ (fun z : Block × Nat =>
    Raw.prepend z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  apply Primrec₂.mk
  have z := @fst (Block × Nat) (List Column) _ _
  have p := fst.comp (fst.comp z)
  have after := fst.comp (snd.comp (fst.comp z))
  have s := snd.comp (snd.comp (fst.comp z))
  have j := snd.comp z
  have r := pr_root.comp p
  have m := Primrec.nat_sub.comp (pr_tail.comp p) r
  have d := r.pair (Primrec.nat_mul.comp (Primrec.succ.comp j) m)
  have lo := r.pair (Primrec.nat_mul.comp j m)
  have low := Primrec.list_map (pr_entries.comp (pr_below.comp p))
    (pr_raised.comp (lo.comp fst) snd).to₂
  have h := pr_insert.comp (d.pair ((pr_level.comp p).pair (snd.pair s)))
  have high := Primrec.list_map s (pr_high.comp (d.comp fst) snd).to₂
  have body := pr_replace.comp (d.pair (snd.pair ((pr_level.comp p).pair after)))
  exact Primrec.ite (Primrec.eq.comp after (const Expr.nil))
    (Primrec.list_cons.comp (pr_ofEntries.comp (Primrec.list_append.comp low h)) (const []))
    (Primrec.list_cons.comp (pr_ofEntries.comp (Primrec.list_append.comp low high))
      (pr_columns.comp body))

theorem pr_loop : Primrec (fun z : LoopState =>
    Raw.loop z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  let nxt := fun z : LoopState => (z.1,z.2.1+1,z.2.2-1)
  let step := fun z : LoopState => fun b : List Column =>
    if z.2.2 = 0 then [] else Raw.prepend z.1.1 z.1.2.1 z.1.2.2 z.2.1 b
  refine pr_chain _ (fun z => z.2.2) nxt step (snd.comp snd)
    (fst.pair ((Primrec.succ.comp (fst.comp snd)).pair
      (Primrec.nat_sub.comp (snd.comp snd) (const 1)))) ?_ ?_
  · have a := @fst LoopState (List Column) _ _
    have t := pr_prepend.comp ((fst.comp a).pair (fst.comp (snd.comp a))) snd
    exact .mk (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp a)) (const 0)) (const []) t)
  · rintro ⟨a,j,_|n⟩ b hb
    · rfl
    · rw [hb (Nat.lt_succ_self n)]; rfl

theorem pr_splice : Primrec atRoot := by
  have z := @Primrec.id Terminal _
  have k := fst.comp z
  have b := fst.comp (snd.comp z)
  have p := fst.comp (snd.comp (snd.comp z))
  have n := snd.comp (snd.comp (snd.comp z))
  have r := pr_root.comp p
  have t := pr_tail.comp p
  have l := pr_columns.comp b
  have bad := (Primrec.nat_le.comp r k).or
    ((Primrec.nat_lt.comp (Primrec.nat_add.comp k (Primrec.list_length.comp l)) r).or
      (Primrec.nat_le.comp t r))
  have delta := Primrec.nat_sub.comp r k
  have c := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp l (Primrec.nat_sub.comp delta (const 1))) (const Column.nil)
  have s := pr_retain.comp ((r.pair (Primrec.nat_sub.comp t r)).pair
    ((pr_entries.comp c).pair (pr_entries.comp (pr_below.comp p))))
  have a := pr_ofColumns.comp (Primrec.list_drop.comp delta l)
  have stop := (Primrec.nat_lt.comp (const 0) n).and
    ((Primrec.eq.comp a (const Expr.nil)).and (Primrec.eq.comp s (const [])))
  have fresh := pr_loop.comp ((p.pair (a.pair s)).pair ((const 0).pair n))
  have done := pr_replace.comp ((const (0,0)).pair (fresh.pair ((pr_level.comp p).pair b)))
  exact Primrec.ite bad (const none) (Primrec.ite stop (const none) (Primrec.option_some.comp done))
end R5KProgram
