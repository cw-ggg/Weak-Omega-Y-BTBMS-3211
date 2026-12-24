import R5KProgramFocus

/-! Rightmost recursion for the native operation, given its root splice. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace R5KProgram
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R5WCode
open Primrec (fst snd const)

abbrev Terminal := Nat × Expr × Focus × Nat

def atRoot (z : Terminal) := splice z.1 z.2.1 z.2.2.1 z.2.2.2

private theorem pr_repeat : Primrec₂ (List.replicate (α := Expr)) := by
  apply Primrec₂.mk
  refine (Primrec.nat_rec' (h := fun a b => a.2 :: b.2) fst (const [])
    (.mk (Primrec.list_cons.comp (snd.comp fst) (snd.comp snd)))).of_eq ?_
  rintro ⟨n,x⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact congrArg (List.cons x) ih

private theorem pr_refine : Primrec (fun z : Column × Nat × List Expr =>
    TBMS.Floor.refine z.1 z.2.1 z.2.2) :=
  Primrec.list_foldl (h := fun a b => Column.snoc b.1 a.2.1 b.2) (snd.comp snd) fst
    (.mk (pr_csnoc.comp (fst.comp snd) ((fst.comp (snd.comp fst)).pair (snd.comp snd))))

abbrev Frame := (Nat × Expr) × Nat

private def nextFrame (a : Frame) : Frame := (descent a.1,a.2)

private def marked (z : Frame) (x : Option Expr) (f : Focus) : Option Expr :=
  let p := splitE z.1.2
  let a := splitC p.2
  if f.special = true ∧ f.level = 0 then
    some (p.1.snoc (TBMS.Floor.refine a.1 a.2.1 (List.replicate
      (if a.1 = .nil then z.2+1 else z.2) (splitE a.2.2).1)))
  else if f.special = true ∨ (descent z.1).1 < f.root then
    x.map fun y => p.1.snoc (a.1.snoc a.2.1 y)
  else atRoot (z.1.1,z.1.2,above f,z.2)

private theorem pr_marked (hs : Primrec atRoot) :
    Primrec₂ (fun z : Frame × Option Expr => marked z.1 z.2) := by
  apply Primrec₂.mk
  have f := @snd (Frame × Option Expr) Focus _ _
  have z := @fst Frame (Option Expr) _ _ |>.comp (@fst (Frame × Option Expr) Focus _ _)
  have p := pr_splitE.comp (snd.comp (fst.comp z))
  have a := pr_splitC.comp (snd.comp p)
  have c := fst.comp a
  have v := fst.comp (snd.comp a)
  have n := snd.comp z
  have special := Primrec.eq.comp (pr_special.comp f) (const true)
  have copies := pr_repeat.comp (Primrec.ite (Primrec.eq.comp c (const Column.nil))
    (Primrec.succ.comp n) n) (fst.comp (pr_splitE.comp (snd.comp (snd.comp a))))
  have split := pr_refine.comp (c.pair (v.pair copies))
  have wrap := Primrec.option_map (snd.comp (@fst (Frame × Option Expr) Focus _ _))
    (pr_snoc.comp ((fst.comp p).comp fst) (pr_csnoc.comp (c.comp fst) ((v.comp fst).pair snd))).to₂
  exact Primrec.ite (special.and (Primrec.eq.comp (pr_level.comp f) (const 0)))
    (Primrec.option_some.comp (pr_snoc.comp (fst.comp p) split))
    (Primrec.ite (special.or (Primrec.nat_lt.comp (fst.comp (pr_descent.comp (fst.comp z)))
      (pr_root.comp f))) wrap
      (hs.comp ((fst.comp (fst.comp z)).pair ((snd.comp (fst.comp z)).pair
        ((pr_above.comp f).pair n)))))

private def unwind (z : Frame) (x : Option Expr) : Option Expr :=
  let p := splitE z.1.2
  let a := splitC p.2
  let t := descent z.1
  if p.2 = .nil then some p.1 else
    (locate t.1 t.2).casesOn (atRoot (z.1.1,z.1.2,⟨a.2.1,t.1,a.1,0,false⟩,z.2)) (marked z x)

private theorem pr_unwind (hs : Primrec atRoot) : Primrec₂ unwind := by
  apply Primrec₂.mk
  have z := @fst Frame (Option Expr) _ _
  have p := pr_splitE.comp (snd.comp (fst.comp z))
  have a := pr_splitC.comp (snd.comp p)
  have t := pr_descent.comp (fst.comp z)
  have m := pr_focus (fst.comp (snd.comp a)) (fst.comp t) (fst.comp a) (const 0) (const false)
  exact Primrec.ite (Primrec.eq.comp (snd.comp p) (const Column.nil))
    (Primrec.option_some.comp (fst.comp p))
    (Primrec.option_casesOn (pr_locate.comp (fst.comp t) (snd.comp t))
      (hs.comp ((fst.comp (fst.comp z)).pair ((snd.comp (fst.comp z)).pair (m.pair (snd.comp z)))))
      (pr_marked hs))

theorem pr_run (hs : Primrec atRoot) :
    Primrec (fun z : Frame => run z.1.1 z.1.2 z.2) := by
  refine pr_chain _ (fun z => Encodable.encode z.1.2) nextFrame unwind
    (Primrec.encode.comp (snd.comp fst)) ((pr_descent.comp fst).pair snd) (pr_unwind hs) ?_
  rintro ⟨⟨k,_|⟨p,_|⟨c,v,h⟩⟩⟩,n⟩ b hb
  · rfl
  · rfl
  · rw [hb (lt_height p c v h)]
    simp only [unwind, nextFrame, splitE, splitC, descent, reduceCtorEq, if_false, run]
    cases locate (k + p.columns.length + 1) h with
    | none => rfl
    | some f => cases h <;> rfl

private def forward (x : Option Expr) (n : Nat) : Option Expr :=
  x.bind fun b => if b = .nil then none else Raw.fs b n

private theorem fold_eq (ns : List Nat) (x : Option Expr) :
    ns.foldl forward x = x.bind (fun b => walk b ns) := by
  induction ns generalizing x with
  | nil => cases x <;> rfl
  | cons n ns ih =>
    rw [List.foldl_cons, ih]
    cases x with
    | none => rfl
    | some b => simp only [Option.bind_some, forward, walk]; split <;> rfl

theorem pr_walk_of_fs (hf : Primrec₂ Raw.fs) : Primrec₂ walk := by
  apply Primrec₂.mk
  have step : Primrec₂ forward := by
    apply Primrec₂.mk
    exact Primrec.option_bind fst (.mk (Primrec.ite (Primrec.eq.comp snd (const Expr.nil))
      (const none) (hf.comp snd (snd.comp fst))))
  refine (Primrec.list_foldl (h := fun _ s => forward s.1 s.2) snd (Primrec.option_some.comp fst)
    (.mk (step.comp (fst.comp snd) (snd.comp snd)))).of_eq ?_
  exact fun z => fold_eq z.2 (some z.1)
end R5KProgram
