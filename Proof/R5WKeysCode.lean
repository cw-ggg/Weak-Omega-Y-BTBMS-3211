import R5WKeysBase

/-! A prefix traversal of the full expression. A column begins with 1,
every entry carries its stored parent, and 0 ends either type of list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WKeys
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open Primrec (fst snd const)
open scoped R5WCode
noncomputable section

abbrev Token := Nat × Nat
abbrev Tape := List Token

noncomputable def traverse (x : Expr) : Tape := x.columns.attach.flatMap fun c =>
  (1,0) :: (c.val.entries.attach.flatMap fun e =>
    have _small := (lt_entry _ _ e.property).trans (lt_column _ _ c.property)
    (2,e.val.1) :: (traverse e.val.2 ++ [(0,0)])) ++ [(0,0)]
termination_by ec x
decreasing_by assumption

def tape (c : Column) : Tape := c.entries.flatMap fun e => (2,e.1) :: (traverse e.2 ++ [(0,0)])

theorem traverse_eq (x : Expr) : traverse x = x.columns.flatMap fun c => (1,0) :: tape c ++ [(0,0)] := by
  rw [traverse]
  conv_rhs => rw [← flat_attach]
  apply List.flatMap_congr
  intro c _
  rw [tape,← flat_attach c.val.entries (fun e : Entry => (2,e.1) :: (traverse e.2 ++ [(0,0)]))]

def nextTape (p : Unit × Expr) (t : List Tape) := p.2.columns.flatMap fun c =>
  (1,0) :: (c.entries.flatMap fun e => (2,e.1) :: (t.getD (encode e.2) default ++ [(0,0)])) ++ [(0,0)]

theorem traverse_pr : Primrec traverse := by
  have aux : Primrec₂ (fun _ : Unit => traverse) := by
    apply pr_table _ nextTape
    · apply Primrec₂.mk
      apply Primrec.list_flatMap (pr_columns.comp (snd.comp fst))
      apply Primrec₂.mk
      apply Primrec.list_cons.comp (const (1,0))
      refine Primrec.list_append.comp (Primrec.list_flatMap (pr_entries.comp snd) ?_) (const [(0,0)])
      exact .mk (Primrec.list_cons.comp ((const 2).pair (fst.comp snd)) (Primrec.list_append.comp
        ((Primrec.list_getD default).comp (snd.comp (fst.comp fst)) (Primrec.encode.comp (snd.comp snd)))
        (const [(0,0)])))
    intro _ x t h
    rw [traverse_eq,nextTape]
    apply List.flatMap_congr
    intro c hc
    simp only [tape,List.cons_append]
    congr 2
    apply List.flatMap_congr
    intro e he
    rw [h _ ((lt_entry _ _ he).trans (lt_column _ _ hc))]
  exact aux.comp (const ()) Primrec.id

theorem tape_pr : Primrec tape := by
  refine Primrec.list_flatMap pr_entries ?_
  exact .mk (Primrec.list_cons.comp ((const 2).pair (fst.comp snd)) (Primrec.list_append.comp
    (traverse_pr.comp (snd.comp snd)) (const [(0,0)])))

def spool (l : Tape) := R5WHistory.stackCode (l.map fun t => ofNat Column (encode t))

theorem spool_pr : Primrec spool := Primrec.encode.comp (pr_ofColumns.comp (Primrec.list_map Primrec.id
  (.mk ((Primrec.ofNat Column).comp (Primrec.encode.comp snd)))))

theorem spool_cells (l : Tape) : cells (spool l) = l.map encode := by
  simp only [spool,encode_ofNat,R5WHistory.stack_cells,List.map_map,Function.comp_def]

def expr : Raw.Func := compute (fun n => spool (traverse (ofNat Expr n)))
  (spool_pr.comp (traverse_pr.comp (Primrec.ofNat Expr)))

def column : Raw.Func := compute (fun n => spool (tape (ofNat Column n)))
  (spool_pr.comp (tape_pr.comp (Primrec.ofNat Column)))

end
end R5WKeys
