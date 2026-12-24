import R5WCodeTree
import R5WColorsPath

/-! A finite ledger of every physical column and its number. Descending into
an attached height adds the current column number plus one to its local base. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WCode
open TBMS.Native Encodable BTBMS.Closure R4Validity
open Primrec (fst snd const)

abbrev Ledger := List (Nat × Column)

def shift (j : Nat) (l : Ledger) : Ledger := l.map fun z => (j + z.1,z.2)

def rows (x : Expr) : Ledger :=
  x.columns.zipIdx.attach.flatMap fun (p : {c // c ∈ x.columns.zipIdx}) => (p.val.2,p.val.1) ::
    p.val.1.entries.attach.flatMap fun (e : {d // d ∈ p.val.1.entries}) =>
      have _small : ec e.val.2 < ec x := (lt_entry _ _ e.property).trans (lt_column x _
        (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp p.property)))
      shift (p.val.2+1) (rows e.val.2)
termination_by ec x
decreasing_by assumption

theorem pr_shift : Primrec₂ shift := .mk (Primrec.list_map snd
  (.mk ((Primrec.nat_add.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd))))

theorem pr_indices {α : Type} [Primcodable α] [Inhabited α] :
    Primrec₂ (fun (l : List α) (i : Nat) => List.zipIdx l i) := by
  apply Primrec₂.mk
  refine pr_chain _ (fun p => p.1.length) (fun p => (p.1.tail,p.2+1))
    (fun p ys => if p.1 = [] then [] else (p.1.head?.getD default,p.2)::ys)
    (Primrec.list_length.comp fst) ((Primrec.list_tail.comp fst).pair (Primrec.succ.comp snd)) ?_ ?_
  · exact .mk (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const [])) (const [])
      (Primrec.list_cons.comp ((Primrec.option_getD.comp (Primrec.list_head?.comp (fst.comp fst))
        (const default)).pair (snd.comp fst)) snd))
  · rintro ⟨_ | ⟨a,l⟩,i⟩ ys ih
    · rfl
    · rw [ih (Nat.lt_succ_self _)]; rfl


theorem flat_attach {α β : Type} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.val) = l.flatMap f := by
  have eq : l.attach.map Subtype.val = l := by simp
  rw [← List.flatMap_map,eq]

theorem rows_eq (x : Expr) : rows x = x.columns.zipIdx.flatMap fun p => (p.2,p.1) ::
    p.1.entries.flatMap fun e => shift (p.2+1) (rows e.2) := by
  rw [rows]
  conv_rhs => rw [← flat_attach]
  apply List.flatMap_congr
  intro p _
  apply congrArg (List.cons _)
  exact flat_attach _ (fun e : Entry => shift (p.val.2+1) (rows e.2))

def rowStep (p : Unit × Expr) (t : List Ledger) : Ledger :=
  p.2.columns.zipIdx.flatMap fun c => (c.2,c.1) ::
    c.1.entries.flatMap fun e => shift (c.2+1) (t.getD (encode e.2) default)

theorem pr_rows : Primrec rows := by
  have aux : Primrec₂ (fun _ : Unit => rows) := by
    apply pr_table _ rowStep
    · apply Primrec₂.mk
      apply Primrec.list_flatMap (pr_indices.comp (pr_columns.comp (snd.comp fst)) (const 0))
      apply Primrec₂.mk
      apply Primrec.list_cons.comp ((snd.comp snd).pair (fst.comp snd))
      apply Primrec.list_flatMap (pr_entries.comp (fst.comp snd))
      exact .mk (pr_shift.comp (Primrec.succ.comp (snd.comp (snd.comp fst)))
        ((Primrec.list_getD default).comp (snd.comp (fst.comp fst)) (Primrec.encode.comp (snd.comp snd))))
    intro _ x t h
    rw [rows_eq]
    apply List.flatMap_congr
    intro c hc
    apply congrArg (List.cons _)
    apply List.flatMap_congr
    intro e he
    exact congrArg (shift _) (h e.2 ((lt_entry c.1 e he).trans (lt_column x _
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc)))))
  exact aux.comp (const ()) Primrec.id

theorem ledger_node (P : Nat → Column → Prop) (b : Nat) (x : Expr) :
    (∀ p ∈ rows x, P (b+p.1) p.2) ↔
    ∀ j c, x.columns[j]? = some c → P (b+j) c ∧
      ∀ e ∈ c.entries, ∀ p ∈ rows e.2, P (b+j+1+p.1) p.2 := by
  rw [rows_eq]
  simp only [List.forall_mem_flatMap,List.forall_mem_cons,shift,List.forall_mem_map,Nat.add_assoc]
  exact ⟨fun h j c hj => h (c,j) (List.mem_zipIdx_iff_getElem?.mpr hj),
    fun h p hp => h _ _ (List.mem_zipIdx_iff_getElem?.mp hp)⟩

theorem ledger_iff (P : Nat → Column → Prop) (b : Nat) (x : BTBMS.Forest) :
    (∀ p ∈ rows (enc x), P (b+p.1) p.2) ↔ spxAll (fun j c => P j (col c)) b x := by
  match x with
  | .node cs =>
    rw [ledger_node,columns,spxAll_node]
    simp only [BTBMS.Tree.cols,List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · intro h j c hc
      obtain ⟨a,d⟩ := h j (col c) ⟨c,hc,rfl⟩
      refine ⟨a,fun e he => (ledger_iff _ _ e.2).mp ?_⟩
      exact d (cell e) (by rw [entries]; exact List.mem_map_of_mem he)
    · rintro h j _ ⟨c,hc,rfl⟩
      refine ⟨(h _ _ hc).1,?_⟩
      rw [entries]
      intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact (ledger_iff _ _ a.2).mpr ((h _ _ hc).2 a ha)
termination_by sizeOf x
decreasing_by
  all_goals
    have l := List.sizeOf_lt_of_mem (List.mem_of_getElem? hc)
    first
    | have d := List.sizeOf_lt_of_mem he; cases e; simp at d ⊢; omega
    | have d := List.sizeOf_lt_of_mem ha; cases a; simp at d ⊢; omega

end R5WCode
