import R5WHistoryStandard

/-! A table of all physical layers. Each entry records its base and the
whole visible stack, including the current layer. Distinct occurrences may
have equal contents, but the transition keeps the chosen physical slot. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA TBMS.Native
open Primrec (fst snd const)
noncomputable section

abbrev View := Nat × List Column

def push (p : List Column) (a : View) : View := (p.length+a.1,p ++ a.2)

noncomputable def views (x : Expr) : List View :=
  (0,x.columns) :: x.columns.zipIdx.attach.flatMap fun (a : {v // v ∈ x.columns.zipIdx}) =>
    a.val.1.entries.attach.flatMap fun (e : {v // v ∈ a.val.1.entries}) =>
      have _small : ec e.val.2 < ec x := (lt_entry _ _ e.property).trans (lt_column x _
        (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp a.property)))
      (views e.val.2).map (push (x.columns.take (a.val.2+1)))
termination_by ec x
decreasing_by assumption

theorem views_eq (x : Expr) : views x = (0,x.columns) :: x.columns.zipIdx.flatMap fun a =>
    a.1.entries.flatMap fun e => (views e.2).map (push (x.columns.take (a.2+1))) := by
  rw [views]
  apply congrArg (List.cons _)
  conv_rhs => rw [← flat_attach]
  apply List.flatMap_congr
  intro a _
  exact flat_attach _ (fun e : Entry => (views e.2).map (push (x.columns.take (a.val.2+1))))

theorem push_pr : Primrec₂ push := .mk (((Primrec.nat_add.comp (Primrec.list_length.comp fst)
    (fst.comp snd))).pair (Primrec.list_append.comp fst (snd.comp snd)))

def viewStep (p : Unit × Expr) (l : List (List View)) :=
  (0,p.2.columns) :: p.2.columns.zipIdx.flatMap fun a => a.1.entries.flatMap fun e =>
    (l.getD (encode e.2) default).map (push (p.2.columns.take (a.2+1)))

theorem views_pr : Primrec views := by
  have aux : Primrec₂ (fun _ : Unit => views) := by
    apply pr_table _ viewStep
    · apply Primrec₂.mk
      have x := pr_columns.comp (snd.comp (@fst (Unit × Expr) (List (List View)) _ _))
      apply Primrec.list_cons.comp ((const 0).pair x)
      apply Primrec.list_flatMap (pr_indices.comp x (const 0))
      apply Primrec₂.mk
      apply Primrec.list_flatMap (pr_entries.comp (fst.comp snd))
      apply Primrec₂.mk
      apply Primrec.list_map ((Primrec.list_getD default).comp (snd.comp (fst.comp fst))
        (Primrec.encode.comp (snd.comp snd)))
      exact .mk (push_pr.comp (Primrec.list_take.comp
        (Primrec.succ.comp (snd.comp (snd.comp fst) |>.comp fst)) (x.comp (fst.comp (fst.comp fst)))) snd)
    intro _ x l h
    rw [views_eq]
    apply congrArg (List.cons _)
    apply List.flatMap_congr
    intro a ha
    apply List.flatMap_congr
    intro e he
    rw [h _ ((lt_entry a.1 e he).trans (lt_column x _
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ha))))]
  exact aux.comp (const ()) Primrec.id

theorem root_mem (x : Expr) : (0,x.columns) ∈ views x := by rw [views_eq];exact .head _

theorem push_assoc (p s : List Column) (a : View) : push p (push s a) = push (p ++ s) a := by
  simp [push,Nat.add_assoc]

theorem children {x : Expr} {c : Column} {i : Nat} {e : Entry} {u : View}
    (a : x.columns[i]? = some c) (b : e ∈ c.entries) (d : u ∈ views e.2) :
    push (x.columns.take (i+1)) u ∈ views x := by
  rw [views_eq]
  exact .tail _ (List.mem_flatMap.mpr ⟨(c,i),List.mem_zipIdx_iff_getElem?.mpr a,
    List.mem_flatMap.mpr ⟨e,b,List.mem_map.mpr ⟨u,d,rfl⟩⟩⟩)

/-- The actual prefix and local expression generating a record. -/
theorem decompose (x : Expr) {u : View} (m : u ∈ views x) :
    ∃ (p : List Column) (y : Expr), u = (p.length,p ++ y.columns) ∧
    ∀ w ∈ views y, push p w ∈ views x := by
  rw [views_eq,List.mem_cons] at m
  rcases m with rfl|m
  · exact ⟨[],x,rfl,fun w hw => by simpa [push] using hw⟩
  obtain ⟨⟨c,i⟩,a,m⟩ := List.mem_flatMap.mp m
  obtain ⟨e,b,m⟩ := List.mem_flatMap.mp m
  obtain ⟨w,d,rfl⟩ := List.mem_map.mp m
  have h : x.columns[i]? = some c := List.mem_zipIdx_iff_getElem?.mp a
  obtain ⟨p,y,rfl,f⟩ := decompose e.2 d
  refine ⟨x.columns.take (i+1) ++ p,y,by simp [push],?_⟩
  intro z hz
  rw [← push_assoc];exact children h b (f _ hz)
termination_by ec x
decreasing_by exact (lt_entry _ _ b).trans (lt_column _ _ (List.mem_of_getElem? h))

def stackCode (s : List Column) := encode (Expr.ofColumns s)

def ticket (u : View) := Nat.pair u.1 (stackCode u.2)

def table (x : Nat) := stackCode ((views (ofNat Expr x)).map fun v => ofNat Column (ticket v))

theorem table_pr : Primrec table := by
  have stack := Primrec.encode.comp pr_ofColumns
  have code : Primrec ticket := Primrec₂.natPair.comp fst (stack.comp snd)
  exact stack.comp (Primrec.list_map (views_pr.comp (Primrec.ofNat Expr))
    (.mk (((Primrec.ofNat Column).comp code).comp snd)))

def index : Raw.Func := compute table table_pr

theorem index_pr : Raw.PR index := compute_pr _ _

theorem stack_cells (s : List Column) : cells (stackCode s) = s.map encode := by
  rw [stackCode,cells_expr,TBMSY.Band.list_columns]

theorem index_cells (x : Expr) : cells (index StdM (encode x)) = (views x).map ticket := by
  rw [index,compute_std,table,ofNat_encode,stack_cells,List.map_map]
  simp only [Function.comp_def,encode_ofNat]

theorem stack_len (s : List Column) : len StdM (stackCode s) = s.length := by
  rw [len_std,stack_cells,List.length_map]

theorem stack_get {s : List Column} {i : Nat} {c : Column} (h : s[i]? = some c) :
    get StdM (stackCode s) i = encode c := by
  rw [get_std,stack_cells,List.getD_eq_getElem?_getD,List.getElem?_map,h];rfl
end
end R5WHistory
