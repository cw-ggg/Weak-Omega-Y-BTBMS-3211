import R5ZRenameBTFullInternal
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

abbrev StrongAt (F : Forest) (w : ColAddr) := ∃ C, F.colAt w = some C ∧ C ≠ [] ∧ port C = none

theorem bank_strong (a : Law E) (b : Bank R E F c z s t f) (h : Link s t f) (zero : Live s 0)
    (fix : f 0 = 0) (l : Live s p) (pos : 0 < f p) (r : z.resolve 0 (f p) = some w) : StrongAt F w := by
  obtain ⟨o,w',u,v,g,n,es,x,y,_,m,k,_⟩ := b _ l
  obtain rfl := Option.some.inj (y.symm.trans r)
  obtain ⟨q,i⟩ := a.nonempty o (col_mem m.source) (by rw [ColAddr.resolve_num x];exact (live_cmp h zero l).lt.mpr (by rw [fix];exact pos))
  refine ⟨_,m.target,?_,k⟩
  rw [Head,parents,m.source] at i;cases es with
  | nil => contradiction
  | cons => simp [dst]

theorem bank_unit (a : Law E) (b : Bank R E F c z s t f) (h : Link s t f) (zero : Live s 0)
    (fix : f 0 = 0) (l : Live s p) (path : GPath F z unitQ (f p) q)
    (pos : 0 < q) (r : z.resolve 0 q = some w) : StrongAt F w := by
  have aux : ∃ i, Live s i ∧ f i = q := by
    clear pos r
    induction path with
    | refl => exact ⟨_,l,rfl⟩
    | tail _ e ih =>
      obtain ⟨i,y,rfl⟩ := ih
      obtain ⟨o,w,u,v,g,n,es,_,k,t,m,_⟩ := b _ y
      obtain ⟨w',r,j⟩ := e
      obtain rfl := Option.some.inj (r.symm.trans k)
      rw [Scan.resp_eq_parents] at j
      rw [(m.slot t _).1] at j
      obtain ⟨q,d,rfl⟩ := Option.map_eq_some_iff.mp j
      exact ⟨_,(m.slot t _).2 _ d,rfl⟩
  obtain ⟨_,t,rfl⟩ := aux;exact bank_strong a b h zero fix t pos r

theorem middle (v : CondV F) (b : Base F z k p) (x : Base F z k q) (lt : p < q)
    (r : z.resolve 0 q = some w) : ∃ i, Head F w i ∧ p ≤ i := by
  induction x using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨_,⟨o,e,g⟩,j⟩ := b.cases_head.resolve_left lt.ne'
    obtain rfl := Option.some.inj (r.symm.trans e)
    rw [Scan.resp_eq_parents,cursor_nil_right] at g
    exact ⟨_,g,path_le v j⟩
  | head e t ih =>
    have y := lt.trans_le (path_le v (.head e t))
    obtain ⟨_,⟨o,h,g⟩,j⟩ := b.cases_head.resolve_left y.ne'
    obtain ⟨w,k,m⟩ := e
    obtain rfl := Option.some.inj (k.symm.trans h)
    obtain rfl := Option.some.inj (g.symm.trans m)
    exact ih j

theorem bare_zero (v : CondV F) (e : F.colAt z = some (bare p)) (head : Base F z (z.num 0-1) p)
    (path : Base F z (z.num 0-1) i) (lt : p < i) (r : z.resolve 0 i = some w)
    (a : Above F w p ∨ StrongAt F w) : Ticket F z w 0 i := by
  have h : Head F z p := by rw [Head,parents,e];rfl
  rcases a with t|⟨C,k,n,u⟩
  · exact high_ticket h t _
  obtain ⟨j,b,l⟩ := middle v head path lt r
  rcases l.eq_or_lt with rfl|l
  · rw [Head,parents,k] at b
    cases C with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨p,X⟩ := x
      obtain rfl := Option.some.inj b
      rw [Ticket,suffix,suffix,ker_shift_node,List.map_cons,board_lt,R5Z.Phys.raw,R5Z.Phys.raw,e,k]
      simp only [cursorAt,pos,query,cutQuery_zero,cursor_nil_right,Option.getD_some,List.drop_zero]
      apply List.Lex.rel
      have s := no_port _ u i (z.num 0-i)
      rw [treeMapCol_eq_map,List.map_cons] at s ⊢
      simp only [shiftVal,if_neg lt.not_ge] at s ⊢;exact bare_lt s
  exact high_ticket h ⟨_,b,l⟩ _

theorem bare_one (e : F.colAt z = some (bare p)) (a : StrongAt F w) (i : ℕ) : Ticket F z w 1 i := by
  obtain ⟨C,t,n,k⟩ := a
  obtain ⟨q,H,_,g⟩ := reply n k (w.num 0)
  have j : cursorAt F z w 1 = pos (priceRow (w.num 0) C) unitQ := by
    rw [cursorAt,R5Z.Phys.row,query,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,e,t];rfl
  have ne : C.drop (cursorAt F z w 1) ≠ [] := by
    intro x;rw [j] at x
    simp [respond,R5ZSupportBT.whole,List.getElem?_eq_none (List.drop_eq_nil_iff.mp x)] at g
  rw [Ticket,suffix,suffix,ker_shift_node,List.map_cons,board_lt,R5Z.Phys.raw,R5Z.Phys.raw,e,t]
  obtain ⟨a,b,u⟩ := List.exists_cons_of_ne_nil ne
  rw [Option.getD_some,Option.getD_some,u]
  exact List.Lex.rel List.Lex.nil

theorem owner_large (m : z ∈ F.colAddrs) (h : w.container z = some ⟨w,j⟩)
    (t : F.entryAt ⟨w,j⟩ = some (q,Y)) : (Tree.empty : Key) < relKey (w.num 0) Y := by
  have u := ((ColAddr.container_spec _ _ _).mp h).2
  obtain ⟨π,v⟩ := u
  have a : F.forestAt (EntryAddr.mk w j).heightPath = some Y := by
    rw [EntryAddr.heightPath,Tree.forestAt_append]
    rw [Tree.entryAt,Tree.colAt] at t
    obtain ⟨_,b,d⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨_,x,y⟩ := Option.bind_eq_some_iff.mp b
    rw [x,Option.bind_some,ker_forestAt_cons,y,Option.bind_some,d];rfl
  cases Y with
  | node ys => cases ys with
    | cons => rfl
    | nil =>
      rw [Tree.mem_colAddrs_iff,Tree.colAt,← v,Tree.forestAt_append,a,Option.bind_some] at m
      change (Tree.colAt (Tree.empty : Forest) ⟨π,z.col⟩).isSome at m
      rw [spx_colAt_empty] at m;contradiction
end R5ZRenameBTFull
