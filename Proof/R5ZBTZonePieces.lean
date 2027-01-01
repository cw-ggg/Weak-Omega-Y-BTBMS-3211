import R5ZBTZoneBarrier

/-! 每一处实际付回的单裸对应整片中的一个独立分量。 -/
set_option maxHeartbeats 1600000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5Series.Figure.Gate (fill)
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open R5TriProbe (R)
open R5ZCheck.Outer (components)
variable {x a y : Cut} {r : ℕ} {bs cs : List Column} {c : Column}

def embed (r : ℕ) (F : Forest) := (shift 0 r F).cols.map (fill 1)

def interior (r : ℕ) (F : Forest) := (shift 0 r (.node F.cols.tail)).cols

def extra (F : Forest) : Forest := .node (F.cols ++ [lowRoot])

theorem embed_start (r : ℕ) (x : Cut) : embed r x.val.val = [] ∨
    ∃ cs, embed r x.val.val = bare 1 :: cs := by
  rcases (show 0 ≤ R x from bot_le).eq_or_lt with h|h
  · rw [empty.mpr h.symm];exact .inl rfl
  obtain ⟨cs,e⟩ := start h
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [embed,← i x.val.val,e,ker_shift_node,Tree.cols,List.map_cons,List.map_cons]
  exact .inr ⟨_,rfl⟩

theorem embed_split (f : First a y x) (r : ℕ) : embed r x.val.val = bare 1 ::
    (interior r a.val.val ++ embed (r+a.val.val.cols.length) y.val.val) := by
  have v : shift 0 r (shift 0 a.val.val.cols.length y.val.val) =
      shift 0 (r+a.val.val.cols.length) y.val.val := by
    rw [Nat.add_comm r];exact R5Z.BT.gap_comp (x:=0) (u:=0) (z:=a.val.val.cols.length) r le_rfl (by omega) _
  have u (B : Forest) : B.cols.map (Tree.mapCol (shiftVal 0 r)) = (shift 0 r B).cols := by
    cases B;rw [ker_shift_node];rfl
  obtain ⟨cs,e,n⟩ := clean_cols f.clean
  rw [embed,f.raw,R5Global.plus,ker_shift_node,Tree.cols,List.map_append,u (shift 0 _ _),v,List.map_append]
  have h : (cs.map (Tree.mapCol (shiftVal 0 r))).map (fill 1) = cs.map (Tree.mapCol (shiftVal 0 r)) := by
    rw [List.map_map];apply List.map_congr_left
    intro c m
    have ne : c ≠ [] := fun k => n (k ▸ m)
    rw [Function.comp_apply,fill,if_neg (by simp [treeMapCol_eq_map,ne])]
  rw [e,List.map_cons,List.map_cons,h,List.cons_append,interior,e,List.tail_cons,ker_shift_node];rfl

theorem inside_len (c : Clean a) (r : ℕ) : (interior r a.val.val).length + 1 = a.val.val.cols.length := by
  have v := width_pos (R5Global.Ordinary.positive c)
  rw [interior,ker_shift_node,Tree.cols,List.length_map,List.length_tail];omega

theorem no_bare (l : 2 ≤ r) (F : Forest) : bare 1 ∉ interior r F := by
  rw [interior,ker_shift_node,Tree.cols]
  intro h
  obtain ⟨c,_,k⟩ := List.mem_map.mp h
  cases c with
  | nil => contradiction
  | cons e _ =>
    have q : shiftVal 0 r e.1 = 1 := congrArg Prod.fst (List.cons.inj k).1
    simp [shiftVal] at q;omega

theorem at_root (l : 2 ≤ r) (e : embed r x.val.val = bs ++ bare 1 :: cs) :
    ∃ a : Cut, Clean a ∧ R a ≤ R x ∧ ∃ t, cs = interior (r+bs.length) a.val.val ++ t ∧
      (t = [] ∨ ∃ u, t = bare 1 :: u) := by
  induction x using R5WEqualityWindow.orderF.wf.induction generalizing r bs with
  | h x ih =>
    have p : 0 < R x := by
      apply nonempty.mp;intro k;rw [k] at e
      change [] = _ at e;simp at e
    obtain ⟨a,y,f⟩ := first p
    rw [embed_split f] at e
    cases bs with
    | nil => exact ⟨a,f.clean,f.left,_,(List.cons.inj e).2.symm,embed_start _ y⟩
    | cons c bs =>
      have g := (List.cons.inj e).2
      have go (ds : List Column) (eq : bs = interior r a.val.val ++ ds)
          (t : embed (r+a.val.val.cols.length) y.val.val = ds ++ bare 1 :: cs) :
          ∃ z : Cut, Clean z ∧ R z ≤ R x ∧ ∃ t, cs = interior (r+(c::bs).length) z.val.val ++ t ∧
          (t = [] ∨ ∃ u, t = bare 1 :: u) := by
        obtain ⟨z,k,v,w,h,b⟩ := ih y ((R5TriProbe.compare _ _).mp f.small) (by omega) t
        refine ⟨z,k,v.trans f.small.le,w,?_,b⟩
        have q := inside_len f.clean r
        rw [eq,List.length_cons,List.length_append,show r+((interior r a.val.val).length+ds.length+1) =
          r+a.val.val.cols.length+ds.length by omega,h]
      rcases List.append_eq_append_iff.mp g with ⟨ds,k,v⟩|⟨ds,k,v⟩
      · exact go ds k v
      cases ds with
      | nil => rw [List.append_nil] at k;exact go [] (by simp [k]) v.symm
      | cons d ds =>
        have w := (List.cons.inj v).1
        exact (no_bare l a.val.val (by rw [k,← w];simp)).elim

theorem materials (c : Clean a) (l : 2 ≤ r) (t : cs = [] ∨ ∃ u, cs = bare 1 :: u) :
    a.val.val ≤ material r (.node (interior r a.val.val ++ cs)) ∧
    material r (.node (interior r a.val.val ++ cs)) ≤ extra a.val.val := by
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  constructor
  · let F := Tree.node a.val.val.cols.tail
    have y : shift 0 r F ≤ Tree.node (interior r a.val.val ++ cs) := by
      rw [← i (shift 0 r F),board_le,board,board,List.map_append]
      exact le_of_not_gt (List.prefix_append _ _).le
    conv_lhs => rw [← root_tail (head_empty c)]
    rw [material,rooted_le,← not_lt,← shift_lt_shift 0 r,not_lt]
    exact y.trans (remove_le.mp le_rfl)
  obtain ⟨ds,k,_⟩ := clean_cols c
  rw [material_le (by rw [extra,Tree.cols,k];rfl),extra,Tree.cols,k,List.cons_append,List.tail_cons,
    interior,k,List.tail_cons,ker_shift_node,ker_shift_node,Tree.cols,List.map_append,board_le]
  apply le_of_lt;apply prepend_columns
  rw [List.map_cons,List.map_nil]
  rcases t with rfl|⟨u,rfl⟩
  · exact List.Lex.nil
  apply List.Lex.rel;apply List.Lex.rel;apply Prod.Lex.lt_iff.mpr
  left;change 1 < shiftVal 0 r 0;simp [shiftVal];omega
end R5ZBTZone
