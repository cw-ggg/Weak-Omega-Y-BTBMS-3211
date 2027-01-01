import R5ZBTZoneFormula

/-! 紧接双裸就是一枚单裸，挂接一个完整原生分量。每个内部访问都可退回原分量。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open R5Series.Figure.Gate (stripPort)
variable {x : Cut} {F G : Forest} {m : Mark} {n : ℕ} {c : Column}

def body (x : Forest) : Forest := shift 0 2 (.node x.cols.tail)

def direct (x : Forest) : Forest := .node (doubleRoot :: bare 1 :: (body x).cols)

theorem body_col (h : Clean x) (hc : c ∈ (body x.val.val).cols) :
    stays 1 c = true ∧ stripPort 1 c = c := by
  obtain ⟨cs,t,g⟩ := clean_cols h
  rw [body,t,List.tail_cons,ker_shift_node,Tree.cols] at hc
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp hc
  cases b with
  | nil => exact (g m).elim
  | cons e b =>
    obtain ⟨p,F⟩ := e
    rw [treeMapCol_eq_map,List.map_cons,stripPort]
    simp [stays,shiftVal]

theorem direct_double (h : Clean x) : DoubleBlock (direct x.val.val) := by
  refine ⟨rfl,?_⟩
  exact List.forall_mem_cons.mpr ⟨rfl,fun _ m => (body_col h m).1⟩

theorem direct_name (h : Clean x) : names (direct x.val.val) = [x.val.val] := by
  let cs := (body x.val.val).cols
  have k : cs.takeWhile (stays 1) = cs := by
    simpa using List.takeWhile_append_of_pos (p:=stays 1) (l₁:=cs) (l₂:=[]) (fun _ m => (body_col h m).1)
  have z : cs.dropWhile (stays 1) = [] := by
    have t := List.takeWhile_append_dropWhile (l:=cs) (p:=stays 1)
    simpa [k] using t
  have l : cs.map (stripPort 1) = cs := by
    exact (List.map_congr_left (g:=id) fun _ m => (body_col h m).2).trans (List.map_id _)
  rw [names_eq (cs:=bare 1 :: cs) rfl,unfold_scan]
  change value 2 1 cs :: scan _ (cs.dropWhile (stays 1)) = _
  rw [z,unfold_scan,step,value,segment,k,rename,List.map_cons,l]
  have u : Tree.map (· - 2) (.node cs) = Tree.node x.val.val.cols.tail := by
    have recover (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    rw [show Tree.node cs = _ from recover (body x.val.val),body,shift,treeMap_map,
      show (· - 2) ∘ shiftVal 0 2 = id from by funext i;simp [shiftVal],treeMap_id]
  have f : Tree.map (· - 2) (.node ([] :: cs)) = rooted (Tree.map (· - 2) (.node cs)) := rfl
  rw [show stripPort 1 (bare 1) = [] from rfl,f,u,root_tail (head_empty h)]

theorem peel (h : m ∈ visits (n+1) (.node (c :: G.cols)))
    (u : ∀ e ∈ c, e.2 = Tree.empty) :
    m = ⟨[],c,G⟩ ∨ ∃ w ∈ visits (n+1) G, m = w.extend [whole c] := by
  obtain ⟨bs,a,cs,e,t⟩ := visit_iff.mp h
  rw [Tree.cols] at e
  cases bs with
  | nil =>
    obtain ⟨rfl,k⟩ := List.cons.inj e
    rcases t with ⟨es,p,V,r,b,y,w,_⟩|⟨_,rfl⟩
    · exact (visit_nonempty w (u (p,V) (by rw [y];simp))).elim
    left;rw [← k];cases G;rfl
  | cons d bs =>
    obtain ⟨rfl,k⟩ := List.cons.inj e
    right
    rcases t with ⟨es,p,V,r,b,y,w,rfl⟩|⟨l,rfl⟩
    · exact ⟨b.extend (bs.map whole ++ [active es p]),
        visit_iff.mpr ⟨_,_,_,k,.inl ⟨_,_,_,_,_,y,w,rfl⟩⟩,rfl⟩
    exact ⟨⟨bs.map whole,a,.node cs⟩,visit_iff.mpr ⟨_,_,_,k,.inr ⟨l,rfl⟩⟩,rfl⟩

def ReturnsAt (s : Stack) (m : Mark) := ∃ e, m.current.getLast? = some e ∧
  Walk 1 (s ++ m.before) (amount (priceRow (s.length + m.before.length+1) m.current)) e.1

theorem retreat {w : Visible} {s : Stack} (h : m ∈ visits n (Tree.map Nat.succ F))
    (k : ReturnsAt (w :: s.map (move Nat.succ)) m) :
    ∃ b ∈ visits n F, ReturnsAt s b ∧ m.before.length = b.before.length ∧
      m.rest ≤ shift 0 1 b.rest := by
  obtain ⟨b,t,g,f,q⟩ := copy_visit (F:=F) (.inl rfl) h
  refine ⟨b,t,?_,by rw [g,List.length_map],by rw [shift_succ];exact q.le⟩
  obtain ⟨e,l,y⟩ := k
  rw [f,treeMapCol_eq_map,List.getLast?_map] at l
  obtain ⟨v,j,rfl⟩ := Option.map_eq_some_iff.mp l
  refine ⟨v,j,?_⟩
  have succ : Nat.succ = shiftVal 0 1 := by funext a;simp [shiftVal]
  rw [g,f,List.length_cons,List.length_map,List.length_map,List.cons_append,← List.map_append,
    show s.length+1+b.before.length+1=s.length+b.before.length+1+1 by omega,succ,amount_move 1 (Nat.zero_le _),← succ] at y
  exact undo_walk y

theorem undo_twice (h : Clean x) (g : m ∈ visits n (body x.val.val))
    (k : ReturnsAt [whole doubleRoot,whole (bare 1)] m) :
    m.rest ≤ shift 0 (1 + m.before.length + 2) (.node x.val.val.cols.tail) := by
  rw [body,show shift 0 2 (Tree.node x.val.val.cols.tail) =
    shift 0 1 (shift 0 1 (Tree.node x.val.val.cols.tail)) from
    (gap_comp (x:=0) (u:=0) (z:=1) 1 le_rfl (by decide) _).symm,shift_succ,shift_succ] at g
  obtain ⟨b,t,u,l,r⟩ := retreat (w:=whole doubleRoot) (s:=[whole lowRoot]) g k
  obtain ⟨a,o,⟨e,f,y⟩,i,j⟩ := retreat (w:=whole lowRoot) (s:=[]) t u
  have start : x.val.val.cols = [[]] ++ (Tree.node x.val.val.cols.tail).cols := by
    obtain ⟨_,q,_⟩ := clean_cols h;rw [q];rfl
  have v : Walk 1 a.before (amount (priceRow (1+a.before.length) a.current)) e.1 := by
    rw [Nat.add_comm 1];simpa using y
  have z : a.rest < shift 0 (1+a.before.length) (.node x.val.val.cols.tail) :=
    from_visit h start (by decide) o f v
  apply r.trans
  rw [l,i,← show shift 0 1 (shift 0 (1+a.before.length+1) (.node x.val.val.cols.tail)) =
      shift 0 (1+a.before.length+2) (.node x.val.val.cols.tail) from
      gap_comp (x:=0) (u:=0) (z:=1+a.before.length+1) 1 le_rfl (by omega) _]
  apply le_of_lt;apply (shift_lt_shift _ _).mpr
  apply j.trans_lt
  rw [← show shift 0 1 (shift 0 (1+a.before.length) (.node x.val.val.cols.tail)) =
      shift 0 (1+a.before.length+1) (.node x.val.val.cols.tail) from
      gap_comp (x:=0) (u:=0) (z:=1+a.before.length) 1 le_rfl (by omega) _]
  exact (shift_lt_shift _ _).mpr z

theorem direct_low (h : leaf x.val.val) : primary (direct x.val.val) ≤ x.val.val := by
  have c := ((strong_raw _).mp h.1).1
  rw [primary,material_le (head_empty c)]
  obtain ⟨cs,t,r⟩ := clean_cols c
  cases cs with
  | nil =>
    have eq : x.val.val = rootBT := by
      rw [← root_tail (head_empty c),t];rfl
    exact (h.2 eq).elim
  | cons a cs =>
    rw [t,List.tail_cons,ker_shift_node,List.map_cons]
    change Tree.node (bare 1 :: (body x.val.val).cols) ≤ _
    rw [board_le]
    apply le_of_lt;apply List.Lex.rel
    have ne : a ≠ [] := fun f => r (by simp [f])
    have nl : a ≠ lowRoot := fun f => h.1.2 (by rw [t,f];simp)
    have small : tokens lowRoot < tokens doubleRoot := List.Lex.cons List.Lex.nil
    have gt : tokens lowRoot < tokens a := by
      by_contra! f
      rcases shortest (f.trans small.le) with u|u|u
      · exact ne u
      · exact nl u
      · rw [u] at f;exact small.not_ge f
    have k := (shift_lt_shift 0 1).mpr ((board_lt [lowRoot] [a]).mpr (List.Lex.rel gt))
    rw [ker_shift_node,ker_shift_node,board_lt] at k
    exact (List.cons_lt_cons_iff.mp k).resolve_right (fun y => List.not_lt_nil _ y.2)

theorem direct_value (h : Clean x) : material 2 (body x.val.val) = x.val.val := by
  rw [body,material,remove_shift,root_tail (head_empty h)]

theorem direct_best (h : leaf x.val.val) : best (direct x.val.val) = x.val.val := by
  have c := ((strong_raw _).mp h.1).1
  refine le_antisymm (best_le.mpr ⟨root_min c,?_⟩) ?_
  · intro m g w
    rcases peel (G:=.node (bare 1 :: (body x.val.val).cols)) (c:=doubleRoot) g
      (by simp [doubleRoot,lowRoot]) with rfl|⟨a,t,rfl⟩
    · exact direct_low h
    rcases peel (G:=body x.val.val) (c:=bare 1) t (by simp [bare]) with rfl|⟨b,u,rfl⟩
    · exact (direct_value c).le
    have k : ReturnsAt [whole doubleRoot,whole (bare 1)] b := by
      obtain ⟨e,f,l⟩ := (pays_iff _).mp w
      refine ⟨e,f,?_⟩
      simp only [Mark.extend,List.singleton_append,List.length_cons] at l
      simpa only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,
        show 0+1+1+b.before.length=b.before.length+1+1 by omega] using l
    rw [Mark.value,material_le (head_empty c)]
    simp only [Mark.extend,List.singleton_append,List.length_cons,
      show b.before.length+1+1+1 = 1+b.before.length+2 by omega]
    exact undo_twice c u k
  let m : Mark := ⟨[whole doubleRoot],bare 1,body x.val.val⟩
  have ne : (body x.val.val).cols ≠ [] := by
    intro t
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    have e := direct_value c
    rw [← id (body x.val.val),t] at e
    exact h.2 e.symm
  have q : m ∈ visits (mu (direct x.val.val)+1) (direct x.val.val) := by
    apply visit_iff.mpr
    refine ⟨[doubleRoot],bare 1,_,rfl,.inr ⟨ne,?_⟩⟩
    change m = ⟨[whole doubleRoot],bare 1,.node (body x.val.val).cols⟩
    unfold m;cases body x.val.val;rfl
  have pay : m.pays = true := by
    apply (pays_iff _).mpr
    refine ⟨(1,.empty),rfl,Walk.next (i:=0) (v:=whole doubleRoot) rfl ?_ .done⟩
    have k : pos (priceRow 1 doubleRoot) [Tree.empty] = 1 := by
      change cursor ([Tree.empty,Tree.empty] : List Key) [Tree.empty] = 1
      simp [cursor]
    change respond 1 (whole doubleRoot) [Tree.empty] = _
    rw [respond,whole];dsimp only;rw [k];rfl
  exact (direct_value c).symm.le.trans (best_ge q pay)
end R5ZBTZone
