import R5ZTreeSBScan

/-! 整片在普通扫描中恰好贡献各孩子的名字，再接非空尾。 -/
set_option maxHeartbeats 1800000
namespace R5ZTreeSB
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5ZTreeBT
variable {r p : ℕ} {d h v : Forest} {w : Layer}

def tailNames (v : Forest) : List Forest := if v = .empty then [] else [v]

theorem scan_plain (l : p < r) (b : Base v) :
    scan r (paintAll r p v.cols) = tailNames v := by
  rcases b with rfl|⟨cs,h⟩
  · rw [tailNames,if_pos rfl];rfl
  have ne : v ≠ .empty := by rintro rfl;contradiction
  have e : Exit p [] := fun _ h => by contradiction
  obtain ⟨a,k⟩ := split_paint l cs e
  rw [List.append_nil] at a k
  rw [tailNames,if_neg ne,h,paintAll,List.map_cons,paint_nil,unfold_scan,R5ZBTZone.step,
    show port (bare p) = some p from rfl]
  dsimp only
  rw [value,a,k,show bare p :: paintAll r p cs = paintAll r p ([]::cs) from rfl,
    unpaint l,← h,R5ZPaste.node_cols];rfl

theorem scan_child (l : p < r) (h : DoubleBlock d) (b : Base w.val) :
    scan r (putLayer r p ⟨d :: w.kids,w.val⟩) =
      names d ++ scan (r+width d) (putLayer (r+width d) p w) := by
  have high := high_shift l h
  have cut := scan_append (fun q m => of_decide_eq_true (high (bare q) m))
    (put_exit b (r+width d) p) (r+1)
  have k : r+1+(shift 1 (r-1) (.node d.cols.tail)).cols.length = r+width d := by
    have y := pos h;unfold width at *;rw [shift,cols_length_map_E3,Tree.cols,List.length_tail];omega
  obtain ⟨cs,t⟩ := h.start
  rw [put_cons,List.cons_append,unfold_scan,R5ZBTZone.step,show port (pair p) = none from rfl]
  change scan (r+1) (_ ++ _) = _
  rw [cut,k,names_eq t,ker_shift_node,Tree.cols,t,List.tail_cons]
  have eq := scan_shift (r-1) 2 cs
  rw [show 2+(r-1) = r+1 by omega] at eq
  exact congrArg (· ++ _) eq

theorem scan_put (l : p < r) (u : Blocks w) :
    scan r (putLayer r p w) = w.kids.flatMap names ++ tailNames w.val := by
  obtain ⟨es,v⟩ := w
  induction es generalizing r with
  | nil => exact scan_plain l u.1
  | cons d es ih =>
    obtain ⟨b,t⟩ := List.forall_mem_cons.mp u.2
    rw [scan_child (w:=⟨es,v⟩) l b u.1,ih (by omega) ⟨u.1,t⟩]
    dsimp only;rw [List.flatMap_cons,List.append_assoc]

theorem names_join (a : CleanHead h) (u : Blocks w) :
    names (join h w) = names h ++ (w.kids.flatMap names ++ tailNames w.val) := by
  obtain ⟨cs,t⟩ := a.1.start
  have hi (q : ℕ) (m : bare q ∈ cs) : 2 ≤ q := by
    have v := a.1.2
    rw [t,List.tail_cons] at v
    have y : 1 ≤ q := of_decide_eq_true (v _ m)
    exact y.lt_of_ne fun e => (of_decide_eq_true (a.2 (bare q)
      (by rw [t];exact .tail _ m))).1 (by rw [e])
  have eq : (join h w).cols = doubleRoot :: (cs ++ putLayer (width h+1) 1 w) := by
    rw [join,Tree.cols,t,List.cons_append]
  rw [names_eq eq,names_eq t,scan_append hi (put_exit u.1 _ 1),
    show 2+cs.length = width h+1 by rw [width,t,List.length_cons];omega,
    scan_put (Nat.succ_lt_succ (pos a.1)) u]

theorem names_tree (a : Supplied d) : names d = names (head d) ++
    ((layer d).kids.flatMap names ++ tailNames (layer d).val) := by
  have eq := names_join (clean_head a.1) (w:=layer d) ⟨root_base a,fun _ m => kids_double m⟩
  rw [(root_read a).1] at eq;exact eq
end R5ZTreeSB
