import R5ZBTFirstPrimary
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 单裸取得最大值时，分量和补一枚单裸之间没有可取的第三个值。 -/
open R5Global.Ordinary (Clean)

theorem rest_ne (u : Supplied d) {m : Mark} (g : m ∈ visits n d) : [] ∉ m.rest.cols := by
  obtain ⟨_,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨c,_,_,_,_,t⟩ := locate (π:=[]) (E:=d) rfl g
  rw [← t,after,Tree.cols,follow]
  intro f
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp f
  rw [List.getElem?_drop] at e
  have k : d.colAt ⟨c.path,c.col+1+j⟩ = some [] := by
    rw [Tree.colAt];cases b : d.forestAt c.path <;> rw [b] at e
    · simp [Tree.empty,Tree.cols] at e
    exact e
  have z := (Tree.mem_colAddrs_iff _ _).mpr (by rw [k];rfl)
  exact R5ZBTAdmit.inside_col h.1 u z (by rw [R5Z.Phys.raw,k];rfl)

theorem keep_ne (l : [] ∉ F.cols) (r : ℕ) : [] ∉ (material r F).cols.tail := by
  rw [material,rooted,Tree.cols,List.tail_cons,removeBase,ker_map_cols]
  intro m
  obtain ⟨a,h,e⟩ := List.mem_map.mp m
  rw [treeMapCol_eq_map,List.map_eq_nil_iff] at e;subst a
  obtain ⟨cs,ds,w⟩ := List.append_of_mem h
  obtain ⟨a,es,k,y,t,_⟩ := prefix_col w
  cases a with
  | nil => exact l (by rw [y];simp)
  | cons u a => cases u;contradiction

theorem best_ne (u : Supplied d) : [] ∉ (best d).cols.tail := by
  rcases best_cases d with e|⟨m,t,_,e⟩
  · rw [e];exact List.not_mem_nil
  rw [e];exact keep_ne (rest_ne u t) _

theorem piece_native (u : Supplied d) (h : Clean x) (l : x.val.val ≤ best d) (v : best d ≤ extra x.val.val) :
    Native (best d) := by
  rcases v.eq_or_lt with e|v
  · rw [e];exact R5ZBTAdmit.extra_native h
  rw [← node_cols x.val.val,← node_cols (best d),board_le] at l
  rw [← node_cols (best d),extra,board_lt] at v
  obtain ⟨cs,e,t⟩ := board_interval l v
  cases cs with
  | nil => exact ⟨x,by rw [← node_cols (best d),e,List.append_nil,node_cols]⟩
  | cons a cs =>
    have z := (List.cons_lt_cons_iff.mp (show tokens a :: board cs < tokens lowRoot :: [] from t)).resolve_right
      (fun k => List.not_lt_nil _ k.2)
    have sm : tokens lowRoot < tokens doubleRoot := List.Lex.cons List.Lex.nil
    rcases shortest (z.trans sm).le with rfl|rfl|rfl
    · exfalso;apply best_ne u
      obtain ⟨ds,g,_⟩ := clean_cols h;rw [e,g,List.cons_append,List.tail_cons];simp
    · exact (lt_irrefl _ z).elim
    exact (lt_asymm sm z).elim
end R5ZBTFirst
