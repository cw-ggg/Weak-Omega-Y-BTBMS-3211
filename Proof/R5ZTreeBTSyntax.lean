import R5ZTreeBTRead
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

/-- 反读只要求列的形状和普通尾的首根。 -/
def CleanHead (h : Forest) := DoubleBlock h ∧ ∀ a ∈ h.cols, keep a = true
def Base (v : Forest) := v = .empty ∨ Positive v
inductive Shape : T → Prop where
  | tail {v : Forest} : Base v → Shape (.tail v)
  | node {h : Forest} {s t : T} : CleanHead h → Shape s → Shape t → Shape (.node h s t)

def Blocks (w : Layer) := Base w.val ∧ ∀ e ∈ w.kids, DoubleBlock e

theorem clean_head (u : DoubleBlock d) : CleanHead (head d) := ⟨block_head u,fun _ m => head_keep m⟩

theorem root_base (u : Supplied d) : Base (layer d).val :=
  (root_read u).2.imp_right (positive d _)

theorem high_shift (l : p < r) (u : DoubleBlock d) :
    ∀ a ∈ (shift 1 (r-1) (.node d.cols.tail)).cols, stays (p+1) a = true := by
  rw [ker_shift_node,Tree.cols]
  intro a m;obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
  have z := u.2 c k
  cases c with
  | nil => contradiction
  | cons x xs =>
    have v : 1 ≤ x.1 := of_decide_eq_true z
    exact decide_eq_true (show p+1 ≤ shiftVal 1 (r-1) x.1 by rw [shiftVal,if_pos v];omega)

theorem put_exit (u : Base w.val) (r p : ℕ) : Exit (p+1) (putLayer r p w) := by
  obtain ⟨es,v⟩ := w
  change Base v at u
  intro q g
  cases es with
  | nil =>
    rw [put_nil] at g
    rcases u with rfl|⟨bs,h⟩
    · contradiction
    rw [h] at g;obtain rfl := Option.some.inj g;omega
  | cons => obtain rfl := Option.some.inj g;omega

theorem put_high (l : p < r) (u : Blocks w) : ∀ a ∈ putLayer r p w, stays p a = true := by
  obtain ⟨es,v⟩ := w
  induction es generalizing r with
  | nil =>
    intro a m;obtain ⟨c,_,rfl⟩ := List.mem_map.mp m;exact paint_high l c
  | cons d es ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp u.2
    rw [put_cons]
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact decide_eq_true le_rfl
    rcases List.mem_append.mp m with m|m
    · have z := high_shift l h _ m
      cases a with
      | nil => contradiction
      | cons x xs => exact decide_eq_true ((Nat.le_succ p).trans (of_decide_eq_true z))
    exact ih (by omega) ⟨u.1,t⟩ _ m

theorem join_double (x : DoubleBlock h) (y : Blocks w) : DoubleBlock (join h w) := by
  obtain ⟨cs,e⟩ := x.start
  rw [join,e,List.cons_append]
  have t := x.2;rw [e,List.tail_cons] at t
  refine ⟨rfl,?_⟩
  intro a m;exact (List.mem_append.mp m).elim (t _) (put_high (Nat.succ_lt_succ (pos x)) y _)

theorem Shape.blocks (u : Shape t) : Blocks (unpack t) := by
  induction u with
  | tail v => exact ⟨v,by simp [unpack,plain]⟩
  | node h _ _ a b => exact ⟨b.1,List.forall_mem_cons.mpr ⟨join_double h.1 a,b.2⟩⟩

theorem unkid_shift (l : 0 < r) (u : DoubleBlock d) :
    unkid r (shift 1 (r-1) (.node d.cols.tail)).cols = d := by
  have a : (fun i => if r ≤ i then i+1-r else i) ∘ shiftVal 1 (r-1) = id := by
    funext i;simp only [Function.comp_apply,id_eq,shiftVal];split_ifs <;> omega
  obtain ⟨cs,t⟩ := u.start
  rw [unkid,node_cols,shift,treeMap_map,a,treeMap_id,Tree.cols,t,List.tail_cons,← t,node_cols]

theorem peel_put (l : p < r) (u : Blocks w) : peel r p (putLayer r p w) = w := by
  obtain ⟨es,v⟩ := w
  induction es generalizing r with
  | nil =>
    have b : Base v := u.1
    rcases b with rfl|⟨bs,e⟩
    · rfl
    rw [put_nil,e,paintAll,List.map_cons,paint_nil,peel_cons,
      if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])]
    change Layer.mk [] (R5ZBTZone.rename r p (paintAll r p ([]::bs))) = _
    rw [unpaint l,← e,node_cols]
  | cons d es ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp u.2
    obtain ⟨a,b⟩ := split_segment (high_shift l h) (put_exit (w:=⟨es,v⟩) u.1 (r+width d) p)
    have k : r+1+(shift 1 (r-1) (.node d.cols.tail)).cols.length = r+width d := by
      have y := pos h;unfold width at *;rw [shift,cols_length_map_E3,Tree.cols,List.length_tail];omega
    rw [put_cons,List.cons_append,peel_cons,if_pos rfl];dsimp only
    rw [a,b,k,ih (by omega) ⟨u.1,t⟩,unkid_shift (by omega) h]

theorem put_low (u : Base w.val) (r : ℕ) : (putLayer r 1 w).takeWhile keep = [] := by
  obtain ⟨es,v⟩ := w;change Base v at u
  cases es with
  | nil =>
    rw [put_nil];rcases u with rfl|⟨bs,e⟩
    · rfl
    rw [e,paintAll,List.map_cons,paint_nil,List.takeWhile_cons,if_neg (by decide)]
  | cons => rw [put_cons,List.cons_append,List.takeWhile_cons,if_neg (by decide)]

theorem split_join (x : CleanHead h) (y : Blocks w) : head (join h w) = h ∧ layer (join h w) = w := by
  have k : head (join h w) = h := by
    rw [head,join,Tree.cols,List.takeWhile_append_of_pos x.2,put_low y.1,List.append_nil,node_cols]
  have z := split (join h w)
  rw [k,join,Tree.cols,List.append_cancel_left_eq] at z
  change low (join h w) = _ at z
  exact ⟨k,by rw [layer,k,z,peel_put (Nat.succ_lt_succ (pos x.1)) y]⟩

theorem Shape.inverse (u : Shape t) : packet (unpack t) = t := by
  induction u with
  | tail => rfl
  | @node h s t x y _ a b =>
    obtain ⟨p,q⟩ := split_join x y.blocks
    change packet ⟨join h (unpack s) :: (unpack t).kids,(unpack t).val⟩ = _
    rw [packet_cons (join_double x.1 y.blocks),p,q,a,show Layer.mk (unpack t).kids (unpack t).val = unpack t from rfl,b]

theorem tree_pack (x : CleanHead h) (y : Shape s) (b : Named.height (.node h s nilT) ≤ n) :
    tree (pack n (.node h s nilT)) = .node h s nilT := by
  obtain ⟨p,q⟩ := split_join x y.blocks
  rw [pack_eq b,tree_eq (join_double x.1 y.blocks),p,q,y.inverse]
end R5ZTreeBT
