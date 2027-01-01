import R5ZGraftBTEdge

/-! 起点的附高列及首双裸单独核查，其余旧外列的上升付款不能落在移号间隙。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
theorem early (e : E.cols = []::peak n::doubleRoot::ds) (up : IsUpward E (outer 1) k 0) :
    test E (outer 1) (outer 0) k 0 := by
  have z : E.colAt (outer 0) = some [] := by change E.cols[0]? = _;rw [e];rfl
  have a : E.colAt (outer 1) = some (peak n) := by change E.cols[1]? = _;rw [e];rfl
  have h : k = 1 := by
    obtain ⟨_,t,g⟩ := isUpward_iff_parents_D7.mp up
    rw [parents,a] at t g
    exact t.eq_or_lt.resolve_right fun b => Nat.not_lt_zero _ (g _ (List.getElem?_eq_getElem b))
  rw [test,h,suffix,suffix,R5Z.Phys.raw,R5Z.Phys.raw,a,z,Option.getD_some,Option.getD_some,List.drop_nil,
    follow,follow,outer_num,ker_shift_node,board_le]
  change board ([] :: E.cols.drop 2) ≤ board ([] :: (E.cols.drop 1).map _)
  rw [e];exact le_of_lt (List.Lex.cons (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (show 0 < 1 by decide))))))

theorem outer_two (e : E.cols = []::peak n::doubleRoot::ds) : test E (outer 2) (outer 1) 0 1 := by
  have z : E.colAt (outer 1) = some (peak n) := by change E.cols[1]? = _;rw [e];rfl
  have a : E.colAt (outer 2) = some doubleRoot := by change E.cols[2]? = _;rw [e];rfl
  rw [test,suffix,suffix,query,cutQuery_zero,R5Z.BT.pos,cursor_nil_right,R5Z.Phys.raw,R5Z.Phys.raw,
    a,z,Option.getD_some,Option.getD_some,List.drop_zero,List.drop_zero,ker_shift_node,board_le]
  apply le_of_lt;apply List.Lex.rel;apply List.Lex.rel;apply Prod.Lex.lt_iff.mpr
  right;refine ⟨rfl,?_⟩;rw [topH,List.replicate_succ];rfl

theorem old_test (u : DoubleBlock d) (a : Admission (anchor n) x d) (w : Barrier x.val.val cs)
    (l : Left x.val.val c) (up : IsUpward (add x.val.val cs) c k q) (lev : InLevel c k q)
    (path : Along (add x.val.val cs) c k q) (res : c.resolve 0 q = some o) :
    test (add x.val.val cs) c o k q := by
  by_cases h : ∃ t, c = outer t
  · obtain ⟨t,rfl⟩ := h
    have lt := ColAddr.resolve_lt res;rw [outer_num] at lt
    have eq := Option.some.inj (res.symm.trans (outer_path.mpr lt));subst o
    have e : (add x.val.val cs).cols = []::peak n::doubleRoot::((rem 2 d).cols ++ cs) := by
      rw [add,Tree.cols,initial u a];rfl
    rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl|v
    · have : q = 0 := by omega
      subst q;exact early e up
    by_cases b : q = 1
    · subst q
      by_cases f : t = 2 ∧ k = 0
      · obtain ⟨rfl,rfl⟩ := f;exact outer_two e
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le v
      have g := left_path l path
      rw [a.2.2] at g
      have eq : outer (2+i) = spot (anchor n).val.val (outer i) := by rw [spot,length_two];rfl
      rw [eq] at g
      obtain ⟨j,e,_⟩ := lower_along (positive a.1) (std_inL (original a)).1
        (by rw [outer_num];omega) g
      cases j with
      | zero => contradiction
      | succ j => rw [ren_pos (positive a.1),length_two] at e;omega
    apply left_test x.val.property l up lev path res
    intro i g
    obtain rfl := congrArg ColAddr.col g
    exact edge u a w l lt v b
  exact left_test x.val.property l up lev path res (fun t e => (h ⟨t,e⟩).elim)
end R5ZGraftBT
