import R5ZHistoryRange
/-! 原生底体中有完整匹配冠时，从真实地址取得任意跨度的两种原比较。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p z i : ℕ} {X A B P R T U S : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V E G J : Forest} {o y r : ColAddr}

theorem Selection.native (sel : Selection A b s P V (Phys.body E r))
    (std : IsStd E) (s0 : StackAt E r A) (get : E.colAt r = some b)
    (er : Early A.length s) (hi : two < s) (finish : Closes (A ++ [b]) (project A.length V) G)
    (vis : VisibleRoot r X.length o) (seq : Schedule X a (Phys.body E o) L H) (le : X.length ≤ A.length) :
    Action A b s V G ∧ Archive X.length (Phys.body E o) L A b s V := by
  obtain ⟨y,u,m,h,g⟩ := sel.at_source s0 get
  have f := Protect.shorter_formed (Protect.native_body_formed (std_inL std).2.1 y) g.subset
  have n := native_order std y
  rw [← u.equation m,PhysBT.row,List.length_append,List.length_append,List.length_singleton,crown,
    head_relative (by omega) _ er,reply] at n
  exact ⟨⟨s0.sound (std_inL std).1 get,er,bill_sorted n (List.prefix_append _ _),hi,formed_back f,finish⟩,
    space_archive std u m g (prefix_resolution vis s0 h) seq rfl le er⟩

/-- 新件 G 无须属于标准表。其物理要求为形状、实父排序和实际首列覆盖。 -/
theorem native_history (std : IsStd E) (s0 : StackAt E r A) (get : E.colAt r = some b)
    (sel : Selection A b s P V (Phys.body E r)) (er : Early A.length s) (hi : two < s)
    (finish : Closes (A ++ [b]) (project A.length V) G) (vis : VisibleRoot r X.length o)
    (acc : Account X a (Phys.body E o) L H) (pre : X ++ [a] <+: A ++ [b])
    (book : Booked X.length A.length s G L) (grade : Graded (A ++ [b]).length G)
    (ch : Checks X.length H (A ++ [b]) G) (v : Place (A ++ [b]).length G B c F)
    (e : Exit (A ++ [b] ++ B) c i X.length) (t : Needed (A ++ [b] ++ B) c i X.length)
    (k : Eligible X.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound X.length (Phys.body E o) L (A ++ [b] ++ B) c i F := by
  obtain ⟨g,old⟩ := sel.native std s0 get er hi finish vis acc.steps (by simpa using pre.length_le)
  exact recover acc pre g book old ch (graded_masks _ _ grade) v e t k

end R5Z.History
