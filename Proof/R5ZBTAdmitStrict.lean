import R5ZBTAdmitPaid
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

theorem short_lt {α : Type} [LinearOrder α] {L R : List α} (e : L < R) (v : L.length < n) :
    L < R.take n := by
  induction L generalizing n R with
  | nil => cases n <;> cases R <;> simp_all
  | cons a L ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases R with
      | nil => exact (List.not_lt_nil _ e).elim
      | cons b R =>
        rw [List.take_succ_cons,List.cons_lt_cons_iff]
        exact (List.cons_lt_cons_iff.mp e).imp_right (fun h => ⟨h.1,ih h.2 (by simpa using v)⟩)

theorem short_prefix (e : A < B) (v : mu A < n) : A < safePrefix B n := by
  rw [← word_lt_iff,word_safePrefix];exact short_lt ((word_lt_iff _ _).mpr e) v

theorem material_lt (h : A.cols.head? = some []) (l : material n E < A) :
    E < shift 0 n (.node A.cols.tail) := by
  refine ((material_le h).mp l.le).lt_of_ne ?_
  intro r;rw [material,r,remove_shift,root_tail h] at l;exact lt_irrefl _ l

theorem suffix_split (m : c ∈ E.colAddrs) :
    localSuffix E c = .node (R5Z.Phys.raw E c :: follow E c) := by
  obtain ⟨u,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  have q : ((E.forestAt c.path).getD Tree.empty).cols[c.col]? = some u := by
    rw [Tree.colAt] at g;cases h : E.forestAt c.path <;> simp_all
  obtain ⟨l,b⟩ := List.getElem?_eq_some_iff.mp q
  rw [localSuffix,List.drop_eq_getElem_cons l,b,R5Z.Phys.raw,g];rfl

theorem first_empty (h : E.cols.head? = some []) (z : 0 < n) :
    (safePrefix E n).cols.head? = some [] := by
  obtain ⟨cs⟩ := E
  obtain ⟨r,k⟩ := List.head?_eq_some_iff.mp h
  change cs = _ at k;subst cs;cases n with
  | zero => omega
  | succ n => rfl

theorem cap_positive (h : E.cols.head? = some []) (m : c ∈ E.colAddrs)
    (t : R5Z.Phys.raw E c ≠ []) : 0 < capPos E c 0 := by
  obtain ⟨L,R,e,_,b⟩ := wordDecomp_E5 m
  rw [capPos_zero_E5 b]
  apply List.length_pos_of_ne_nil
  intro r;subst L
  rw [suffix_split m] at e
  obtain ⟨v,u⟩ := List.head?_eq_some_iff.mp h
  obtain ⟨p,z,w⟩ := List.exists_cons_of_ne_nil t
  obtain ⟨j,G⟩ := p
  rw [w,List.nil_append] at e
  conv_lhs at e => rw [← node_cols E,u]
  simp [word,wordAt,wordCols,wordCol,depthShift] at e

theorem after_spot (A : Forest) (m : a ∈ d.colAddrs) :
    after (adjoin A d) (spot A a) = shift 1 (off A) (after d a) := by
  have e := spot_suffix A d a
  rw [suffix_split ((spot_mem _ _ _).mpr m),suffix_split m,ker_shift_node,List.map_cons] at e
  rw [after,after,ker_shift_node,(List.cons.inj (Tree.node.inj e)).2]

theorem rest_smaller (m : a ∈ d.colAddrs) :
    mu (material (a.num 0+1) (after d a)) ≤ mu (localSuffix d a) := by
  have e (z : ℕ) (F : Forest) : mu (removeBase z F) ≤ mu F := by
    rw [mu_eq_length_gword,word_remove,shrink,List.length_map,List.length_take,mu_eq_length_gword];omega
  rw [material,rooted,show ∀ r : List Column, [] :: r = [[]] ++ r from fun _ => rfl,
    mu_app,mu_cols,suffix_split m,show R5Z.Phys.raw d a :: follow d a = [R5Z.Phys.raw d a] ++ follow d a from rfl,mu_app]
  exact Nat.add_le_add (mu_pos_E2 (F:=.node [R5Z.Phys.raw d a]) (by simp [Tree.cols])) (e (a.num 0+1) (after d a))

abbrev bound (E : Forest) (c : ColAddr) := capPos E c 0 + mu (localSuffix E c)

theorem empty_head (s : Strong x.val.val) (d : Forest) :
    (adjoin x.val.val d).cols.head? = some [] := by
  obtain ⟨_,e,_⟩ := clean_cols ((strong_raw _).mp s).1
  rw [adjoin,Tree.cols,e];rfl

theorem paid_bound (s : Strong x.val.val) (t : Supplied d)
    (u : Up x.val.val d a k 0) (path : Along (adjoin x.val.val d) (spot x.val.val a) k 0)
    (r : best d < adjoin x.val.val d) :
    let T := adjoin x.val.val d
    let c := spot x.val.val a
    let U := safePrefix T (bound T c)
    U.cols.head? = some [] ∧ after T c < shift 0 (c.num 0) (.node U.cols.tail) := by
  let T := adjoin x.val.val d
  let c := spot x.val.val a
  have m := (isUpward_iff_parents_D7.mp u).1
  have l := (spot_mem _ _ _).mp m
  have ne : R5Z.Phys.raw T c ≠ [] := by
    rw [show T = adjoin x.val.val d from rfl,show c = spot x.val.val a from rfl,spot_raw,treeMapCol_eq_map,ne_eq,List.map_eq_nil_iff]
    exact inside_col s t l
  have v := cap_positive (empty_head s d) m ne
  have b := rest_smaller l
  have y : mu (material (a.num 0+1) (after d a)) < bound T c := by
    unfold bound T c;rw [spot_suffix,shift,mu_map];omega
  have h := short_prefix (lt_of_le_of_lt (paid s t u path) r) y
  have e := first_empty (empty_head s d) (show 0 < bound T c by omega)
  refine ⟨e,?_⟩
  have z := (shift_lt_shift 1 (off x.val.val)).mpr (material_lt e h)
  have eq := gap_comp (x:=0) (u:=1) (z:=a.num 0 + 1) (off x.val.val) (by decide) (by omega)
    (.node (safePrefix T (bound T c)).cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero] at eq
  rw [eq,← after_spot _ l,← pos_num (positive s)] at z
  exact z
end R5ZBTAdmit
