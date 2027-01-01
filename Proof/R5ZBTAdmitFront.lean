import R5ZBTAdmitRoot
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

open R5PointAnchor (child)

theorem front (p : DoubleBlock d) (A : Forest) : (double A).cols <+: (adjoin A d).cols := by
  obtain ⟨cs,e⟩ := (p.shifted (off A)).start
  rw [double,adjoin,Tree.cols,Tree.cols,show A.cols.length-1 = off A from rfl,e]
  exact ⟨cs,by simp⟩

theorem front_upper (p : DoubleBlock d) (s : Strong x.val.val) (l : ∀ b ∈ doubles x.val.val, d ≤ b)
    (k : best d < adjoin x.val.val d) : ∃ z : Cut, (double x.val.val).cols <+: z.val.val.cols ∧
    adjoin x.val.val d ≤ z.val.val := by
  by_cases n : doubles x.val.val = []
  · have u : doubleRoot ∉ x.val.val.cols := by
      have e := rebuild s
      rw [n] at e
      change Tree.node ((high x.val.val).cols ++ []) = _ at e
      rw [List.append_nil,node_cols] at e
      rw [← e];exact (R5ZFan.cut_spec x.val.val).1
    obtain ⟨y,h,v⟩ := high_cover s u p ((best_primary p).trans k.le)
    refine ⟨_,?_,v⟩
    obtain ⟨cs,g,_⟩ := clean_cols ((strong_raw _).mp s).1
    have j : 0 < (adjoin x.val.val d).cols.tail.length := by
      have b := (front p x.val.val).length_le
      rw [double,Tree.cols,List.length_append,List.length_singleton] at b
      have h := positive s
      unfold Present at h;rw [List.length_tail];omega
    obtain ⟨m,r⟩ := Nat.exists_eq_succ_of_ne_zero j.ne'
    rw [grows s h,r,Function.iterate_succ_apply',grow,double,Tree.cols,g,List.tail_cons]
    exact ⟨_,by simp; rfl⟩
  obtain ⟨ws,t,e⟩ := last_form n
  have m : t ∈ doubles x.val.val := by rw [e];simp
  have w : ∃ vs, letters x.val.val = vs ++ [t] := by
    rw [letters,e];split
    · cases ws with
      | nil => rw [List.nil_append,prepend];split;exact ⟨[_],rfl⟩;exact ⟨[],rfl⟩
      | cons a ws => rw [List.cons_append,prepend];split;exact ⟨_::a::ws,rfl⟩;exact ⟨a::ws,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨vs,b⟩ := w
  have q : x.val.val ≠ rootBT := by intro r;rw [r] at n;exact n rfl
  obtain ⟨a,z,o,g⟩ := last_again (show Image (vs ++ [t]) from ⟨x,⟨s,q⟩,by
    rw [scan_letters ((strong_raw _).mp s).1,b]⟩)
  obtain rfl := letters_inj s g.1 (b.trans o.symm)
  exact ⟨z,by rw [g.2.2];exact front (doubles_block ((strong_raw _).mp s).1 m) _,((adjoin_le _).mpr (l _ m)).trans_eq g.2.2.symm⟩

theorem front_miss (p : DoubleBlock d) (s : Strong x.val.val) (l : ∀ b ∈ doubles x.val.val, d ≤ b)
    (k : best d < adjoin x.val.val d) (f : ¬ Native (adjoin x.val.val d)) :
    ∃ y : Cut, (double x.val.val).cols <+: y.val.val.cols ∧ Miss (adjoin x.val.val d) y := by
  obtain ⟨z,u,t⟩ := front_upper p s l k
  obtain ⟨y,w,g⟩ := (miss_iff t).mp f
  refine ⟨y,?_,g⟩
  have v := (prefix_le (front p x.val.val)).trans_lt g.1
  rcases w.eq_or_lt with e|e
  · rw [e];exact u
  obtain ⟨vs,e0⟩ := u
  rw [← node_cols z.val.val,← node_cols y.val.val,← e0,board_lt] at e
  rw [← node_cols (double x.val.val),← node_cols y.val.val,board_lt] at v
  obtain ⟨ds,o,_⟩ := board_interval v.le e
  exact ⟨ds,o.symm⟩

theorem left_short (l : Left A c) (u : IsUpward E c k p) : (litCap E c k p).cols.length ≤ A.cols.length := by
  have m := (Tree.mem_colAddrs_iff _ _).mp (colAddrs_of_upward_E5 u).1
  obtain ⟨cs⟩ := E
  rw [litCap,litCapBody,if_pos m]
  obtain ⟨π,j⟩ := c
  cases π with
  | nil =>
    change j < A.cols.length at l
    rw [litCapAux_nil,Tree.cols,List.length_append,List.length_take,List.length_singleton];dsimp;omega
  | cons v π =>
    obtain ⟨i,b⟩ := v
    change i < A.cols.length at l
    rw [colAt_node_cons] at m
    obtain ⟨z,r⟩ := Option.isSome_iff_exists.mp m
    obtain ⟨⟨q,G⟩,e,_⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨col,h,w⟩ := Option.bind_eq_some_iff.mp e
    have t : (cs.getD i [])[b]? = some (q,G) := by rw [List.getD_eq_getElem?_getD,h];exact w
    rw [litCapAux_cons _ _ _ _ _ _ _ t,Tree.cols,List.length_append,List.length_take,List.length_singleton];omega

theorem front_success (s : Strong x.val.val) (t : Supplied d) (r : best d < adjoin x.val.val d)
    (u : IsUpward (adjoin x.val.val d) c k p) (v : InL (litCap (adjoin x.val.val d) c k p))
    (fr : (double x.val.val).cols <+: (litCap (adjoin x.val.val d) c k p).cols) :
    Success (litCap (adjoin x.val.val d) c k p) (localSuffix (adjoin x.val.val d) c) := by
  rcases side x.val.val c with l|⟨a,rfl⟩
  · have h := fr.length_le
    rw [double,Tree.cols,List.length_append,List.length_singleton] at h
    exact (Nat.not_succ_le_self _ (h.trans (left_short l u))).elim
  apply local_cap s t r u v
  intro z e
  subst k
  rw [zero_addr z,first_spot] at u fr
  have b := (litCap_colAt_self u).1
  obtain ⟨ds,g⟩ := fr
  rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← g,double,Tree.cols,List.append_assoc,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.take_zero,List.nil_append] at b
  simp [doubleRoot,lowRoot] at b
end R5ZBTAdmit
