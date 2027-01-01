import R5ZFrontBTReturnRun

/-! 完整原生后缀与物理 View 的相对底体在出口上相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5ZSupportBT (removeBase remove_le shrink old spanBefore word_remove)
open R5ZFan (tall)
variable {n z i p u : ℕ} {P R : Stack} {F G X : Forest} {c : ColAddr}

theorem shrink_join (n : ℕ) (s t : List Atom) :
    shrink n (s ++ t) = shrink n s ∨ shrink n (s ++ t) = shrink n s ++ shrink n t := by
  induction s with
  | nil => exact .inr rfl
  | cons a s ih =>
    have e (l : List Atom) : shrink n (a::l) =
        if old n a then [GAtom.map (· - n) a] else GAtom.map (· - n) a :: shrink n l := by
      have eq : spanBefore n (a::l) = if old n a then 1 else spanBefore n l + 1 := rfl
      rw [shrink,eq];split <;> rfl
    rw [List.cons_append,e,e];split
    · exact .inl rfl
    exact ih.imp (fun h => by rw [h]) (fun h => by rw [h];rfl)

theorem cut_low (e : top (removeBase n (forest R)) = Tree.empty) (P : Stack) :
    cutBody n (forest (P ++ R)) = cutBody n (forest P) := by
  rcases shrink_join n (gword (forest P)) (gword (forest R)) with h|h
  · apply congrArg top;apply gword_injective
    rw [word_remove,word_remove,forest,R5ZBTFirst.gword_append];exact h
  let L := removeBase n (forest P)
  let T := removeBase n (forest R)
  have eq : removeBase n (forest (P ++ R)) = forest (L.cols ++ T.cols) := by
    apply gword_injective
    rw [forest,forest,word_remove,R5ZBTFirst.gword_append,R5ZBTFirst.gword_append,
      R5ZPaste.node_cols,R5ZPaste.node_cols]
    unfold L T;rw [word_remove,word_remove];exact h
  have a : T.cols.takeWhile tall = [] := Tree.node.inj e
  rw [cutBody,eq,top,forest,Tree.cols,List.takeWhile_append];split
  · rename_i b;rw [a,List.append_nil,←(List.takeWhile_prefix _).eq_of_length b];rfl
  rfl

theorem remove_exit (e : ∀ c T, R = c::T → below n c = false) :
    top (removeBase n (forest R)) = Tree.empty := by
  have l : forest R ≤ shift 0 n (forest [[(0,Tree.empty)]]) := by
    cases R with
    | nil => exact empty_le_D3 _
    | cons a R =>
      have h := e a R rfl
      rw [R5Z.Phys.shift_cols,forest,forest,board_le]
      apply le_of_lt;apply List.Lex.rel
      cases a with
      | nil => exact List.Lex.nil
      | cons d a =>
        apply List.Lex.rel
        apply Prod.Lex.left
        have k : d.1 < n := lt_of_not_ge (fun m => Bool.noConfusion ((decide_eq_true m).symm.trans h))
        simpa [shiftVal] using k
  have q := top_mono (remove_le.mpr l)
  exact le_antisymm q (empty_le_D3 _)

theorem cut_eq (n : ℕ) (R : Stack) : cutBody n (forest R) = cutBody n (R5Z.PhysBT.body n R) := by
  have e : ∀ c T, R.dropWhile (below n) = c::T → below n c = false := by
    intro c T h
    have k := List.head?_dropWhile_not (below n) R
    rw [h] at k;exact k
  have q := cut_low (remove_exit e) (R.takeWhile (below n))
  rw [List.takeWhile_append_dropWhile] at q;exact q

theorem outlet_body (F : Forest) (c : ColAddr) : outlet F c = cutBody (c.num 0) (R5Z.Phys.body F c) := by
  have s : stays (c.num 0) = below (c.num 0) := by
    funext a;cases a with
    | nil => rfl
    | cons a c => cases a;rfl
  rw [R5Z.Phys.body,segment,s];exact cut_eq _ _

theorem place_at (z : ℕ) (h : F.colAt c = some (duo u p)) :
    At z F (cutBody (c.num z) (after F c)) := by
  obtain ⟨π,j⟩ := c
  induction π generalizing z F with
  | nil =>
    change F.cols[j]? = _ at h
    have a := View.here (b:=z) (F:=F) h
    have k := (List.getElem?_eq_some_iff.mp h).1
    refine ⟨_,_,_,_,⟨_,_,a⟩,?_⟩
    rw [List.length_take,min_eq_left k.le];exact cut_eq _ _
  | cons e π ih =>
    obtain ⟨i,k⟩ := e
    rw [Tree.colAt,Tree.forestAt_cons] at h
    obtain ⟨G,a,m⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,b,d⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨C,r,g⟩ := Option.bind_eq_some_iff.mp b
    have y := ih (F:=e.2) (z+(i+1)) (by rw [Tree.colAt,d];exact m)
    obtain ⟨v,V⟩ := e
    change At _ V _ at y
    have l := (List.getElem?_eq_some_iff.mp r).1
    have t : At z F (cutBody ((⟨π,j⟩ : ColAddr).num (z+(i+1))) (after V ⟨π,j⟩)) := by
      rw [← R5Z.HistRun.unpack F,split_get r]
      apply At.inside (List.mem_of_getElem? g)
      rw [List.length_take,min_eq_left l.le, Nat.add_assoc];exact y
    simpa only [ColAddr.num,List.map_cons,List.sum_cons,after,follow,Tree.forestAt_cons,r,
      Option.bind_some,g,d,Option.getD_some,Nat.add_assoc] using t

theorem at_zero : At 0 F X ↔ ∃ c u p, F.colAt c = some (duo u p) ∧ X = outlet F c := by
  constructor
  · rintro ⟨B,u,p,H,⟨t,j,k⟩,rfl⟩
    have f : R5Z.Phys.Frame F [] [] := ⟨rfl,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    obtain ⟨d,_,s,g,e⟩ := view_at f rfl k
    refine ⟨_,_,_,g,?_⟩
    rw [outlet_body,e,←s.len,List.nil_append,Nat.zero_add]
  rintro ⟨c,u,p,h,rfl⟩;exact place_at 0 h
end R5ZFrontBTReturn
