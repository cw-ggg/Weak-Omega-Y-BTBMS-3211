import R5ZPasteCap

/-! 三裸展开、末笔处理与最小原生许可。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5ZFan R5ZSupportBT
open R4Validity (enc col)
open BTBMS (Tree Forest shiftVal)
open BTBMS.Scan
variable {x y a b : Cut} {d : Forest} {ds : List Forest}

noncomputable def copy (a : Expr) (F : Forest) :=
  (a.snoc duo).append (enc (shift 0 a.columns.length F))

theorem spawn (s : Tall x) : ∃ z, code z = copy (code x) (.node x.val.val.cols.tail) := by
  obtain ⟨t,h⟩ := ordinary s
  obtain ⟨cs,m⟩ := s.1.1
  have k := R5PointAnchor.cut_root m duo 1
  rw [← show code t = (code x).snoc (duo.snoc 1 .nil) from h] at k
  refine ⟨child t 1,?_⟩
  have v : (enc (.node x.val.val.cols.tail)).columns = cs := by
    rw [R4Validity.columns,Tree.cols,List.map_tail,← R4Validity.columns]
    exact congrArg List.tail m
  apply Scope.cols_inj
  rw [R5PointAnchor.next_code k,TBMSY.Band.list_columns,R5PointAnchor.recursion m,
    R5PointAnchor.blocks,List.append_nil,copy,Expr.columns_append,Expr.columns,
    ← R4Validity.raise_enc,raised_columns,v,List.append_assoc]
  rw [m];rfl

theorem cap_code (x : Cut) (F : Forest) :
    enc (adjoin x.val.val (lift F)) = ((code x).snoc duo).append
      (enc (shift 1 ((code x).columns.length-1) (capBT (.node F.cols.tail)))) := by
  apply Scope.cols_inj
  rw [adjoin,lift,R4Validity.columns,Tree.cols,Expr.columns_append,Expr.columns,code,
    R4Validity.columns,List.length_map,R4Validity.columns]
  cases capBT (.node F.cols.tail) with
  | node cs =>
    simp only [shift,Tree.map,Tree.cols,treeMapCols_eq_map,List.map_cons,List.map_append,
      double_shift,col_double,List.append_assoc,List.singleton_append]

theorem install_copy (s : Strong a.val.val)
    (v : code y = copy (code a) (.node x.val.val.cols.tail)) : Native (adjoin a.val.val (lift x.val.val)) := by
  have h : 0 < (code a).columns.length := by
    obtain ⟨_,m⟩ := ((strong_raw _).mp s).1.1
    rw [m];simp
  have k : R4Prefix.Path (enc (adjoin a.val.val (lift x.val.val))) (code y) := by
    rw [v,cap_code,copy]
    rcases cap_edit h (.node x.val.val.cols.tail) with e|e
    · rw [e]
    have g := R5PointAnchor.gen y
    rw [v,copy] at g
    apply (e.append ((code a).snoc duo)).path g
    · rw [Expr.columns_append,Expr.columns,List.length_append,List.length_append,List.length_singleton]
      have u {r : ℕ} {z w : Expr} (j : Edit r z w) : 0 < z.columns.length := by cases j <;> simp [Expr.columns]
      exact Nat.lt_add_of_pos_right (u e)
    rw [Expr.columns_append,List.getElem?_append_left (by simp [Expr.columns]),Expr.columns,
      Nat.add_sub_cancel,List.getElem?_concat_length]
  obtain ⟨z,u,_⟩ := R5PointAnchor.of_path k
  exact ⟨z,R4Validity.enc_injective u.symm⟩

theorem cap_native (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols) :
    Native (adjoin x.val.val (lift x.val.val)) := by
  obtain ⟨_,h⟩ := spawn (tall s u)
  exact install_copy s h

theorem cap_admission (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols) :
    ∃ y, Admission x y (lift x.val.val) := by
  obtain ⟨y,v⟩ := cap_native s u
  have p : Word [lift x.val.val] := by
    simpa [R5ZFan.Word] using lift_block ((strong_raw _).mp s).1
  have z := encode_append (x:=y) s u p (by rw [← v,adjoin,Tree.cols,emit_cons];simp [emit])
  refine ⟨y,s,⟨z.1,?_⟩,v.symm⟩
  intro k;have f := z.2.2;rw [k] at f;contradiction

theorem cap_reinsert (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols) :
    Least (lift x.val.val) x := by
  obtain ⟨_,k⟩ := cap_admission s u
  exact (cap_least s u k).1

theorem recover_least (s : Strong x.val.val) (e : letters x.val.val = d :: ds) (u : Least d a) :
    joinAt a.val.val d ds = x.val.val := by
  refine R5ZFan.recover_least s e u ?_
  rintro rfl t k
  obtain ⟨b,f,g,_,n⟩ := high_spec s
  obtain rfl : b = t := raw_injective (f.symm.trans k)
  rw [f];exact cap_admission g n
end R5ZPaste
