import R5WHistoryCursor

/-! Standard verification of each state of the two-cursor program. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA TBMS.Native
open TBMSY.BTBMS.NER.Raw
noncomputable section
variable {m : Nat} (D : Decoder m) {x t i j k l : Nat} {s q : Column}

def output (r d : Nat) (xs ys : List Entry) := ((retain r d xs ys).head?.getD (0,.nil)).1

theorem readAt_std (h : get StdM x i = encode s) (t : Nat) (q : Column) (k j l : Nat) :
    readAt StdM (args StdM x t (encode q) k) i j l = output (i+1) (t-i)
      (s.entries.drop j) ((q.entries.take k).drop l) := by
  let p : Point := ((((x,t),encode q,k),i),j,l)
  change cursor StdM (encode p) = _
  rw [cursor,compute_std,ofNat_encode,result]
  rw [get_std] at h
  simp only [p,h,ofNat_encode,output]

theorem diff_std (t i : Nat) : diff StdM (StdM.pair t i) = t-i := by
  rw [diff,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair]

theorem first_move (r d : Nat) (y : Expr) : StdM.left (move StdM r d (encode y)) =
    encode (TBMSY.BTBMS.NER.Raw.raise r d y) := by
  rw [move_std,raisedPair,ofNat_encode];exact StdM.left_pair _ _

theorem first_height (c : Column) (i : Nat) (l : i < c.entries.length) :
    StdM.right (get StdM (encode c) i) = encode c.entries[i].2 := by
  rw [get_col c i l];exact StdM.right_pair _ _

theorem advance_std (h : get StdM x i = encode s) (b : k < q.entries.length) (t j l : Nat) :
    Advance StdM D (args StdM x t (encode q) k) i j l := by
  have out := readAt_std h t q k
  have f : StdM.left (StdM.left (args StdM x t (encode q) k)) = x := by simp [args,StdM.left_pair]
  have g : StdM.right (StdM.left (args StdM x t (encode q) k)) = t := by simp [args,StdM.left_pair,StdM.right_pair]
  have u : StdM.left (StdM.right (args StdM x t (encode q) k)) = encode q := by simp [args,StdM.left_pair,StdM.right_pair]
  have v : StdM.right (StdM.right (args StdM x t (encode q) k)) = k := by simp [args,StdM.right_pair]
  simp only [Advance,f,g,u,v,h,diff_std,len_col,out]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [List.drop_length,output,retain];rfl
  · rintro rfl
    have len : (q.entries.take l).length = l := by rw [List.length_take,min_eq_left b.le]
    rw [List.drop_eq_nil_of_le len.le,output,retain_nil];exact answer_std s j
  intro a z
  refine ⟨fun _ _ => shift_std ..,core_std D _,core_std D _,?_⟩
  have lt : l < (q.entries.take k).length := by rw [List.length_take,min_eq_left b.le];exact z
  rw [first_height _ _ a,first_height _ _ (z.trans b),first_move,D.compare.std,precedes,
    ofNat_encode,ofNat_encode,encode_injective.eq_iff]
  simp only [ExprLt,output,show StdM.S = Nat.succ from rfl,List.drop_eq_getElem_cons a,
    List.drop_eq_getElem_cons lt,List.getElem_take]
  rw [retain,← cmp_eq_iff,Ne,encode_injective.eq_iff,← cmp_eq_iff]
  cases hcmp : TBMS.Native.cmp (TBMSY.BTBMS.NER.Raw.raise (i+1) (t-i) s.entries[j].2) q.entries[l].2 <;>
    simp only [Nat.succ_eq_add_one,reduceCtorEq,not_true,not_false_eq_true,false_implies,
      true_implies,implies_true,and_self]

theorem cursor_std (x t c k i : Nat) (lt : i < t) (h : k < len StdM c) :
    Cursor StdM D (args StdM x t c k) i := by
  obtain ⟨q,rfl⟩ : ∃ q : Column, encode q = c := ⟨_,encode_ofNat _⟩
  have a : StdM.right (StdM.left (args StdM x t (encode q) k)) = t := by
    rw [args,StdM.left_pair,StdM.right_pair]
  rw [len_col] at h
  refine ⟨by rw [a,diff_std,add_std];omega,?_,?_⟩
  · let u : Args := ((x,t),encode q,k)
    let p : Point := ((u,i),0,0)
    change reply StdM (encode u) i = cursor StdM (encode p)
    rw [reply_eq,cursor,compute_std,ofNat_encode];rfl
  intro j _ l _
  exact advance_std D (encode_ofNat _).symm h t j l
end
end R5WHistory
