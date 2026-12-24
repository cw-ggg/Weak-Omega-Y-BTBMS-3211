import R5WLetterRowsCheck
/-! 从标准森林的段分解和完整兄弟块比较验证附加程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5WLetterRows
open R5WInternal R5WCode R5WKeys R5WPrices R5WHistory OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R4Validity Encodable Denumerable
open R5WSmallLetters (sibling restore SecondAt shape_std local_bound decompose tail_head pre)
open scoped R5WCode
noncomputable section
variable {E : Forest} {e : EntryAddr} {j k r : Nat} {z : Cell}

theorem lit_std (j : Nat) : lit StdM j = j := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg Nat.succ h

theorem small_std {c xs : Column} {a : ColAddr} (atC : E.colAt a = some c)
    (h : Parent StdM (encode (col c)) StdM.zero r)
    (s : cursor (actualKeys E a) one = 1 ∧ ∀ q, (parents E a)[1]? = some q → SecondAt r xs q) :
    Small StdM r (encode (col c)) := by
  have bare : StdM.right (get StdM (encode (col c)) StdM.zero) = StdM.zero := by
    by_contra ne
    have m := kept_std atC ((parent_std atC).mp h) (.inr ne)
    rw [s.1] at m; exact Nat.not_succ_le_zero _ m
  refine ⟨bare,?_⟩
  by_cases l : len StdM (encode (col c)) = StdM.one
  · exact .inl l
  have len' : 1 < (parents E a).length := by
    have a' := h.1
    simp only [len_col,entries,List.length_map] at a' l
    change 0 < c.length at a'
    change ¬c.length = 1 at l
    simp only [parents,atC,Option.getD_some,List.length_map];omega
  have g := List.getElem?_eq_getElem len'
  obtain ⟨q,H,t,_,le,lt⟩ := s.2 _ g
  exact .inr ⟨_,le.trans_lt lt,(parent_std atC).mpr g⟩

theorem cut_std {cs : List Column} (std : IsStd E) (atH : E.entryAt e = some z)
    (cols : z.2.cols = List.replicate j (R5WColors.pair (e.col.num 0)) ++ cs)
    (sh : cs = [] ∨ ∃ c t, cs = c :: t ∧ R5WColors.SmallRoot (e.col.num 0) c) :
    Cut StdM (lit StdM j) (e.col.num 0) (encode (enc z.2)) := by
  have length : z.2.cols.length = j + cs.length := by rw [cols,List.length_append,List.length_replicate]
  change Cut StdM (lit StdM j) (e.col.num 0) (R5WBranches.code z.2)
  rw [Cut,lit_std,R5WBranches.length]
  refine ⟨by omega,?_,?_⟩
  · intro k l
    have e : z.2.cols[k]? = some (R5WColors.pair (e.col.num 0)) := by
      rw [cols,List.getElem?_append_left (by simpa using l),List.getElem?_replicate,if_pos l]
    have h : k < z.2.cols.length := by omega
    rw [R5WBranches.cellAt h,Option.some.inj ((List.getElem?_eq_getElem h).symm.trans e)]
    simp only [R4Validity.col,R5WColors.pair,List.map_cons,R4Validity.cell,enc_empty];rfl
  rcases sh with rfl|⟨c,t,rfl,shape⟩
  · simp only [List.length_nil,Nat.add_zero] at length
    constructor
    · intro h;omega
    intro k l a;omega
  let r := e.col.num 0
  obtain ⟨xs,h⟩ : ∃ xs, c = (r,.empty)::xs := by
    rcases shape with h|⟨q,F,ys,_,h⟩ <;> exact ⟨_,h⟩
  subst c
  have first : E.colAt (R5WSmallLetters.place e j) = some ((r,.empty)::xs) := restore (k := 0) atH cols rfl
  have atK (k) (l : k < z.2.cols.length) : E.colAt (R5WSmallLetters.place e k) = some z.2.cols[k] := by
    rw [R5WSmallLetters.place,Tree.colAt,Tree.forestAt_heightPath,Tree.heightAt,atH,Option.map_some,
      Option.bind_some];exact List.getElem?_eq_getElem l
  constructor
  · intro l
    rw [R5WBranches.cellAt l,parent_std (atK _ l)]
    simp [parents,first,r,show StdM.zero = 0 from rfl]
  intro k l a h
  rw [R5WBranches.cellAt l] at h ⊢
  exact small_std (atK _ l) h (sibling std shape first ((parent_std (atK _ l)).mp h) rfl a)

/- 沿用 R5WSmallLettersStandard 的逐格文字证明，同一 j 同时记录物理列。 -/
theorem fits_std {n : Nat} (std : IsStd E) (bound : R5WColors.Bounded (n+1) E)
    (atH : E.entryAt e = some z) : Fits StdM n (e.col.num 0) (encode (enc z.2)) := by
  obtain ⟨cs,cols,sh⟩ := R5WColors.physical bound (std_inL std).2.1 atH
  let r := e.col.num 0
  let j := R5WColors.band n (relKey r z.2)
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,?_,cut_std std atH cols sh⟩
  rw [expr,compute_std,ofNat_encode]
  rcases sh with rfl|⟨c,t,rfl,shape⟩
  · left
    rw [tapeCap,R5WInternal.cap_std,expr,compute_std,ofNat_encode,decompose cols]
    have h : traverse (enc (.node [])) = [] := by rw [enc_node,traverse_eq];rfl
    rw [h,List.append_nil]
  obtain ⟨xs,h⟩ : ∃ xs, c = (r,.empty)::xs := by
    rcases shape with h|⟨q,H,ys,_,h⟩ <;> exact ⟨_,h⟩
  subst c
  have lo := local_bound std atH cols shape rfl
  have eq := (decompose cols).trans (congrArg (traverse (capWord j.val r) ++ ·) (tail_head r xs t))
  rcases shape with h|⟨q,H,ys,l,h⟩
  · cases h
    refine shape_std (v := (0,0)) (ws := traverse (enc (.node t))) ?_ (.inl rfl) (Nat.zero_le _) ?_
    · rw [eq,show tape (R4Validity.col []) = [] from rfl]; simp only [List.append_assoc,List.nil_append,List.cons_append]; rfl
    intro u v a b
    obtain ⟨_,_,_,bad,_⟩ := lo u v a b
    contradiction
  cases h
  have hd : ∃ ys', tape (R4Validity.col ((q,H)::ys)) = (2,q+1)::ys' := by
    simp only [tape,entries,List.map_cons,List.flatMap_cons,R4Validity.cell]; exact ⟨_,rfl⟩
  obtain ⟨us,f⟩ := hd
  rw [f] at eq
  refine shape_std (v := (2,q+1)) (ws := us ++ [(0,0)] ++ traverse (enc (.node t)))
    ?_ (.inr rfl) l ?_
  · simpa only [List.append_assoc,List.cons_append] using eq
  intro u v a b
  obtain ⟨w,_,_,g,h,_⟩ := lo u v a b
  cases g; change u.2 ≤ q+1; omega

theorem row_fits {n : Nat} (std : IsStd E) (bound : R5WColors.Bounded (n+1) E)
    {π : Route} {p : R5WHistory.Line} {F : Forest} (v : Context E π p F) (l : j < F.cols.length) :
    ∀ i < len StdM (get StdM (lineCode p F) (p.length+j)), Fits StdM n (p.length+j)
      (StdM.right (get StdM (get StdM (lineCode p F) (p.length+j)) i)) := by
  intro i h
  have a := List.getElem?_eq_getElem l
  have eq := stack_get (v.look a)
  rw [show get StdM (lineCode p F) (p.length+j) = _ from eq] at h ⊢
  rw [len_col] at h
  rw [first_height _ _ h]
  have u : i < F.cols[j].length := by rw [entries,List.length_map] at h; exact h
  simp only [entries,List.getElem_map,R4Validity.cell]
  have t : E.entryAt ⟨⟨π,j⟩,i⟩ = some F.cols[j][i] := by
    rw [Tree.entryAt,v.current a,Option.bind_some];exact List.getElem?_eq_getElem u
  have b := fits_std std bound t
  rw [show (⟨⟨π,j⟩,i⟩ : EntryAddr).col.num 0 = _ from v.number j] at b
  exact b

theorem check_std {n : Nat} (std : IsStd E) (bound : R5WColors.Bounded (n+1) E) :
    Check StdM n (encode (enc E)) := by
  intro k h
  rw [len_std,index_cells,List.length_map] at h
  simp only [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,R5WHistory.ticket,← show StdM.pair = Nat.pair from rfl,StdM.left_pair,StdM.right_pair]
  obtain ⟨π,p,F,v,u⟩ := realized (List.getElem_mem h)
  rw [u]
  simp only [stack_len,List.length_append]
  intro t lt lo
  rw [columns,List.length_map] at lt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp lo)
  simpa only [lineCode,get_std,List.getD_eq_getElem?_getD] using row_fits std bound v (j := j) (by omega)

def extra (n : Nat) : Extra n where
  check B := Check B n
  pr := check_pr n
  std := by
    intro _ path
    obtain ⟨E,rfl,s,b⟩ := R5WColors.descendants path
    exact check_std s b
end
end R5WLetterRows
