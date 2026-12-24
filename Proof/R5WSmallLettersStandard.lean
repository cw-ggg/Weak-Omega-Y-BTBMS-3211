import R5WSmallLettersTest
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WSmallLetters
open R5WInternal R5WCode R5WKeys R5WPrices R5WHistory OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R4Validity Encodable Denumerable
open scoped R5WCode
noncomputable section
variable {E : Forest} {e : EntryAddr} {j k r : Nat} {z : Cell}

def pre (r : Nat) : Tape := [(1,0),(2,r+1),(0,0)]

theorem shape_std {w : Tape} {v : Token} {ws : Tape}
    (eq : w = (traverse (capWord j r) ++ pre r) ++ v::ws)
    (tag : v.1 = 0 ∨ v.1 = 2) (le : v.2 ≤ r)
    (small : ∀ t ∈ w, 0 < t.2 → t.2 ≤ r → t.2 ≤ v.2) : Shape StdM j r (spool w) := by
  let a := (traverse (capWord j r) ++ pre r).map encode
  have ep : pivot StdM r j = a.length := by
    simp only [pivot,tapeCap,R5WInternal.cap_std,expr,compute_std,ofNat_encode,len_std,spool_cells,List.length_map,
      a,List.length_append];rfl
  have ew : cells (spool w) = a ++ encode v :: ws.map encode := by rw [spool_cells,eq,List.map_append];rfl
  have h : get StdM (spool w) (pivot StdM r j) = StdM.pair v.1 v.2 := by
    rw [get_std,ep,ew,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have b : ∃ t, cells (tapeCap StdM r (j+1)) = a ++ t := by
    rw [tapeCap,R5WInternal.cap_std,expr,compute_std,ofNat_encode,spool_cells,R5WPrices.cap_step]
    change ∃ t, ((traverse (capWord j r) ++ (pre r ++ [(2,r+1),(0,0),(0,0)])).map encode) = a ++ t
    rw [← List.append_assoc,List.map_append];exact ⟨_,rfl⟩
  obtain ⟨t,q⟩ := b
  unfold Shape
  dsimp only
  rw [h,StdM.left_pair,StdM.right_pair]
  right
  refine ⟨by rw [ep,len_std,ew,List.length_append,List.length_cons];omega,?_,tag,le,?_⟩
  · rw [ep]
    intro i l
    simp only [get_std,ew,q,List.getD_eq_getElem?_getD,List.getElem?_append_left l]
  intro i l
  rw [len_std,spool_cells,List.length_map] at l
  rw [get_std,spool_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem l,
    Option.map_some,Option.getD_some]
  change StdM.right (StdM.pair w[i].1 w[i].2) ≤ r → StdM.right (StdM.pair w[i].1 w[i].2) ≤ v.2
  rw [StdM.right_pair]
  intro low
  rcases (Nat.zero_le w[i].2).eq_or_lt with u|u
  · rw [← u];exact Nat.zero_le _
  exact small _ (List.getElem_mem l) u low

theorem tail_head (r : Nat) (xs : Column) (ts : List Column) :
    traverse (enc (.node (((r,.empty)::xs)::ts))) =
      pre r ++ (tape (R4Validity.col xs) ++ [(0,0)]) ++ traverse (enc (.node ts)) := by
  have h : traverse TBMS.Native.Expr.nil = [] := by rw [traverse_eq];rfl
  rw [traverse_eq,traverse_eq]
  simp only [columns,Tree.cols,List.map_cons,List.flatMap_cons,tape,entries,R4Validity.cell,enc_empty,h]
  simp only [List.nil_append,List.cons_append,pre]

theorem witness_std {n : Nat} (std : IsStd E) (bound : R5WColors.Bounded (n+1) E)
    (atH : E.entryAt e = some z) : Witness StdM n (e.col.num 0) (expr StdM (encode (enc z.2))) := by
  obtain ⟨cs,cols,sh⟩ := R5WColors.physical bound (std_inL std).2.1 atH
  let r := e.col.num 0
  let j := R5WColors.band n (relKey r z.2)
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,?_⟩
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

theorem row_witness {n : Nat} (std : IsStd E) (bound : R5WColors.Bounded (n+1) E)
    {π : Route} {p : R5WHistory.Line} {F : Forest} (v : Context E π p F) (l : j < F.cols.length) :
    ∀ i < len StdM (get StdM (lineCode p F) (p.length+j)), Witness StdM n (p.length+j)
      (expr StdM (StdM.right (get StdM (get StdM (lineCode p F) (p.length+j)) i))) := by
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
  have b := witness_std std bound t
  rw [show (⟨⟨π,j⟩,i⟩ : EntryAddr).col.num 0 = _ from v.number j] at b
  exact b

theorem check_std {n : Nat} (std : IsStd E) (bound : R5WColors.Bounded (n+1) E) :
    Check StdM n (encode (enc E)) := by
  intro k h
  rw [len_std,index_cells,List.length_map] at h
  simp only [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,ticket,← show StdM.pair = Nat.pair from rfl,StdM.left_pair,StdM.right_pair]
  obtain ⟨π,p,F,v,u⟩ := realized (List.getElem_mem h)
  rw [u]
  simp only [stack_len,List.length_append]
  intro t lt lo
  rw [columns,List.length_map] at lt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp lo)
  simpa only [lineCode,get_std,List.getD_eq_getElem?_getD] using row_witness std bound v (j := j) (by omega)

def extra (n : Nat) : Extra n where
  check B := Check B n
  pr := check_pr n
  std := by
    intro _ path
    obtain ⟨E,rfl,s,b⟩ := R5WColors.descendants path
    exact check_std s b
end
end R5WSmallLetters
