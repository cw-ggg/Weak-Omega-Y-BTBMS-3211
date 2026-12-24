import R5WBranchesPaid
import R5WBranchesWalk

/-! Bounded validation of strict descent inside the closed pool. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WHistory R5WPool OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies Encodable Denumerable
open scoped R5WCode
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g h : Raw.Func}

def Check (x : N) := ∀ y ≤ x, ∀ b ≤ x, Seen R x b y → ∀ i < len R y, Closed R y i →
  ∀ j < len R y, Closed R y j → i < j →
  (Parent R (get R y j) R.zero (add R b i) ∨
   ∃ k < len R y, add R i k = j ∧ present R (site R y b i) k) →
  CleanLT R D (site R y b j) (site R y b i)

theorem check_pr : Raw.PRPred (fun A z => Check A D z) := by
  have v := Raw.PR.id.left
  have z := Raw.PR.id.right
  have i := v.right
  have b := v.left.right
  have y := v.left.left.right
  have t := site_pr y b i
  have d := parent_pr (get_pr y z) Raw.PR.zero (add_pr b i)
  have a := (((add_pr (i.comp v) z).eq v.right).and (present_pr (t.comp v) z)).exBound (len_pr y)
  have l := (closed_pr y z).imp ((i.lt z).imp ((d.or a).imp (clean_pr D (site_pr y b z) t)))
  have j := (closed_pr v.left.right z).imp (l.allBound (len_pr v.left.right))
  have e := (seen_pr v.left z v.right).imp (j.allBound (len_pr v.right))
  refine ((e.allBound v.succ).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V A s
  simp only [Check,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]

theorem layer_std {E : Forest} {b y : Nat} (a : Seen StdM (code E) b y) :
    ∃ π p F, Context E π p F ∧ b = List.length p ∧ y = code F := by
  obtain ⟨s,⟨j,h,e⟩,d,_,g⟩ := a
  rw [len_std,index_cells,List.length_map] at h
  rw [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some] at e
  obtain ⟨π,p,F,v,eq⟩ := realized (List.getElem_mem h)
  rw [eq,ticket] at e
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp e
  refine ⟨π,p,F,v,rfl,?_⟩
  obtain ⟨Y,rfl⟩ : ∃ Y : TBMS.Native.Expr, encode Y = y := ⟨_,encode_ofNat y⟩
  rw [stack_len,List.length_append,add_std,len_expr] at d
  apply congrArg encode
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  apply List.ext_getElem (Nat.add_left_cancel d.symm)
  intro i l t
  have z := g i (by rw [len_expr];exact l)
  rw [add_std,stack_get (c := (enc F).columns[i]) (by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem t]),
    get_expr _ _ l] at z
  exact encode_injective z.symm

theorem check_std {E : Forest} (std : IsStd E) : Check StdM D (code E) := by
  intro y _ b _ seen i _ ci j _ cj lt a
  obtain ⟨π,p,F,v,rfl,rfl⟩ := layer_std seen
  rcases a with par|⟨k,_,e,g⟩
  · rw [add_std] at par; exact strict D std v ci cj lt par
  rw [add_std] at e
  subst j
  have src := std_inL std
  have hi := ci.1
  rw [length] at hi
  have inB : (⟨π,i+k⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ :=
    (row_iff src).mpr ⟨lt.le,(present_iff src v hi).mp g⟩
  exact (clean_paid D src v cj src v ci).mpr (closed_descendant std (mem v hi) (closed_out v ci)
    (closed_out v cj) (block_mem.mp inB).2 (fun e => lt.ne' (congrArg ColAddr.col e))).1

def branchAudit : Extra m where
  check A x := Check A D x
  pr := check_pr D
  std := by
    intro x h
    obtain ⟨E,rfl,s,_⟩ := R5WColors.descendants h
    exact check_std D s
end
end R5WBranches
