import R5WBranchesLocal
import R5WPoolStandard

/-! The actual cleared scripts and the local pool program. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WBranches
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WHistory R5WBodies
open R5WCode R5WInternal Encodable R5WPool
open R5WSiblings (pad lift_enc pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {E F E' F' : Forest} {π ρ : Route} {p q : Line} {i j : Nat} {m : Nat}

theorem script_eq (src : InL E) (v : Context E π p F)
    (h : R5WBlocks.Closed StdM (code F) i) (a : Nat) :
    script a (code F) p.length i = pad (enc (Scan.shift (p.length+i) (a-(p.length+i))
      (cleared E ⟨π,i⟩))).columns := by
  have hi := h.1
  rw [length] at hi
  have b := pure src (closed_out v h)
  rw [v.number] at b
  rw [← raise_enc,← lift_enc _ _ _ b,TBMSY.BTBMS.NER.Raw.raised_columns,columns]
  apply congrArg toLex
  funext k
  simp only [List.getElem?_map,present_iff src v hi]
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · rfl
  rw [if_neg pos.ne']
  cases e : (cleared E ⟨π,i⟩).cols[k]? with
  | none =>
    have no : ¬i+k < stop E ⟨π,i⟩ := by
      intro l
      have inc : (⟨π,i+k⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ :=
        (row_iff src).mpr ⟨Nat.le_add_right _ _,l⟩
      obtain ⟨t,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp inc).1)
      have f := (body_row (a := ⟨π,i⟩) src pos).mpr ⟨inc,g⟩
      rw [e] at f; contradiction
    rw [if_neg no]; rfl
  | some t =>
    obtain ⟨inc,g⟩ := (body_row src pos).mp e
    change E.colAt ⟨π,i+k⟩ = some t at g
    rw [Tree.colAt,v.atF,Option.bind_some] at g
    obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp g
    rw [if_pos ((row_iff src).mp inc).2,cellAt l,Denumerable.ofNat_encode,eq];rfl

theorem clean_paid (D : Decoder m) (src : InL E) (v : Context E π p F)
    (h : R5WBlocks.Closed StdM (code F) i) (src' : InL E') (w : Context E' ρ q F')
    (g : R5WBlocks.Closed StdM (code F') j) :
    CleanLT StdM D (site StdM (code F) p.length i) (site StdM (code F') q.length j) ↔
      paid E ⟨π,i⟩ < paid E' ⟨ρ,j⟩ := by
  let a := p.length+i+(q.length+j)
  have l := h.1
  have t := g.1
  rw [length] at l t
  rw [clean_std D _ _ _ _ _ _ a h.1 g.1 le_rfl,script_eq src v h,script_eq src' w g,
    pad_lt_iff,← relKey_lt_iff a,R5WSiblings.moved (show p.length+i ≤ a by unfold a;omega),
    R5WSiblings.moved (show q.length+j ≤ a by unfold a;omega),
    clean_eq src (mem v l) (closed_out v h),clean_eq src' (mem w t) (closed_out w g),v.number,w.number]

theorem strict (D : Decoder m) (std : IsStd E) (v : Context E π p F)
    (h : R5WBlocks.Closed StdM (code F) i) (g : R5WBlocks.Closed StdM (code F) j)
    (lt : i < j) (par : Parent StdM (get StdM (code F) j) StdM.zero (p.length+i)) :
    CleanLT StdM D (site StdM (code F) p.length j) (site StdM (code F) p.length i) := by
  have l := h.1
  have t := g.1
  rw [length] at l t
  rw [show StdM.zero = 0 from rfl,cellAt t,parent_std (v.current (List.getElem?_eq_getElem t))] at par
  have edge : up E ⟨π,j⟩ = some ⟨π,i⟩ := by
    rw [up,par,Option.bind_some]
    exact (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,lt⟩,v.number i⟩
  have b := closed_descendant std (mem v l) (closed_out v h) (closed_out v g) (.single edge)
    (fun e => lt.ne' (congrArg ColAddr.col e))
  exact (clean_paid D (std_inL std) v g (std_inL std) v h).mpr b.1
end
end R5WBranches
