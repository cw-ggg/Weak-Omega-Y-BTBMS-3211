import R5WCrossOpenTrace
/-! 同栈早回复。把两次一空残块整体抬到同一物理界。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5WCrossOpen
open OneY.PairPTO.ACA R5WCode R5WInternal R5WBlocks R5WBranches R5WPool R5WHistory
open R5WCrossStep (Follows)
open R5WRebase (PaidLT paidText paid_eq paid_std freeze spec freeze_spec)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

def Price (s v n d j i r p f : N) :=
  let c := get R (line R v n) j
  let t := numAt R v n j
  let a := numAt R v d i
  Follows R s v n → Attached R s (level R v n) (line R v n) s →
  d < n → i ≤ gate R v d → j < len R (line R v n) →
  Parent R c R.zero r → Parent R c R.one p → R.right (get R c R.zero) = R.zero →
  p < a → Reaches R (once R s t) r a → (∀ x < t, get R f x = x) →
    PaidLT R D (point R v n j) f (point R v d i) f (R.S t)

open R4Forest BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies Encodable
open R5WSiblings (pad pad_lt_iff)
open R5WMixed (here cut rest)
open scoped R5WCode R5WBlocks.Standard
variable {E F : Forest} {π : Route} {p : Line} {s v n i j d r q f B : Nat}

theorem text (src : InL E) (c : Context E π p F) (h : i < F.cols.length)
    (le : p.length+i ≤ B) (idt : ∀ x < B, get StdM f x = x) :
    paidText (here F p i) f (B+1) = pad (R4Validity.enc (BTBMS.Scan.shift (p.length+i)
      (B+1-(p.length+i)) (residual E ⟨π,i⟩ (cursor (actualKeys E ⟨π,i⟩) one)))).columns := by
  have atI : (R5KRank.rows E ⟨π,i⟩)[i]? = some F.cols[i] := by
    rw [R5KRank.rows,List.getElem?_take_of_lt (row_stop src (mem c h)),c.atF]
    exact List.getElem?_eq_getElem h
  have id : freeze (spec f (B+1) (p.length+i)) = shiftVal (p.length+i) (B+1-(p.length+i)) := by
    funext x
    rw [freeze_spec];unfold shiftVal
    by_cases l : x < p.length+i
    · rw [if_pos l,idt _ (l.trans_le le)];split <;> omega
    split_ifs <;> omega
  rw [paid_eq _ _ src c h,id,residual,rtF_G5,Tree.cols,List.getD_eq_getElem?_getD,atI,
    Option.getD_some,R5WMixed.cut_eq c h];rfl

theorem cap (std : IsStd E) (c : Context E π p F) (h : j < F.cols.length)
    (vis : Visible E s ⟨π,j⟩) {a : ColAddr}
    (res : ColAddr.resolve 0 ⟨π,j⟩ i = some a)
    (par : Parent StdM (get StdM (code F) j) StdM.zero r)
    (second : Parent StdM (get StdM (code F) j) StdM.one q)
    (bare : StdM.right (get StdM (get StdM (code F) j) StdM.zero) = StdM.zero)
    (lt : q < i) (reach : Reaches StdM (once StdM s (p.length+j)) r i) :
    paid E ⟨π,j⟩ < paid E a := by
  have atJ := c.current (List.getElem?_eq_getElem h)
  rw [cellAt h,parent_std atJ] at par second
  let X : Exit := ⟨E,std_inL std,⟨π,j⟩,mem c h,0,r,par⟩
  have ne : F.cols[j] ≠ [] := by
    intro eq;rw [parents,atJ,eq] at par;contradiction
  obtain ⟨⟨b,Y⟩,u,eq⟩ := List.exists_cons_of_ne_nil ne
  have empty := (R5WMixed.kinds p h eq).1.mp (by
    simp only [R5WMixed.Bare,here,layer,site,StdM.left_pair,StdM.right_pair];exact bare)
  have ey : Y = Tree.empty := by cases Y;exact congrArg Tree.node empty
  have ask : X.query = one ∧ cursor (actualKeys E ⟨π,j⟩) one = 1 := by
    change cutQuery (actualKeys E ⟨π,j⟩) 1 = _ ∧ _
    simp [actualKeys,atJ,eq,ey,one,cutQuery,nu_of_noninc,Noninc,BTBMS.Scan.cursor,relKey,Tree.empty,
      Tree.map,Tree.mapCols,cursor_nil_right]
  have e : once StdM s (p.length+j) = encode (request s (p.length+j) single 1) := by
    simp only [request,single,R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl
  rw [e,← c.number] at reach
  have path := (vis.path (std_inL std) single 1 (parent_lt_num (std_inL std).1 par) i).mp reach
  rw [asks_one,← ask.1] at path
  have low (x) (hx : X.target = some x) : x < i := by
    have e : X.target = some q := second
    exact Option.some.inj (e.symm.trans hx) ▸ lt
  rw [paid,paid,ask.2,← ask.1]
  exact cap_lt X std path low res

theorem price_std (std : IsStd E) (w : Walk StdM (code E) v n) : Price StdM D s v n d j i r q f := by
  intro fl att lt b h par second bare low path idt
  obtain ⟨π,p,F,tr⟩ := trace w fl
  have ⟨c,u,z,_,prev⟩ := tr
  obtain ⟨ρ,l,G,k,y,e,hi,res⟩ := prev _ lt _ b
  simp only [numAt,point,u,y,z,e,add_std,length] at h par second bare low path idt ⊢
  have r' := res j
  rw [numAt,e,add_std] at r'
  have small := ColAddr.resolve_lt r'
  rw [c.number] at small
  have key := cap std c h (visible tr att h) r' par second bare low path
  unfold paid blockKey at key
  rw [c.number,k.number] at key
  change PaidLT StdM D _ _ _ _ (p.length+j+1)
  rw [paid_std D _ _ _ _ _ _ _ _ _ (by rw [length];exact hi),text (std_inL std) c h le_rfl idt,
    text (std_inL std) k hi small.le idt,pad_lt_iff,← relKey_lt_iff (p.length+j+1),
    R5WSiblings.moved (Nat.le_succ _),R5WSiblings.moved (small.le.trans (Nat.le_succ _))]
  exact key
end
end R5WCrossOpen
