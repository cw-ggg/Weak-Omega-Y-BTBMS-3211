import R5ZFeePositiveTrial
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
def Double (A : Table) (x : ℕ) (up : Bool) := ∃ m H,
  Issuer A x m H ∧ A secondRow x (x+1) ∧ low H m = publicRow ∧ H.deg = 1 ∧
  if up then ∃ h, H < h ∧ A h x (x+1) else
    ∃ g, SlotMax A (x+1) x g ∧ g < H.tip x 0 ∧ Continued A (x+1) g

def MatchedRows (A : Table) (x y : ℕ) := (LocalZero A x ∧ LocalZero A y) ∨
  ∃ up, Double A x up ∧ Double A y up

variable (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (w : A publicRow 2 y)
include s o z

theorem low_form (k : Double A x false) (σ : Atlas) : ∃ i,
    stamp A x = toLex (depth A x,[i,i,i]) ∧
    leaf σ A x = toLex (depth A x,toLex (2*i+1,[mark i (lowFee 0 (Pieces.high i)),mark i (pureFee 0)])) := by
  obtain ⟨m,H,p,u,b,d0,g,t,l,c⟩ := k
  have a := p.second s o z
  have e := public_payer s o z a
  rw [name_index (show m ∈ pathOf A x by rw [(s.chain o z a).2];simp)] at e
  obtain ⟨r,v,f⟩ := parts s o z
  have j := (names s o z f).2.1
  have y : v = m := le_antisymm (a.2 j.1) (j.2 a.1)
  refine ⟨positionOf A m,?_,?_⟩
  · rw [stamp,f,List.drop_succ_cons,List.drop_zero,List.map_cons,y,names2 s o z p b d0]
  rw [leaf,publicHead,e,pair_low s o z p u σ b d0 t l c]

theorem high_form (k : Double A x true) (σ : Atlas) : BilledAt (fun _ _ => one) σ A x := by
  obtain ⟨m,H,p,u,b,d0,h,l,t⟩ := k
  exact merged s o z p u σ b d0 l t

theorem head_form : ∃ i X, stamp A x = toLex (depth A x,i::X) ∧ publicTag A x = 2*i+1 := by
  obtain ⟨r,v,f⟩ := parts s o z
  have j := (names s o z f).2.1
  have e := public_payer s o z j
  rw [name_index (show v ∈ pathOf A x by rw [(s.chain o z j).2];simp)] at e
  exact ⟨positionOf A v,((parents A x).drop 2).map (positionOf A),by
    rw [stamp,f,List.drop_succ_cons,List.drop_zero,List.map_cons];rfl,e⟩

include w

theorem matching (k : depth A x = depth A y → publicTag A x = publicTag A y → MatchedRows A x y) (σ : Atlas) :
    (stamp A x < stamp A y ↔ leaf σ A x < leaf σ A y) ∧ (stamp A x = stamp A y ↔ leaf σ A x = leaf σ A y) := by
  by_cases h : depth A x = depth A y
  · by_cases t : publicTag A x = publicTag A y
    · rcases k h t with ⟨a,b⟩|⟨up,p,r⟩
      · exact ((a.billed s o z σ).encoded s o).order ((b.billed s o w σ).encoded s o)
      cases up
      · obtain ⟨i,e,f⟩ := low_form s o z p σ
        obtain ⟨j,u,v⟩ := low_form s o w r σ
        have tagx : publicTag A x = 2*i+1 := congrArg (fun a : Leaf => (ofLex (ofLex a).2).1) f
        have l : publicTag A y = 2*j+1 := congrArg (fun a : Leaf => (ofLex (ofLex a).2).1) v
        obtain rfl : i = j := by omega
        rw [e,f,u,v,h];simp
      exact ((high_form s o z p σ).encoded s o).order ((high_form s o w r σ).encoded s o)
    obtain ⟨i,X,e,u⟩ := head_form s o z
    obtain ⟨j,Y,f,v⟩ := head_form s o w
    have a : i ≠ j := by omega
    simp only [e,f,leaf,publicHead,Prod.Lex.lt_iff,ofLex_toLex,h,List.cons_lt_cons_iff,
      toLex_inj,Prod.mk.injEq,List.cons.injEq,lt_self_iff_false,false_or,true_and,t,a,false_and,or_false]
    exact ⟨by omega,trivial⟩
  simp only [stamp,leaf,Prod.Lex.lt_iff,ofLex_toLex,h,false_and,or_false,toLex_inj,Prod.mk.injEq,and_self]
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
