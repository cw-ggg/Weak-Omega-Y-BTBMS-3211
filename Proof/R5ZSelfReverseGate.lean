import R5ZSelfReverseDescent
import R5ZBareReverseWindow
/-! 在保留一枚末裸头后附加最小头，得到完整前缀区间的右端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSelfReverse
open R5PointAnchor (code gen child)
open R5ZHZYCut
open R5ZSelfWindow (line slots width active)
open R5ZSelfRank (array)
open R5ZSelfPeak (heads readableHeads)
open R5ZFullPairRank (pair)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R4Validity (enc)
noncomputable section
variable {i n : ℕ}

def tailRow (n : ℕ) : Row := [(n,S),(n,e)]

def gateCode (n i : ℕ) := (enc (array n)).snoc ((physical (n+1) (tailRow n)).snoc (i+1) .nil)

theorem start (n : ℕ) : code (child (line n) 2) = gateCode n n := by
  rw [code,slots,R5ZSelfWindow.strip,R5ZSelfWindow.append]
  simp only [gateCode,array,pair,R4Validity.enc_node,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,
    List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,List.map_cons,List.map_nil];rfl

theorem contract (n i : ℕ) : seam (i+1) 0 (heads i) (tailRow n) = tailRow n ++ [(i,w)] := by
  simp [R5ZHZYCut.seam,R5ZHZYMountain.S,R5ZHZYCut.S,heads,tailRow,survivors,letters,WordPrice.cursor,shift,bump,ew.not_gt,ew.ne']

theorem baseShape (n : ℕ) : R5ZHZYCut.Shape (enc (array n)) := by
  apply pre_shape (rows_iff.mp (R5ZSelfPeak.board n))
  rw [R5ZSelfWindow.cutCode,Expr.columns];exact List.prefix_append ..

theorem root (l : i < n) : (enc (array n)).columns[i+1]? = some (physical (i+1) (heads i)) := by
  cases n with
  | zero => omega
  | succ n => rw [←R5ZSelfWindow.written];exact R5ZSelfPeak.here l

theorem reduce (l : i < n) (h : Generated (gateCode n (i+1))) :
    R4Prefix.Path (gateCode n i) (gateCode n (i+1)) := by
  have r : Read (n+1) (tailRow n) := ⟨(R5ZHZYMountain.line_read 0 1 n).1,(R5ZHZYMountain.line_read 0 1 n).2⟩
  obtain ⟨F,s,st,p⟩ := spliceRun (baseShape n) (List.prefix_refl _) (width n) (Nat.succ_lt_succ l) r 1
  have g := R4Prefix.generated h (.single st)
  obtain rfl : s = heads i := unique p.rs.good (readableHeads i).1 (Option.some.inj (p.root.symm.trans (root l)))
  have hit := p.atSeam 0 (by decide)
  rw [Nat.zero_mul,Nat.add_zero,contract,R5ZHZYCut.snoc] at hit
  obtain ⟨hx,t⟩ := List.getElem?_eq_some_iff.mp hit
  have keep : F.columns.take (n+1) = (enc (array n)).columns := by
    apply List.ext_getElem?
    intro j
    by_cases b : j < n+1
    · rw [List.getElem?_take_of_lt b,p.keep _ b]
    rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by rw [width];omega)]
  let G := (enc (array n)).snoc ((R5ZHZYCut.physical (n+1) (tailRow n)).snoc (i+1) (height (n+1) w))
  have cut : G.columns <+: F.columns := by
    have eq : F.columns.take (n+1+1) = G.columns := by
      rw [List.take_succ_eq_append_getElem hx,keep,t];rfl
    rw [←eq];exact List.take_prefix ..
  have path := R4Prefix.Archive.atom g (R4Prefix.AtomPrefix.columns (x:=F) (y:=G) cut)
  exact (R4Prefix.to_bare (R4Prefix.generated g path)).trans (path.trans (.single st))

theorem access (n : ℕ) : R4Prefix.Path (gateCode n 0) (code (child (line n) 2)) := by
  suffices ∀ i, i ≤ n → R4Prefix.Path (gateCode n i) (code (child (line n) 2)) from this 0 (Nat.zero_le _)
  intro i l
  induction l using Nat.decreasingInduction with
  | self => rw [start]
  | of_succ i h ih => exact (reduce h (R4Prefix.generated (gen _) ih)).trans ih

def gate (n : ℕ) : Cut := (R5PointAnchor.of_path (x:=child (line n) 2) (access n)).choose

theorem gate_le (n : ℕ) : R5TriProbe.R (gate n) ≤ R5TriProbe.R (child (line n) 2) :=
  (R5PointAnchor.of_path (x:=child (line n) 2) (access n)).choose_spec.2

theorem written (n : ℕ) : (gate n).val.val = .node ((array n).cols ++ [[pair n,(n,.empty),(0,.empty)]]) := by
  apply R4Validity.enc_injective
  change code (gate n) = _
  rw [(show code (gate n) = _ from (R5PointAnchor.of_path (x:=child (line n) 2) (access n)).choose_spec.1),
    R5ZSelfWindow.append]
  simp only [gateCode,array,pair,R4Validity.enc_node,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,
    List.map_cons,List.map_nil];rfl
end
end R5ZSelfReverse
