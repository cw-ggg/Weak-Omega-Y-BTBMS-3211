import R5ZSelfPeakInitial
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZSelfPeak
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO Native Native.Blocks R5ZHZYMountain
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (gen)
local notation "C" => R5PointAnchor.code
variable {s : ZeroY.Expr} {z : RootAddress} {i u r v p n b j : ℕ} {H W : ℕ → Prop} {B D : Cut}
open R5ZSelfWindow (line columns below)
open R5ZHZYCut (w)
open R4Validity (col cell enc_node enc_empty)
open R5ZFullPairRank (pair endSlot)

def heads (j : ℕ) : R5ZHZYMountain.Row := [(j,S),(j,w)]

theorem readableHeads (j : ℕ) : readable (j+1) (heads j) := by
  refine ⟨?_,.inr ⟨_,_,_,rfl,rfl,WithBot.bot_lt_coe _⟩⟩
  intro a h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨Nat.lt_succ_self _,R5ZHZYCut.validS _⟩
  obtain rfl := List.mem_singleton.mp h
  exact ⟨Nat.lt_succ_self _,R5ZHZYCut.validW _⟩

theorem phys (j : ℕ) : R4Validity.col (R5ZFullPairRank.row j 0 true) = physical (j+1) (heads j) := by
  simp only [R4Validity.col,R5ZFullPairRank.row,physical,heads,List.map_append,List.map_replicate,cell,pair,endSlot,
    if_true,enc_node,enc_empty,List.map_cons,List.map_nil];rfl

theorem price (j : ℕ) : Hit (heads j) [S,w] j := by
  refine ⟨1,by change 1<2;decide,rfl,?_⟩
  change [S,w] ≤ WordPrice.ν [S,w]
  apply le_of_eq;exact (WordPrice.ν_of_desc (by
    simp [WordPrice.Desc,show w ≤ S from ((R5ZHZYCut.wd 0).trans (R5ZHZYCut.dS 0)).le] :
    WordPrice.Desc [S,w])).symm

theorem lengthLine (n : ℕ) : (C (R5ZSelfWindow.line n)).columns.length = n+2 := by
  rw [columns,List.length_cons,List.length_map,List.length_range]

theorem here (l : j < n+1) : (C (R5ZSelfWindow.line n)).columns[j+1]? = some (physical (j+1) (heads j)) := by
  rw [columns,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_range l,Option.map_some,phys]

theorem board (n : ℕ) : Shape (C (R5ZSelfWindow.line n)) := by
  intro v c e
  have l := (List.getElem?_eq_some_iff.mp e).1
  rw [lengthLine] at l
  cases v with
  | zero =>
    refine ⟨[],⟨by simp,.inl rfl⟩,?_⟩
    rw [columns,List.getElem?_cons_zero] at e
    exact (Option.some.inj e).symm
  | succ j => exact ⟨_,readableHeads j,Option.some.inj (e.symm.trans (here (by omega)))⟩

theorem connect (l : v < n+2) (h : p ≤ v) : Path (C (R5ZSelfWindow.line n)) [S,w] v p := by
  induction v with
  | zero => rw [show p = 0 by omega]
  | succ v ih =>
    rcases h.eq_or_lt with e|e
    · rw [e]
    exact .head ⟨_,readableHeads v,here (by omega),price v⟩ (ih (by omega) (by omega))

theorem starts (n : ℕ) : Paid (row n) flag (R5ZSelfWindow.line (n+3)) := by
  have ok {i u v p : ℕ} (l : v < length (row n)) (e : Edge (row n) i u v p) :
      Path (C (R5ZSelfWindow.line (n+3))) [S,w] v p := by
    rw [size] at l
    exact connect (by omega) (((graph _ i).row u).parent_left e).le
  have q (r : ℕ) : high 1 r ≤ [S,w] := (List.cons_lt_cons_self.mpr (R5ZHZYCut.smallTail r R5ZHZYCut.ew)).le
  refine ⟨protect n,noRaise n,board _,by rw [lengthLine,size];omega,levels,?_,?_,?_⟩
  · intro u v p l e;exact weaken (ok l e) (low (by decide : 0 < 1) _ [w]).le
  · intro u v p l e r _;exact weaken (ok l e) (q r)
  intro u v p l e r;exact weaken (ok l e) (q r)
end R5ZSelfPeak
