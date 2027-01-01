import R5ZStableLineBTBridge
import R5ZStableCrownBT
import R5ZBTFirstClip
import R5ZCantorLiftTriple
import R5ZCantorWindow

/-! 首笔为任意正次纯件，末笔为空价或独立的一个空根。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullBTPair
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZBTZone R5ZZoneBTRun
open R5ZStableBT R5ZRaiseDescBT R5ZRaisedBT
open R5Z.HistStart.Bare (bar)
open R5ZSupportBT (Native Supplied joinLetters)
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZStableScanY (one)

abbrev pureH (z k : ℕ) : Forest := .node (List.replicate (k+1) (bar z 2))
abbrev lastH (z : ℕ) (p : Bool) : Forest := if p then .node [bar z 1] else .empty
abbrev row (u k : ℕ) (p : Bool) : Column := [(u,pureH (u+1) k),(u,lastH (u+1) p)]
abbrev original (k : ℕ) (p : Bool) : Forest := .node [[],row 0 k p]
abbrev head (k : ℕ) (p : Bool) : Forest := encodeHead (original k p)
abbrev firstRow (k : ℕ) : Column := [(0,pureH 1 k)]
abbrev table (k : ℕ) (p : Bool) : Forest := .node [[],firstRow k,row 1 k p]

theorem pos (z k : ℕ) : pureH z k ≠ Tree.empty := by simp [pureH,Tree.empty]

/-- 从标准子项 A(k+1,2) 截在第二件入口或第一枚实父之后。 -/
theorem cut (k : ℕ) (p : Bool) : original k p =
    safePrefix (R5TriProbe.A (k+1) 2) (mu (original k p)) := by
  apply word_injective
  rw [word_safePrefix,mu, ← List.prefix_iff_eq_take]
  change Scan.word (original k p) <+: Scan.word (.node [[],[(0,pureH 1 k),(0,pureH 1 k)]])
  cases p <;> simp only [lastH,Bool.false_eq_true,↓reduceIte,Scan.word,wordAt,wordCols,wordCol,
    wordLater,Tree.empty,List.append_nil,List.cons_append,List.cons_prefix_cons,List.prefix_append_right_inj]
  · simp
  simp [wordCols,wordCol,wordLater,bar,wordAt,Tree.empty,List.replicate_succ]

theorem native (k : ℕ) (p : Bool) : Native (original k p) := by
  rw [cut k p]
  exact R5ZBTFirst.native_prefix (y:=R5TriProbe.child (k+1) 1) rfl _

theorem encoded (k : ℕ) (p : Bool) : head k p = .node [doubleRoot,row 1 k p] := by
  cases p <;> simp only [head,encodeHead,row,pureH,lastH,Tree.cols,List.tail_cons,List.map_cons,
    List.map_nil,treeMapCol_eq_map,Tree.map,treeMapCols_eq_map,List.map_replicate,bar] <;> rfl

theorem decoded (k : ℕ) (p : Bool) : decodeHead (head k p) = original k p := decode_encode rfl

theorem absent (k : ℕ) (p : Bool) : doubleRoot ∉ (original k p).cols := by
  simp [row,doubleRoot,lowRoot,Tree.cols,Ne.symm (pos 1 k)]

theorem strong (k : ℕ) (p : Bool) : Strong (original k p) := by
  apply R5ZPaste.plain_iff.mp
  simp [R5ZPaste.plain,row,lowRoot,Tree.cols]

theorem stable_head (k : ℕ) (p : Bool) : R5ZStableBT.stable (head k p) = true := by
  rw [R5ZStableBT.stable_iff]
  refine ⟨by simp [encoded,Tree.cols],?_,?_,clear_succ _⟩
  · simp [encoded,Tree.cols,twice,row,Ne.symm (pos 2 k)]
  rw [encoded,Tree.cols,List.tail_cons,last_iff (c:=row 1 k p) rfl]
  rintro (a|⟨x,g,t⟩)
  · obtain ⟨_,v⟩ := tip_iff.mp a;simp [row,pos] at v
  have h : x = (1,lastH 2 p) := Option.some.inj g.symm
  subst x
  cases p
  · change Fix [] at t;cases t <;> contradiction
  exact bare_end 2 ((last_iff (c:=bare 2) (cs:=[bare 2]) rfl).mp t)

theorem lifted (k : ℕ) (p : Bool) : lift (original k p) = head k p :=
  lift_same (R5ZStableBT.stable_iff.mp (stable_head k p))

theorem supplied (k : ℕ) (p : Bool) : Supplied (head k p) := by
  obtain ⟨x,g⟩ := native k p
  have l := lifted k p
  have s := strong k p
  have n := absent k p
  rw [g] at l s n
  exact ⟨l ▸ lift_block ((strong_raw x).mp s).1,.inr ⟨x,s,n,l.symm⟩⟩

theorem real (k : ℕ) (p : Bool) : RealHead (head k p) := by
  refine ⟨supplied k p,?_,?_⟩
  · simp [encoded,Tree.cols,bare,row]
  simp [encoded,Tree.cols,R5ZZoneBTRun.pair,bare,row,Ne.symm (pos 2 k)]

theorem blocksB (k : ℕ) (p : Bool) : ordinary.blocks (original k p) = [head k p] := by
  obtain ⟨x,g⟩ := native k p
  have s := strong k p
  have n := absent k p
  rw [g] at s n
  have a := scan_letters ((strong_raw x).mp s).1
  rw [R5ZSupportBT.high_letters s n,←g,lifted,if_pos (by exact Nat.lt_succ_self _)] at a
  exact a

theorem restore (k : ℕ) (p : Bool) : joinLetters [head k p] = original k p := by
  rw [← blocksB]
  obtain ⟨x,g⟩ := native k p
  have s := strong k p
  rw [g] at s ⊢
  exact R5ZSupportBT.join_scan s

theorem names_head (k : ℕ) (p : Bool) : names (head k p) = if p then [one] else [] := by
  have a (r n : ℕ) : scan r (List.replicate n (bar 2 2)) = [] := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,unfold_scan];exact ih (r+1)
  rw [encoded,names_eq (cs:=[row 1 k p]) rfl,unfold_scan]
  change (scan 3 (List.replicate (k+1) (bar 2 2)) ++ (scan 3 (lastH 2 p).cols ++ [])) ++ scan 3 [] = _
  rw [a];cases p <;> rfl

theorem supportB (k : ℕ) (p : Bool) : ordinary.support (head k p) = [] := by
  change supportLeaves (head k p) = []
  rw [supportLeaves,values_eq,names_head];cases p <;> rfl

theorem callsB (k : ℕ) (p : Bool) : ordinary.calls (original k p) = [] := by
  change (ordinary.blocks (original k p)).flatMap ordinary.support = []
  rw [blocksB,List.flatMap_singleton,supportB]

theorem finite (k : ℕ) (p : Bool) : R5ZRenameBT.FiniteLeaves (head k p) := by
  intro a m
  obtain ⟨v,u,h⟩ := mem_atoms.mp m
  rw [names_head] at u
  cases p
  · contradiction
  obtain rfl := List.mem_singleton.mp u
  have e : leaves (BT.cnf one).term = [] := by decide +kernel
  rw [e] at h;contradiction

open R5ZTreeBT in
theorem treeB (k : ℕ) (p : Bool) : tree (head k p) = .node (head k p) (.tail .empty) (.tail .empty) := by
  have j : R5ZTreeBT.keep (row 1 k p) = true := by
    simp [R5ZTreeBT.keep,bare,R5ZZoneBTRun.pair,row,pos]
  rw [tree_eq (supplied k p).1,layer,encoded]
  simp only [R5ZTreeBT.head,low,Tree.cols,List.takeWhile_cons,List.dropWhile_cons,
    if_pos (show R5ZTreeBT.keep doubleRoot = true by rfl),if_pos j]
  rfl
end R5ZFullBTPair
