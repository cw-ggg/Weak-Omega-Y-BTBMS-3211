import R5ZEvenBTChecks

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 14000
namespace R5ZEvenBody
open R5Z.Phys BTBMS BTBMS.Scan BTBMS.Closure R5Z.PhysBT R5Z.HistStart.Bare R5Z.HistGrowth
open R5ZStableBT R5ZFan R5ZBTZone R5ZZoneBTRun R5ZRaiseDescBT R5ZRaisedBT
open R5ZSupportBT (Native joinLetters)
open R5ZRenameBT (FiniteLeaves least)
open R5WEqualityWindow (term earlier)
open R5TriProbe (follow)

abbrev pairs (n : ℕ) : Stack := List.replicate n (bar 3 2)
abbrev kept (n : ℕ) : Stack := bar 2 3 :: pairs n
abbrev child (n : ℕ) : Stack := bar 1 2 :: kept n
abbrev rows (n : ℕ) : Stack := bar 0 3 :: child n
abbrev table (n : ℕ) := forest ([] :: rows n)
abbrev head (n : ℕ) := encodeHead (table n)

theorem route : follow (seed 2) [3,2,1,1] = some (table 0) ∧ IsStd (table 0) := by
  apply R5TriProbe.decode (.seed 2)
  simp only [R4Validity.enc_seed,table,rows,child,kept,pairs,forest,bar,R4Validity.enc_node,R4Validity.col,
    R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil,List.replicate_succ,List.replicate_zero]
  decide +kernel

abbrev stem := forest [[],bar 0 3,bar 1 2,bar 2 3,bar 3 2,bar 4 1]
abbrev address : List ℕ := [3,2,1,2,1,1,1,0,1,0,0,1,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0]

theorem start : follow (seed 2) address = some stem ∧ IsStd stem := by
  apply R5TriProbe.decode (.seed 2)
  simp only [R4Validity.enc_seed,stem,forest,bar,R4Validity.enc_node,R4Validity.col,
    R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil,List.replicate_succ,List.replicate_zero]
  decide +kernel

theorem grow (n : ℕ) : expand stem n = some (table (n+1)) := by
  have loop (k : ℕ) (F : Forest) :
      iterDown (fun _ Z => forest (bar 3 2 :: Z.cols)) k F = forest (pairs k ++ F.cols) := by
    induction k generalizing F with
    | zero => cases F;rfl
    | succ k ih =>
      rw [iterDown,ih,pairs,pairs,List.replicate_succ',List.append_assoc];rfl
  rw [expand,show tailLayer stem = 0 by rfl']
  have app : rootAppendingStart (bar 3 2) 4 (bar 4 1) 5 = 0 := by
    change scanCount [_ , _] [] = 0
    exact scanCount.eq_2 _ _
  simp only [show stem.cols = [[],bar 0 3,bar 1 2,bar 2 3,bar 3 2,bar 4 1] from rfl,Int.toNat_zero,lt_self_iff_false,
    ↓reduceIte,show isSpecial stem 0 = false from rfl,Bool.false_eq_true,
    show rootLayer stem 4 0 = some (0,4) from rfl,show rootAt stem 0 = 4 from rfl,
    show tailNum stem 0 = 5 from rfl,skipLayers,Nat.sub_zero,List.getLast?_cons_cons,
    List.getLast?_singleton,Option.getD_some]
  rw [show rootAppendingStart ([[],bar 0 3,bar 1 2,bar 2 3,bar 3 2,bar 4 1].getD 4 []) 4 (bar 4 1) 5 = 0 from app]
  change some (forest ([[],bar 0 3,bar 1 2,bar 2 3,bar 3 2] ++
    (iterDown (fun _ Z => forest (bar 3 2 :: Z.cols)) n Tree.empty).cols)) = _
  rw [loop,Tree.cols,show (Tree.empty : Forest).cols = [] by rfl,List.append_nil]
  rfl

theorem standard (n : ℕ) : IsStd (table n) := by
  cases n with
  | zero => exact route.2
  | succ n => exact .expand n start.2 (grow n)

theorem below (n : ℕ) : table n < R5WReselectReview.point.val := by
  have h : table n < (term 0).val := by
    rw [R5WEqualityWindow.forest,board_lt]
    exact List.Lex.cons (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr
      (.inr ⟨rfl, Forest.empty_lt (by simp [Tree.empty])⟩))))
  exact h.trans (earlier 0)

theorem native (n : ℕ) : Native (table n) := ⟨⟨⟨_,standard n⟩,below n⟩,rfl⟩

theorem encoded (n : ℕ) : head n = forest (doubleRoot :: bar 1 3 :: bar 2 2 :: bar 3 3 :: List.replicate n (bar 4 2)) := by
  simp only [head,rows,child,kept,pairs,encodeHead,Tree.cols,List.tail_cons,List.map_cons,
    treeMapCol_eq_map,bar,List.map_replicate];rfl

theorem decoded (n : ℕ) : decodeHead (head n) = table n := decode_encode rfl

theorem stable_head (n : ℕ) : R5ZStableBT.stable (head n) = true := by
  rw [R5ZStableBT.stable_iff]
  refine ⟨by rw [encoded];simp [Tree.cols],?_,?_,clear_succ _⟩
  · rw [encoded];simp [Tree.cols,twice,bar,List.replicate_succ]
  cases n with
  | zero => exact (R5ZStableBT.stable_iff.mp (by decide +kernel : R5ZStableBT.stable (head 0) = true)).2.2.1
  | succ n =>
    rw [encoded,Tree.cols,List.tail_cons,List.replicate_succ',← List.cons_append,← List.cons_append,← List.cons_append,
      last_iff (c:=bar 4 2) List.getLast?_concat]
    rintro (a|⟨x,g,t⟩)
    · obtain ⟨_,v⟩ := tip_iff.mp a;simp [bar,List.replicate_succ] at v
    obtain rfl := Option.some.inj (show some (4,(Tree.empty : Forest)) = some x from g)
    cases t with
    | atTip h | inner h => contradiction

theorem strong (n : ℕ) : Strong (table n) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R4Validity.columns];rfl
  · rw [R4Validity.columns,← List.map_tail];simp [rows,child,kept,pairs,Tree.cols,R4Validity.col,TBMS.Native.Column.ofEntries,bar]
  simp [rows,child,kept,pairs,Tree.cols,lowRoot,bar,List.replicate_succ]

theorem absent (n : ℕ) : doubleRoot ∉ (table n).cols := by
  simp [rows,child,kept,pairs,Tree.cols,doubleRoot,lowRoot,bar,List.replicate_succ]

theorem lifted (n : ℕ) : lift (table n) = head n := lift_same (R5ZStableBT.stable_iff.mp (stable_head n))

theorem real (n : ℕ) : RealHead (head n) := by
  obtain ⟨x,g⟩ := native n
  have l := lifted n
  have s := strong n
  have a := absent n
  rw [g] at l s a
  refine ⟨⟨l ▸ lift_block ((strong_raw x).mp s).1,.inr ⟨x,s,a,l.symm⟩⟩,?_,?_⟩
  · rw [encoded];simp [Tree.cols,bare,bar,List.replicate_succ]
  rw [encoded];simp [Tree.cols,R5ZZoneBTRun.pair,bare,lowRoot,bar,List.replicate_succ]

theorem names_head (n : ℕ) : names (head n) = [] := by
  have nil (p) : scan p [] = [] := by rw [unfold_scan];rfl
  have aux (z) : scan z (List.replicate n (bar 4 2)) = [] := by
    induction n generalizing z with
    | zero => exact nil _
    | succ n ih =>
      rw [List.replicate_succ,unfold_scan]
      change (scan (z+1) [] ++ (scan (z+1) [] ++ [])) ++ scan (z+1) (List.replicate n (bar 4 2)) = _
      rw [nil,ih];rfl
  rw [encoded,names_eq (cs:=bar 1 3 :: bar 2 2 :: bar 3 3 :: List.replicate n (bar 4 2)) rfl,unfold_scan]
  change (scan 3 [] ++ (scan 3 [] ++ (scan 3 [] ++ []))) ++
    scan 3 (bar 2 2 :: bar 3 3 :: List.replicate n (bar 4 2)) = _
  rw [nil];simp only [List.nil_append];rw [unfold_scan]
  change (scan 4 [] ++ (scan 4 [] ++ [])) ++ scan 4 (bar 3 3 :: List.replicate n (bar 4 2)) = _
  rw [nil];simp only [List.nil_append];rw [unfold_scan]
  change (scan 5 [] ++ (scan 5 [] ++ (scan 5 [] ++ []))) ++ scan 5 (List.replicate n (bar 4 2)) = _
  rw [nil,aux];rfl

theorem finite (n : ℕ) : FiniteLeaves (head n) := by
  intro a m
  obtain ⟨v,t,_⟩ := mem_atoms.mp m
  rw [names_head] at t;contradiction

theorem blocks (n : ℕ) : R5Z.Cantor.Queries.ordinary.blocks (table n) = [head n] := by
  obtain ⟨x,g⟩ := native n
  have s := strong n
  have a := absent n
  rw [g] at s a
  have e := scan_letters ((strong_raw x).mp s).1
  rw [R5ZSupportBT.high_letters s a,← g,lifted,if_pos (by simp [Tree.cols,rows])] at e
  exact e

theorem restore (n : ℕ) : joinLetters [head n] = table n := by
  rw [←blocks]
  obtain ⟨x,g⟩ := native n
  have s := strong n
  rw [g] at s ⊢
  exact R5ZSupportBT.join_scan s

theorem table_strict : StrictMono table := by
  apply strictMono_nat_of_lt_succ
  intro n
  refine (board_lt _ _).mpr (.cons (.cons (.cons (.cons ?_))))
  simp only [pairs,List.map_replicate];exact R5ZEvenBT.longer n _

theorem head_strict : StrictMono head := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [encoded,encoded]
  refine (board_lt _ _).mpr (.cons (.cons (.cons (.cons ?_))))
  simp only [List.map_replicate];exact R5ZEvenBT.longer n _

open R5ZHeadWF (bFace)

theorem support (n : ℕ) : supportLeaves (head n) = [] := by
  rw [supportLeaves,values_eq,names_head];rfl

theorem ready (n : ℕ) : bFace.Fin (head n) := by
  refine ⟨real n,?_⟩
  intro x m
  change x ∈ supportLeaves (head n) at m
  rw [support] at m;contradiction

theorem smaller (n : ℕ) : R5ZEvenBT.head n < head n ∧
    (R5ZEvenBT.head n).cols.length + 2 = (head n).cols.length := by
  rw [R5ZEvenBT.encoded,encoded]
  constructor
  · refine (board_lt _ _).mpr (.cons (.cons ?_))
    cases n with
    | zero => exact .nil
    | succ n =>
      rw [List.replicate_succ,List.map_cons]
      refine .cons ?_
      cases n with
      | zero => exact .nil
      | succ n =>
        rw [List.replicate_succ,List.map_cons]
        exact .rel (.rel (Prod.Lex.lt_iff.mpr (.inl (by decide))))
  simp [Tree.cols]

end R5ZEvenBody
