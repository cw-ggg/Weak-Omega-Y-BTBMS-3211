import R5ZEvenFamilyFill
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Outer R5Z.Fee.Pieces R5Z.Failure R5Z.Failure.FeeStar
open R5ZStableScanY R5ZStableEntryY
open R5ZEvenBT (weakTrees)
open R5Z.OY.Projection (mark pureFee)
open R5Z.Fee.Pieces.Forest.Relative.Cert (bit)
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5Series.Figure.Affine (num)

/-- 原账、压名、归组、实际分树和逐列写回都在同一份原生码上。 -/
structure Trace (n : ℕ) (s : Expr) : Prop where
  val : s.val = original n
  raw : (code s).bit = bit (grid n)
  allowed : Letter.Relative s
  localTwo : Local (code s) 2
  actual : Seen s 3
  directRoots : directSites (receipts s) (code s) 2 (priceStop (code s)) = [3]
  start : priceStop (code s) 3 = 4
  stop : ystop s.val 3 = n+4
  slots : bodySites (code s) (priceStop (code s)) 3 (n+4) = List.range' 4 n
  split : Forest.Partition (code s) 3 (n+4) 4 (List.range' 4 n)
  tags : ∀ i ∈ List.range' 4 n, Forest.rel (code s) 3 (n+4) i = some 2 ∧
    Forest.absName (code s) 3 (n+4) i = some 6
  price : ledger s 3 = [mark 2 (pureFee 0)]
  reduced : ranked s 3 = [mark 0 (pureFee 0)]
  bill : amount s.val 3 = some (0,0)
  groupBill : (charges [(0,0)]).map unpack = ranked s 3
  inverseBill : ((charges [(0,0)]).map unpack).map (rankSlot (unrank (code s) 3)) = ledger s 3
  children : (Forest.roots (code s) 3 4 (n+4)).mapM (leaf s.val) = some (List.replicate n evenTree)
  node : join (R5ZEvenY.root n) = some (0,charges [(0,0)],.mk (List.replicate n evenTree) [])
  rendered : R5ZEvenY.render 3 (weakTrees n) = some (after (code s) 2)
  rows : StrongRun.rows (quickInput s) = table n
  filled : (R5ZEvenY.render 3 (weakTrees n)).bind R5ZFullWriteY.fill = some (StrongRun.rows (quickInput s))
  decoded : LetterRun.decode (StrongRun.rows (quickInput s)) = s.val

theorem trace (n : ℕ) : ∃ s : Expr, Trace n s := by
  obtain ⟨s,e,b,g⟩ := native n
  obtain ⟨f,h,_⟩ := permission n
  obtain ⟨t,l,a,k,_,_,d,_,z⟩ := R5ZStableScanY.first f h
  have v : t = s := Subtype.ext (l.trans e.symm)
  subst t
  rw [visible] at d z
  have p := z 3 List.mem_cons_self
  have q : num s.val 3 = 8 := by rw [e];rfl
  obtain ⟨c,u⟩ := base_fee p.root a q
  have r : (charges [(0,0)]).map unpack = ranked s 3 := by rw [group_back,u];rfl
  have w : StrongRun.rows (quickInput s) = table n :=
    (R5ZYLiftPosition.row_unique (quickInput_ok s) g).trans (sheet_rows n)
  have m := partition e b
  refine ⟨s,e,b,relative e b,k,p,d.symm,by rw [←p.root.cut,e,cut],by rw [e,span],sites b,m,?_,
    c,u,by rw [amount,if_pos q],r,by rw [r,p.back],?_,?_,?_,w,?_,?_⟩
  · intro i t
    have := List.mem_range'_1.mp t
    exact tags b p.root (by omega) (by omega)
  · rw [m.list,e,all_leaves]
  · change join (.mk (.odd 0 [(0,empty)] (List.replicate n evenTree)) empty) = _
    rw [empty,join,List.append_nil];rfl
  · rw [rendered,strict_rows e b]
  · rw [rendered,Option.bind_some,filled,w]
  rw [w,(physical n).2,e]
end R5ZEvenFamily
