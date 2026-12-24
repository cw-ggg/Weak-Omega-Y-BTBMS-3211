import R5WLinkPricesNu

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WLinkPrices
open R5WInternal R5WCode R5WHistory R5WChanges OneY.PairPTO.ACA Encodable Denumerable
open BTBMS R4Validity R5WColors TBMSY.BTBMS.NER.Raw
noncomputable section
variable {n : Nat} (D : Decoder n) {i j t k l : Nat} {x y : Col}

def height (i : Nat) (x : Col) (k : Nat) : Key :=
  if h : k < x.length then relKey i x[k].2 else Tree.empty

theorem val_std (l : k < x.length) :
    R5WPrices.val StdM (encode (col x)) k = encode (enc x[k].2) := by
  rw [R5WPrices.val,first_height _ _ (by rw [entries,List.length_map];exact l)]
  simp only [entries,List.getElem_map];rfl

theorem read_std (i : Nat) (h : k ≤ x.length) :
    R5WPrices.Reads StdM D (encode (col x)) (height i x) k := by
  intro p a q b
  have z := a.trans_le h
  have w := b.trans_le h
  rw [val_std z,val_std w,D.compare.std,precedes,ofNat_encode,ofNat_encode,TBMS.Native.ExprLt,
    compare_enc,height,height,dif_pos z,dif_pos w,relKey_lt_iff,Forest.lt_iff_cmp]

theorem letters_std (a : i ≤ t) (b : j ≤ t) (h : k ≤ x.length) (g : l ≤ y.length) :
    Letters StdM D (pack StdM (encode (col x)) k i t) (pack StdM (encode (col y)) l j t)
      (height i x) (height j y) := by
  simp only [Letters,datum,stop,colAt,pack,StdM.left_pair,StdM.right_pair]
  intro p u q v
  have z := u.trans_le h
  have w := v.trans_le g
  rw [val_std z,val_std w,raisedAt,raisedAt,diff_std,diff_std,first_move,first_move,D.compare.std,
    precedes,ofNat_encode,ofNat_encode,show StdM.S = Nat.succ from rfl,raise_enc,raise_enc,
    TBMS.Native.ExprLt,compare_enc,height,height,dif_pos z,dif_pos w,← Forest.lt_iff_cmp,
    ← relKey_lt_iff t,R5WSiblings.moved a,R5WSiblings.moved b]

theorem coded_std (i t : Nat) (h : k ≤ x.length) :
    coded StdM D (pack StdM (encode (col x)) k i t) (height i x) = pad (BTBMS.Scan.nu ((row i x).take k)) := by
  simp only [coded,colAt,stop,pack,StdM.left_pair,StdM.right_pair]
  funext r
  have p := suffix_nu (read_std D i h) ((row i x).take k) 0
    (by simp [row,min_eq_left h]) (by
      intro j l
      have a : j < x.length := by simp only [row,List.length_take,List.length_map] at l;omega
      simp only [Nat.zero_add,height,dif_pos a,List.getElem_take,row,List.getElem_map]) r
  simpa only [R5WPrices.count,Nat.zero_add,show ∀ x, (R5WPrices.maxima D).count StdM x 0 = 0 from fun _ => R5WBlocks.Scan.init .. ,Nat.zero_add] using p
end
end R5WLinkPrices
