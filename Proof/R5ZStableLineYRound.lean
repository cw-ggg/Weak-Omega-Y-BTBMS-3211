import R5ZStableLineYRead
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

variable {xs pre : List ℕ}
open R5ZTipStruct
open BTBMS (Forest)

theorem tip_put (d : ℕ) : put (tip d) = some ⟨d,0,0⟩ := by
  cases d with
  | zero => exact basal [] rfl
  | succ d => exact charge d 0 [] rfl

theorem emit_tip (ds : List ℕ) (z : ℕ) :
    emit (ds.map tip) z = some (ds.map (· + 8)) := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,emit_cons,block_single _ _ _ (tip_put d),Option.bind_some,ih];rfl

theorem write_tip (ds : List ℕ) : writeY (ds.map tip) = some (4 :: ds.map (· + 8)) := by
  rw [writeY,emit_tip];rfl

theorem Descending.write (a : Descending xs) : writeY (xs.map node) = some (4::xs) := by
  have e : xs.map node = (xs.map (· - 8)).map tip := by rw [List.map_map];rfl
  rw [e,write_tip,List.map_map]
  have h : xs.map ((· + 8) ∘ (· - 8)) = xs := by
    refine (List.map_congr_left (g:=id) (l:=xs) ?_).trans (List.map_id _)
    intro i m;exact Nat.sub_add_cancel (a.positive i m)
  rw [h]

theorem Descending.inverse (a : Descending xs) :
    (R5ZStableScanY.read (4::xs)).bind writeY = some (4::xs) ∧
    (writeY (xs.map node)).bind R5ZStableScanY.read = some (xs.map node) := by
  rw [a.read,a.write,Option.bind_some,Option.bind_some,a.read,a.write];exact ⟨rfl,rfl⟩

theorem lifted (ds : List ℕ) (h : ds.Pairwise (· ≥ ·)) : Descending (ds.map (· + 8)) := by
  constructor
  · intro i m;obtain ⟨k,_,rfl⟩ := List.mem_map.mp m;omega
  rw [List.pairwise_map];exact h.imp fun u => Nat.add_le_add_right u 8

theorem tip_inverse (ds : List ℕ) (h : ds.Pairwise (· ≥ ·)) :
    (writeY (ds.map tip)).bind read = some (ds.map tip) := by
  rw [write_tip,Option.bind_some,(lifted ds h).read,List.map_map];simp [Function.comp_def,node]

def other : ℕ → Tree Forest
  | 0 => .mk (.odd 0 [(0,.mk [] .empty)] []) (.mk [] .empty)
  | k+1 => unitTree .empty one k

theorem across (r : Y → Option Forest) (q : Forest → Option Y) (m n d : ℕ) :
    (stage yCodec bCodec (go r) m 5).cross (tip d) = some ([],other d) ∧
    (stage bCodec yCodec (back q) n 5).cross (other d) = some ([],tip d) := by
  cases d with
  | zero => exact ⟨rfl,rfl⟩
  | succ k => exact ⟨run_units yCodec bCodec (go r) m k (x:=[]) (z:=.empty) (x':=[1]) (z':=one)
      rfl one_swap.1,run_units bCodec yCodec (back q) n k (x:=.empty) (z:=[]) (x':=one) (z':=[1])
      rfl one_swap.2⟩

theorem exchange (r : Y → Option Forest) (q : Forest → Option Y) (w : Y) (n : ℕ) (ds : List ℕ) :
    resolveTrees yCodec bCodec (go r) w 5 (ds.map tip) = some ([],ds.map other) ∧
    forest bCodec yCodec (back q) n 5 (ds.map other) = some ([],ds.map tip) := by
  rw [resolveTrees,R5ZTipStruct.forest,R5ZTipStruct.forest]
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    rw [List.map_cons,List.map_cons]
    exact ⟨batch_cons (across r q _ n d).1 ih.1,batch_cons (across r q 0 n d).2 ih.2⟩
end R5ZStableLineY
