import R5ZFullReadYFamily
import R5ZFullReadYSwap
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZFullReadY
open R5Z R5ZTipStruct R5ZStableScanY R5ZYLiftPosition
open BTBMS (Forest)
variable {X Z : Type} (a : Codec X) (b : Codec Z) (f : Pass X Z) (m : ℕ)
  {x unit : X} {z unit' : Z}

theorem zero_change (l : f.small x = some z) (d : ℕ) :
    (stage a b f m (d+1)).change (.mk [] x) = some ([],.mk [] z) := by
  change changeStep f (stage a b f m d) (.mk [] x) = _
  rw [changeStep,batch_nil,seq,Option.bind_some,l];rfl

theorem dual_change (l : f.small x = some z) (d : ℕ) :
    (stage a b f m (d+2)).cross (plain x) = some ([],plain z) := by
  change crossStep (stage a b f m (d+1)) (.mk .dual (.mk [] x)) = _
  rw [crossStep,seq,zero_change a b f m l];rfl

theorem full_change (l : f.small x = some z) (d i : ℕ) :
    (stage a b f m (d+3)).price (i,.mk [plain x] x) = some ([],i,.mk [plain z] z) := by
  rw [Stage.price]
  change (changeStep f (stage a b f m (d+2)) (.mk [plain x] x)).map _ = _
  rw [changeStep,batch_cons (dual_change a b f m l d) (batch_nil _),seq,Option.bind_some,l];rfl

theorem group_change (l : f.small x = some z) (u : f.small unit = some unit') (d i n : ℕ) :
    batch (stage a b f m (d+3)).price (batchFee x unit n i) = some ([],batchFee z unit' n i) := by
  have h := full_change a b f m l d i
  have t : (stage a b f m (d+3)).price (i,.mk [] unit) = some ([],i,.mk [] unit') := by
    rw [Stage.price,zero_change a b f m u];rfl
  have r (k : ℕ) :
      batch (stage a b f m (d+3)).price (List.replicate k (i,.mk [plain x] x) ++
        [(i,if i+1 < n then .mk [plain x] x else .mk [] unit)]) =
      some ([],List.replicate k (i,.mk [plain z] z) ++
        [(i,if i+1 < n then .mk [plain z] z else .mk [] unit')]) := by
    induction k with
    | zero =>
      split
      · exact batch_cons h (batch_nil _)
      exact batch_cons t (batch_nil _)
    | succ k ih =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
      exact batch_cons h ih
  exact r i

theorem tower_change (l : f.small x = some z) (u : f.small unit = some unit') (n k i : ℕ) :
    forest a b f m (2*k+3) (tower x unit n k i) = some ([],tower z unit' n k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [tower_succ,tower_succ,forest,show 2*(k+1)+3 = 2*k+3+1+1 by omega]
    have h : (stage a b f m (2*k+3+1)).convertTip
        (.odd i (batchFee x unit n i) (tower x unit n k (i+1))) =
        some ([],.odd i (batchFee z unit' n i) (tower z unit' n k (i+1))) := by
      change tipStep a b f m (stage a b f m (2*k+3)) (.odd _ _ _) = _
      unfold forest at ih
      rw [tipStep,group_change a b f m l u,seq,Option.bind_some,ih];rfl
    apply batch_cons (u:=[]) (v:=[]) _ (batch_nil _)
    change crossStep (stage a b f m (2*k+3+1)) (.mk _ _) = _
    rw [crossStep,h,seq,Option.bind_some,zero_change a b f m l];rfl

def forestB (n : ℕ) := tower (.empty : Forest) R5ZStableScanY.one n n 0

theorem pair_eq : tree true :: [] = forestY 2 ∧ target true :: [] = forestB 2 := ⟨rfl,rfl⟩

/-- 两向均由实际换树程序遍历。回调任意，日志为空，反向头参数任意。 -/
theorem roundtrip {n : ℕ} (hn : 2 ≤ n) :
    ∃ d, LetterRun.entry (R5ZYLiftPosition.b n) = [d] ∧ d.length = n+1 ∧
    R5ZHeadWF.yFace.Fin d ∧ R5ZStableY.stable d = true ∧ R5ZZoneYRun.supportLeaves d = [] ∧
    read d = some (forestY n) ∧
    (∀ r, (read d).bind (resolveTrees yCodec bCodec (go r) d (2*n+3)) = some ([],forestB n)) ∧
    ∀ q h, resolveTrees bCodec yCodec (back q) h (2*n+3) (forestB n) = some ([],forestY n) := by
  obtain ⟨d,j,len,fin,s,k,e⟩ := family hn
  refine ⟨d,j,len,fin,s,k,e,?_,?_⟩
  · intro r;rw [e,Option.bind_some,resolveTrees]
    exact tower_change yCodec bCodec (go r) _ (x:=[]) (z:=.empty) (unit:=[1])
      (unit':=R5ZStableScanY.one) rfl one_swap.1 n n 0
  intro q h
  exact tower_change bCodec yCodec (back q) _ (x:=.empty) (z:=[]) (unit:=R5ZStableScanY.one)
    (unit':=[1]) rfl one_swap.2 n n 0
end R5ZFullReadY
