import R5ZStableScanYFamily
import R5ZStableScanYDescent
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
namespace R5ZStableScanY
open R5Z R5ZTipStruct
open Cantor.Codec (words forests)
open BTBMS (Forest)

def one : Forest := .node [[]]

theorem one_swap : words.changeSmall forests [1] = some one ∧
    forests.changeSmall words one = some [1] := ⟨rfl,rfl⟩

def plain {X : Type} (zero : X) : Tree X := .mk .dual (.mk [] zero)

def unitTree {X : Type} (zero one : X) (d : ℕ) : Tree X :=
  .mk (.odd 0 [(0,.mk (List.replicate d (plain zero)) one)] []) (.mk [] zero)

theorem run_units {X Z : Type} (a : Codec X) (b : Codec Z) (f : Pass X Z) (m d : ℕ)
    {x x' : X} {z z' : Z} (e : f.small x = some z) (h : f.small x' = some z') :
    (stage a b f m 5).cross (unitTree x x' d) = some ([],unitTree z z' d) := by
  have l (n) : (stage a b f m (n+1)).change (.mk [] x) = some ([],.mk [] z) := by
    change changeStep f (stage a b f m n) (.mk [] x) = _
    rw [changeStep,batch_nil,seq,Option.bind_some,e];rfl
  have u : (stage a b f m 2).cross (plain x) = some ([],plain z) := by
    change crossStep (stage a b f m 1) (.mk .dual (.mk [] x)) = _
    rw [crossStep,seq,l];rfl
  have many : batch (stage a b f m 2).cross (List.replicate d (plain x)) =
      some ([],List.replicate d (plain z)) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.replicate_succ];exact batch_cons u ih
  have price : (stage a b f m 3).price (0,.mk (List.replicate d (plain x)) x') =
      some ([],0,.mk (List.replicate d (plain z)) z') := by
    rw [Stage.price]
    change (changeStep f (stage a b f m 2) (.mk (List.replicate d (plain x)) x')).map _ = _
    rw [changeStep,many,seq,Option.bind_some,h];rfl
  have t : (stage a b f m 4).convertTip (.odd 0 [(0,.mk (List.replicate d (plain x)) x')] []) =
      some ([],.odd 0 [(0,.mk (List.replicate d (plain z)) z')] []) := by
    change tipStep a b f m (stage a b f m 3) (.odd 0 [(0,.mk (List.replicate d (plain x)) x')] []) = _
    rw [tipStep,batch_cons price (batch_nil _),batch_nil];rfl
  change crossStep (stage a b f m 4) (.mk _ (.mk [] x)) = _
  rw [crossStep,t,l];rfl

theorem line_swap (r : Y → Option Forest) (q : Forest → Option Y) (d : ℕ) :
    (read (line d)).bind (resolveTrees yCodec bCodec (go r) (line d) 5) =
      some ([],[unitTree .empty one d]) ∧
    forest bCodec yCodec (back q) 0 5 [unitTree .empty one d] = some ([],[tower d]) := by
  rw [line_read,Option.bind_some,resolveTrees,forest,forest]
  exact ⟨batch_cons (run_units yCodec bCodec (go r) _ d (x:=[]) (z:=.empty) (x':=[1]) (z':=one) rfl one_swap.1) (batch_nil _),
    batch_cons (run_units bCodec yCodec (back q) 0 d (x:=.empty) (z:=[]) (x':=one) (z':=[1]) rfl one_swap.2) (batch_nil _)⟩
end R5ZStableScanY
