import R5ZEvenYOuter
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5ZStableScanY R5ZTipStruct
open R5ZRenameBT (least)
open BTBMS (Forest)

def host {X : Type} (zero : X) (hs : List (Tree X)) : Tree X :=
  .mk (.odd 0 [(0,.mk [] zero)] hs) (.mk [] zero)

def evenB : Tree Forest := .mk (.even two (R5ZTipCompress.BT.frame.body least) []) (.mk [] .empty)
def target (n : ℕ) := host .empty (List.replicate n evenB)

theorem target_pair : target 0 = R5ZStableLineY.other 0 ∧ target 1 = ordinary := ⟨rfl,rfl⟩

/-- 任意高孩子表的换树可直接放到公用根下。孩子本身可以带弱区和普通低尾。 -/
theorem over {X Z : Type} {a : Codec X} {b : Codec Z} {f : Pass X Z} {m n : ℕ}
    {x : X} {z : Z} {u : List (Tree X)} {v : List (Tree Z)} {log : List (X × Z)}
    (e : f.small x = some z) (h : forest a b f m (n+1) u = some (log,v)) :
    (stage a b f m (n+3)).cross (host x u) = some (log,host z v) := by
  have l (k : ℕ) : (stage a b f m (k+1)).change (.mk [] x) = some ([],.mk [] z) := by
    change changeStep f (stage a b f m k) (.mk [] x) = _
    rw [changeStep,batch_nil,seq,Option.bind_some,e];rfl
  have c : (stage a b f m (n+1)).price (0,.mk [] x) = some ([],0,.mk [] z) := by
    rw [Stage.price,l];rfl
  have t : (stage a b f m (n+2)).convertTip (.odd 0 [(0,.mk [] x)] u) =
      some (log,.odd 0 [(0,.mk [] z)] v) := by
    change tipStep a b f m (stage a b f m (n+1)) (.odd 0 [(0,.mk [] x)] u) = _
    rw [forest] at h
    rw [tipStep,batch_cons c (batch_nil _),h];rfl
  change crossStep (stage a b f m (n+2)) (.mk _ (.mk [] x)) = _
  simp only [crossStep,t,l,seq,Option.bind_some,Option.map_some,List.append_nil];rfl

theorem swap_many (r : Y → Option Forest) (q : Forest → Option Y) (n m k : ℕ) :
    (stage yCodec bCodec (go r) m 4).cross (root n) =
      some (List.replicate n ([4],least),target n) ∧
    (stage bCodec yCodec (back q) k 4).cross (target n) =
      some (List.replicate n (least,[4]),root n) := by
  have e : (stage yCodec bCodec (go r) m 2).cross evenTree = some ([([4],least)],evenB) := rfl
  have b : (stage bCodec yCodec (back q) k 2).cross evenB = some ([(least,[4])],evenTree) := rfl
  constructor
  · apply over (n:=1) (x:=[]) (z:=.empty) (u:=List.replicate n evenTree)
      (v:=List.replicate n evenB) rfl
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ];exact batch_cons e ih
  apply over (n:=1) (x:=.empty) (z:=[]) (u:=List.replicate n evenB)
    (v:=List.replicate n evenTree) rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ];exact batch_cons b ih

theorem resolved (r : Y → Option Forest) (q : Forest → Option Y) (w : Y) (d : Forest) (n : ℕ) :
    resolveTrees yCodec bCodec (go r) w 4 [root n] =
      some (List.replicate n ([4],least),[target n]) ∧
    resolveTrees bCodec yCodec (back q) d 4 [target n] =
      some (List.replicate n (least,[4]),[root n]) := by
  obtain ⟨a,b⟩ := swap_many r q n (fresh (yCodec.headLeaves w)) (fresh (bCodec.headLeaves d))
  constructor
  · simpa only [resolveTrees,forest,List.append_nil] using batch_cons a (batch_nil _)
  simpa only [resolveTrees,forest,List.append_nil] using batch_cons b (batch_nil _)
end R5ZEvenY
