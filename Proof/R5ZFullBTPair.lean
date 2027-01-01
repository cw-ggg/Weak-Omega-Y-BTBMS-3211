import R5ZFullBTPairGraph

/-! 同形换树，只有空值和单位值走小项换算。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace R5ZFullBTPair
open BTBMS (Forest)
open R5ZTipStruct
open R5ZStableScanY hiding read
open R5ZStableBT (decodeHead)

variable {X Z : Type} {x v : X} {z w : Z}

theorem run_price (a : Codec X) (b : Codec Z) (f : Pass X Z) (m n j d : ℕ)
    (e : f.small x = some z) (h : f.small v = some w) :
    (stage a b f m (n+3)).price (j,.mk (List.replicate d (plain x)) v) =
      some ([],j,.mk (List.replicate d (plain z)) w) := by
  have l : (stage a b f m (n+1)).change (.mk [] x) = some ([],.mk [] z) := by
    change changeStep f (stage a b f m n) (.mk [] x) = _
    rw [changeStep,batch_nil,seq,Option.bind_some,e];rfl
  have u : (stage a b f m (n+2)).cross (plain x) = some ([],plain z) := by
    change crossStep (stage a b f m (n+1)) (.mk .dual (.mk [] x)) = _
    rw [crossStep,seq,l];rfl
  have many : batch (stage a b f m (n+2)).cross (List.replicate d (plain x)) =
      some ([],List.replicate d (plain z)) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.replicate_succ];exact batch_cons u ih
  rw [Stage.price]
  change (changeStep f (stage a b f m (n+2)) (.mk (List.replicate d (plain x)) v)).map _ = _
  rw [changeStep,many,seq,Option.bind_some,h];rfl

def inner {A : Type} (x v : A) (d : ℕ) : Tree A :=
  .mk (.odd 1 [(1,.mk (List.replicate d (plain x)) x),(1,.mk [] v)] []) (.mk [] x)

def outer {A : Type} (x v : A) (d : ℕ) : Tree A :=
  .mk (.odd 0 [(0,.mk (List.replicate d (plain x)) x)] [inner x v d]) (.mk [] x)

theorem run_pair (a : Codec X) (b : Codec Z) (f : Pass X Z) (m d : ℕ)
    (e : f.small x = some z) (h : f.small v = some w) :
    forest a b f m 7 (pair x v d) = some ([],pair z w d) := by
  have l (n) : (stage a b f m (n+1)).change (.mk [] x) = some ([],.mk [] z) := by
    change changeStep f (stage a b f m n) (.mk [] x) = _
    rw [changeStep,batch_nil,seq,Option.bind_some,e];rfl
  have last : (stage a b f m 3).price (1,.mk [] v) = some ([],1,.mk [] w) :=
    run_price a b f m 0 1 0 e h
  have c : (stage a b f m 5).cross (inner x v d) = some ([],inner z w d) := by
    change crossStep (stage a b f m 4) (.mk _ (.mk [] x)) = _
    rw [crossStep,l]
    have t := batch_cons (run_price a b f m 0 1 d e e) (batch_cons last (batch_nil _))
    change seq (tipStep a b f m (stage a b f m 3) (.odd 1 _ [])) _ = _
    rw [tipStep,t,batch_nil];rfl
  have r : (stage a b f m 7).cross (outer x v d) = some ([],outer z w d) := by
    change crossStep (stage a b f m 6) (.mk _ (.mk [] x)) = _
    rw [crossStep,l]
    have t := batch_cons (run_price a b f m 2 0 d e e) (batch_nil _)
    change seq (tipStep a b f m (stage a b f m 5) (.odd 0 _ [inner x v d])) _ = _
    rw [tipStep,t,batch_cons c (batch_nil _)];rfl
  exact batch_cons r (batch_nil _)

theorem resolve (k : ℕ) (p : Bool) (r : Y → Option Forest) (q : Forest → Option Y) :
    (∀ h, resolveTrees yCodec bCodec (go r) h 7 (weakTrees k p) = some ([],trees k p)) ∧
    (∀ d, resolveTrees bCodec yCodec (back q) d 7 (trees k p) = some ([],weakTrees k p)) := by
  constructor
  · intro h;rw [resolveTrees]
    exact run_pair yCodec bCodec (go r) _ (k+1) (x:=[]) (z:=.empty)
      (v:=if p then [1] else []) (w:=value p) rfl (by cases p <;> rfl)
  intro d;rw [resolveTrees]
  exact run_pair bCodec yCodec (back q) _ (k+1) (x:=.empty) (z:=[])
    (v:=value p) (w:=if p then [1] else []) rfl (by cases p <;> rfl)

theorem swap (k : ℕ) (p : Bool) (r : Y → Option Forest) (q : Forest → Option Y) :
    (∀ h, (resolveTrees yCodec bCodec (go r) h 7 (weakTrees k p)).bind
      (fun v => (write v.2).map (fun d => (v.1,decodeHead d))) = some ([],original k p)) ∧
    (read (head k p)).bind (resolveTrees bCodec yCodec (back q) (head k p) 7) =
      some ([],weakTrees k p) := by
  obtain ⟨a,b⟩ := resolve k p r q
  constructor
  · intro h;rw [a,Option.bind_some]
    change (write (trees k p)).map _ = _
    rw [write_trees,Option.map_some,decoded]
  rw [read_head,Option.bind_some,b]
end R5ZFullBTPair
