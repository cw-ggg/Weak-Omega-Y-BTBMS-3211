import R5ZEvenBody
import R5ZEvenYNested
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace R5ZEvenBody
open BTBMS (Forest)
open R5ZTipStruct
open R5ZStableScanY (Y YTree two yCodec bCodec go back)
open R5ZEvenY (extended nested nested_call extended_read extended_write writeY readEven)
open R5Z.Cantor.Queries.LiftRun (toB toY terminalY terminalB)

/-- 单个无洞实孩子，保留它实际产生的唯一调用。 -/
def one {X : Type} (x b : X) := R5ZEvenBT.family x (.mk (.even two b []) (.mk [] x)) 1

theorem exchange {X Z : Type} {a : Codec X} {c : Codec Z} {f : Pass X Z} {m : ℕ}
    {x b h : X} {z d k : Z} (zero : f.small x = some z)
    (p : a.compressTip m two b [] = some (h,[])) (q : f.head h = some k)
    (r : c.expandTip m two k [] = some (d,[])) :
    forest a c f m 4 (one x b) = some ([(h,k)],one z d) := by
  refine R5ZEvenBT.exchange a c f m 1 (t:=.mk (.even two b []) (.mk [] x))
    (u:=.mk (.even two d []) (.mk [] z)) (call:=(h,k)) zero ?_
  have e : (stage a c f m 1).convertTip (.even two b []) = some ([(h,k)],.even two d []) := by
    change tipStep a c f m (stage a c f m 0) (.even two b []) = _
    simp only [tipStep,p,Option.bind_some,batch_nil,seq,q,r,Option.map_some];rfl
  have t : (stage a c f m 1).change (.mk [] x) = some ([],.mk [] z) := by
    change changeStep f (stage a c f m 0) (.mk [] x) = _
    rw [changeStep,batch_nil,seq,Option.bind_some,zero];rfl
  change crossStep (stage a c f m 1) (.mk (.even two b []) (.mk [] x)) = _
  rw [crossStep,e,seq,Option.bind_some,t];rfl

variable {r : Y → Option Forest} {q : Forest → Option Y}

theorem swapY (p : Bool) (n : ℕ) (h : r (R5ZEvenY.head p) = some (R5ZEvenBT.head n)) :
    resolveTrees yCodec bCodec (go r) (extended p) 4 [nested p] =
      some ([(R5ZEvenY.head p,R5ZEvenBT.head n)],trees n) := by
  let m := fresh (yCodec.headLeaves (extended p))
  obtain ⟨a,_,u,_⟩ := nested_call p m r
  have k : (go r).head (R5ZEvenY.head p) = some (R5ZEvenBT.head n) := by
    simp [u,h,R5ZEvenBT.stable_head]
  exact exchange (x:=[]) (z:=.empty) rfl a k (compressed n m).2

theorem swapB (p : Bool) (n : ℕ) (h : q (R5ZEvenBT.head n) = some (R5ZEvenY.head p)) :
    resolveTrees bCodec yCodec (back q) (head n) 4 (trees n) =
      some ([(R5ZEvenBT.head n,R5ZEvenY.head p)],[nested p]) := by
  let m := fresh (bCodec.headLeaves (head n))
  obtain ⟨_,a,_⟩ := nested_call p m (fun _ => none)
  have k : (back q).head (R5ZEvenBT.head n) = some (R5ZEvenY.head p) := by
    change toY q _ = _
    simp [terminalB q (R5ZEvenBT.stable_head n),h,(R5ZEvenY.permission p).2.1]
  exact exchange (x:=.empty) (z:=[]) rfl (compressed n m).1 k a

/-- 保存实日志的两端。 -/
def runY (f : Y → Option Forest) (w : Y) :=
  ((readEven w).bind (resolveTrees yCodec bCodec (go f) w 4)).bind
    (fun a => (write a.2).map (fun d => (a.1,d)))

def runB (f : Forest → Option Y) (d : Forest) :=
  ((read d).bind (resolveTrees bCodec yCodec (back f) d 4)).bind
    (fun a => (writeY a.2).map (fun w => (a.1,w)))

def resolveY (f : Y → Option Forest) (w : Y) := (runY f w).map Prod.snd
def resolveB (f : Forest → Option Y) (d : Forest) := (runB f d).map Prod.snd

theorem runY_eq (p : Bool) (n : ℕ) (h : r (R5ZEvenY.head p) = some (R5ZEvenBT.head n)) :
    runY r (extended p) = some ([(R5ZEvenY.head p,R5ZEvenBT.head n)],head n) := by
  rw [runY,extended_read,Option.bind_some,swapY p n h,Option.bind_some,write_head];rfl

theorem runB_eq (p : Bool) (n : ℕ) (h : q (R5ZEvenBT.head n) = some (R5ZEvenY.head p)) :
    runB q (head n) = some ([(R5ZEvenBT.head n,R5ZEvenY.head p)],extended p) := by
  rw [runB,read_head,Option.bind_some,swapB p n h,Option.bind_some,extended_write];rfl

theorem interface (p : Bool) (n : ℕ)
    (a : r (R5ZEvenY.head p) = some (R5ZEvenBT.head n))
    (b : q (R5ZEvenBT.head n) = some (R5ZEvenY.head p)) :
    toB (resolveY r) (extended p) = some (head n) ∧
    toY (resolveB q) (head n) = some (extended p) := by
  have u := (R5ZEvenY.extended_native p).2.1
  rw [terminalY _ u,terminalB _ (stable_head n),resolveY,resolveB,runY_eq p n a,runB_eq p n b]
  simp [u,stable_head]

theorem calls (p : Bool) (f : Y → Option Forest) (g : Forest → Option Y) :
    R5ZEvenBT.resolveY f (R5ZEvenY.head p) = some (R5ZEvenBT.head p.toNat) ∧
    R5ZEvenBT.resolveB g writeY (R5ZEvenBT.head p.toNat) = some (R5ZEvenY.head p) := by
  have t : [R5ZEvenY.target p.toNat] = R5ZEvenBT.trees p.toNat := by cases p <;> rfl
  obtain ⟨a,_,b,_⟩ := R5ZEvenY.callback p f g (R5ZEvenBT.head p.toNat)
  rw [R5ZEvenBT.resolveY,a,t,Option.bind_some,R5ZEvenBT.write_head]
  rw [R5ZEvenY.fromB,t] at b
  rw [R5ZEvenBT.resolveB,R5ZEvenBT.read_head,Option.bind_some]
  exact ⟨rfl,b⟩

theorem actual_swap (p : Bool) (f : Y → Option Forest) (g : Forest → Option Y) :
    runY (R5ZEvenBT.resolveY f) (extended p) =
      some ([(R5ZEvenY.head p,R5ZEvenBT.head p.toNat)],head p.toNat) ∧
    runB (R5ZEvenBT.resolveB g writeY) (head p.toNat) =
      some ([(R5ZEvenBT.head p.toNat,R5ZEvenY.head p)],extended p) := by
  obtain ⟨a,b⟩ := calls p f g
  exact ⟨runY_eq p _ a,runB_eq p _ b⟩

theorem terminal (p : Bool) (f : Y → Option Forest) (g : Forest → Option Y) :
    toB (resolveY (R5ZEvenBT.resolveY f)) (extended p) = some (head p.toNat) ∧
    toY (resolveB (R5ZEvenBT.resolveB g writeY)) (head p.toNat) = some (extended p) := by
  obtain ⟨a,b⟩ := calls p f g
  exact interface p _ a b

theorem tree_support (n : ℕ) : (scan bCodec.leaves 5).tree (trees n)[0] = [] ∧
    bCodec.headLeaves (head n) = [] := by
  refine ⟨rfl,?_⟩
  change R5ZTipCompress.indices R5Z.Cantor.Codec.forests (R5ZZoneBTRun.values (head n)) = _
  rw [R5ZZoneBTRun.values_eq,names_head];rfl

end R5ZEvenBody
