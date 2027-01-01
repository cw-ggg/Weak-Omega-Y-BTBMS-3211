import R5ZEvenBT
import R5ZSiteMin
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace R5ZEvenBT
open BTBMS (Forest)
open R5ZTipStruct
open R5ZStableScanY (grade Y YTree evenTree empty two branch ordinary sample actual yCodec bCodec go back)
open R5ZRenameBT (least)
open R5ZHeadWF (bFace)
open R5ZZoneBTRun (values values_eq supportLeaves)
open R5Z.Cantor.Codec (forests)
open R5ZTipCompress (indices)

theorem support (n : ℕ) : supportLeaves (head n) = [] := by
  rw [supportLeaves,values_eq,names_head];rfl

theorem ready (n : ℕ) : bFace.Fin (head n) := by
  refine ⟨real n,?_⟩
  intro x m
  change x ∈ supportLeaves (head n) at m
  rw [support] at m;contradiction

theorem small (n : ℕ) : bFace.Fin least ∧ least < head n ∧ least.cols.length < (head n).cols.length := by
  refine ⟨⟨R5ZSiteMin.realB.1,?_⟩,?_,?_⟩
  · intro x m;exact (List.not_mem_nil m).elim
  · rw [encoded];exact (R5Z.Phys.board_lt _ _).mpr (List.Lex.cons List.Lex.nil)
  rw [encoded];simp [least,BTBMS.Tree.cols]

theorem no_names (n : ℕ) : bCodec.headLeaves (head n) = [] := by
  change indices forests (values (head n)) = _
  rw [values_eq,names_head];rfl

abbrev weakTrees (n : ℕ) : List YTree :=
  [.mk (.odd 0 [(0,empty)] (List.replicate n evenTree)) empty]

def family {X : Type} (x : X) (t : Tree X) (n : ℕ) : List (Tree X) :=
  [.mk (.odd 0 [(0,.mk [] x)] (List.replicate n t)) (.mk [] x)]

theorem exchange {X Z : Type} (a : Codec X) (b : Codec Z) (f : Pass X Z) (m n : ℕ)
    {x : X} {z : Z} {t : Tree X} {u : Tree Z} {call : X × Z}
    (v : f.small x = some z) (h : (stage a b f m 2).cross t = some ([call],u)) :
    forest a b f m 4 (family x t n) = some (List.replicate n call,family z u n) := by
  have e (k : ℕ) : (stage a b f m (k+1)).change (.mk [] x) = some ([],.mk [] z) := by
    change changeStep f (stage a b f m k) (.mk [] x) = _
    rw [changeStep,batch_nil,seq,Option.bind_some,v];rfl
  have price : (stage a b f m 2).price (0,.mk [] x) = some ([],0,.mk [] z) := by
    rw [Stage.price];change ((stage a b f m (1+1)).change (.mk [] x)).map _ = _
    rw [e];rfl
  have many : batch (stage a b f m 2).cross (List.replicate n t) =
      some (List.replicate n call,List.replicate n u) := by
    induction n with
    | zero => rfl
    | succ n ih => exact batch_cons h ih
  have tip : (stage a b f m 3).convertTip (.odd 0 [(0,.mk [] x)] (List.replicate n t)) =
      some (List.replicate n call,.odd 0 [(0,.mk [] z)] (List.replicate n u)) := by
    change tipStep a b f m (stage a b f m 2) (.odd 0 [(0,.mk [] x)] (List.replicate n t)) = _
    rw [tipStep,batch_cons price (batch_nil _),seq,Option.bind_some,many];rfl
  have root : (stage a b f m 4).cross (.mk (.odd 0 [(0,.mk [] x)] (List.replicate n t)) (.mk [] x)) =
      some (List.replicate n call,.mk (.odd 0 [(0,.mk [] z)] (List.replicate n u)) (.mk [] z)) := by
    change crossStep (stage a b f m 3) (.mk _ (.mk [] x)) = _
    rw [crossStep,tip,seq,Option.bind_some,e 2,Option.map_some,Option.map_some,List.append_nil]
  simpa only [List.append_nil,forest,family] using batch_cons root (batch_nil _)

theorem swap (r : Y → Option Forest) (q : Forest → Option Y) (n : ℕ) :
    forest yCodec bCodec (go r) 0 4 (weakTrees n) = some (List.replicate n ([4],least),trees n) ∧
    resolveTrees bCodec yCodec (back q) (head n) 4 (trees n) =
      some (List.replicate n (least,[4]),weakTrees n) := by
  rw [resolveTrees,no_names]
  exact ⟨exchange yCodec bCodec (go r) 0 n (x:=[]) (z:=.empty) (t:=evenTree) (u:=leaf two)
      (call:=([4],least)) rfl rfl,
    exchange bCodec yCodec (back q) 0 n (x:=.empty) (z:=[]) (t:=leaf two) (u:=evenTree)
      (call:=(least,[4])) rfl rfl⟩

/-- 读普通实头、换出弱树。日志中的每一项都有普通侧的严格下降。 -/
theorem descent (q : Forest → Option Y) {d : Forest} {log : List (Forest × Y)} {ts : List YTree}
    (run : (read d).bind (resolveTrees bCodec yCodec (back q) d 4) = some (log,ts)) :
    bFace.Fin d ∧ log.length + 2 = d.cols.length ∧
    ∀ pair ∈ log, pair = (least,[4]) ∧ bFace.Fin pair.1 ∧ pair.1 < d ∧ pair.1.cols.length < d.cols.length := by
  obtain ⟨bs,r,t⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨n,rfl,rfl⟩ := read_range.mp r
  rw [(swap (fun _ => none) q n).2] at t
  cases t
  refine ⟨ready n,?_,?_⟩
  · rw [encoded];simp [BTBMS.Tree.cols]
  intro p h
  obtain rfl := (List.mem_replicate.mp h).2
  exact ⟨rfl,small n⟩

/-- 正向从实际 Y 树写出普通实头，逆向从普通原表的实头还原到同一棵 Y 树。 -/
theorem actual_swap (r : Y → Option Forest) (q : Forest → Option Y) :
    ((R5ZStableScanY.read sample).bind (resolveTrees yCodec bCodec (go r) sample 4)).bind
        (fun v => (write v.2).map (fun d => (v.1,d))) = some ([([4],least)],head 1) ∧
    (read (head 1)).bind (resolveTrees bCodec yCodec (back q) (head 1) 4) =
        some ([(least,[4])],[branch]) := by
  rw [actual,Option.bind_some,(R5ZStableScanY.swap r q).1,Option.bind_some,read_head,Option.bind_some]
  exact ⟨congrArg (Option.map (fun d => ([([4],least)],d))) (write_head 1),(swap r q 1).2⟩

theorem bare_swap (r : Y → Option Forest) (q : Forest → Option Y) :
    ((R5ZStableScanY.read [4,8]).bind (resolveTrees yCodec bCodec (go r) [4,8] 4)).bind
        (fun v => (write v.2).map (fun d => (v.1,d))) = some ([],head 0) ∧
    (read (head 0)).bind (resolveTrees bCodec yCodec (back q) (head 0) 4) =
        some ([],R5ZStableLineBT.baseTrees) := by
  have e : (R5ZStableScanY.read [4,8]).bind (resolveTrees yCodec bCodec (go r) [4,8] 4) =
      some ([],trees 0) := (swap r q 0).1
  rw [e,Option.bind_some,read_head,Option.bind_some]
  exact ⟨congrArg (Option.map (fun d => (([] : List (Y × Forest)),d))) (write_head 0),(swap r q 0).2⟩

/-- 普通实头经过读树和换树后交给外部的弱侧写树器。 -/
def resolveB (q : Forest → Option Y) (emit : List YTree → Option Y) (d : Forest) :=
  ((read d).bind (resolveTrees bCodec yCodec (back q) d 4)).bind (fun v => emit v.2)

theorem resolveB_eq (q : Forest → Option Y) (emit : List YTree → Option Y) (n : ℕ) :
    resolveB q emit (head n) = emit (weakTrees n) := by
  rw [resolveB,read_head,Option.bind_some,(swap (fun _ => none) q n).2];rfl

def resolveY (r : Y → Option Forest) (y : Y) :=
  ((R5ZStableScanY.read y).bind (resolveTrees yCodec bCodec (go r) y 4)).bind (fun v => write v.2)

theorem resolveY_eq (r : Y → Option Forest) : resolveY r sample = some (head 1) := by
  rw [resolveY,actual,Option.bind_some,(R5ZStableScanY.swap r (fun _ => none)).1,Option.bind_some]
  exact write_head 1

open R5Z.Cantor.Queries.LiftRun (toB toY terminalY terminalB)

theorem terminal (r : Y → Option Forest) (q : Forest → Option Y) (emit : List YTree → Option Y) :
    toB (resolveY r) sample = some (head 1) ∧
    toY (resolveB q emit) (head 1) = (emit [branch]).filter R5ZStableY.stable := by
  rw [terminalY (x:=sample) (resolveY r) R5ZStableScanY.test_head.2,resolveY_eq,terminalB _ (stable_head 1),resolveB_eq]
  exact ⟨by simp [stable_head],rfl⟩

end R5ZEvenBT
