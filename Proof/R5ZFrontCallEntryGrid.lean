import R5ZFrontCallEntry
import R5ZFrontBookChecks
import R5ZFeeRelativeInner

/-! 非前缀、非稳定的真实四列正文。仅把第 4 列的实际偶头作为独立测试输入。 -/
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000
namespace R5ZFrontCallEntry.Grid
open OmegaY.Normalization.Scale
open R5Z R5Z.Outer R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee (secondRow)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace)
open R5ZTipStruct (Tip Tree Packet collect fresh)
open R5ZTipOrder (All)
open R5ZTipDepth (Port forward inner)
open R5ZFrontBook (ReadTree ReadTip ReadPacket Reads Physical weak)
open R5ZStableScanY (two empty)
open R5ZTipCompress.YSide (frame)
open Weak (Word)
open BTBMS (Forest)

def H : Word := [4,11,19,31,62,93,102]
def f : Word := [4,10,35,60,63]

theorem parent : yFace.Fin H ∧ yRun.stable H = true := by
  exact ⟨⟨Cert.real true,by
    rw [show yFace.q.support H = [] by decide +kernel];intro _ h;contradiction⟩,by decide +kernel⟩

/-- 不取用内表 Local 证书。只取第 4 列和四对记录。 -/
theorem copied : Y.Origin H f := by
  obtain ⟨s,e,a,_,r⟩ := Cert.actual_grid true
  obtain ⟨t,b,_,_,u⟩ := Cert.inner_grid
  refine .copied (d:=2) (k:=4) e b ⟨_,rfl,?_⟩ ?_ ?_ (by rw [len,b];rfl)
    (by rw [len,len,b,e];decide) ?_
  · intro i m;simp at m;omega
  · rw [a,Cert.bit];decide +kernel
  · have j : ∀ v ∈ Cert.table true 4, v.1 ≤ secondRow := by decide +kernel
    intro i g y
    exact j (g,i) (by rw [a] at y;exact y)
  intro x k v
  rw [r _ (by omega),u _ (by omega)]
  have y : ∀ x ∈ List.range' 3 4, Cert.symbol (Cert.table true) (x+2) =
      (Cert.symbol Cert.smaller x).map (moved 2 2) := by decide +kernel
  exact y x (List.mem_range'_1.mpr (by omega))

def tree (f : Word) : Tree Word := .mk (.even two (frame.body f) []) empty

def port (h f : Word) : Port Word :=
  ⟨fun d => if d = h then some [tree f] else none,fun _ => none,Tip.k,0,fun _ _ => 2⟩

theorem read (h f : Word) : (port h f).read h = some [tree f] := by simp [port]

theorem reads (h : Word) {u : Word} (v : yFace.real u) (n : R5ZZoneYRun.names u = []) :
    Reads (weak (port h u)) h [tree u] := by
  have b := (R5ZTipExtend.weak_frames [] (by simp [All]) 0).valid _ v
  refine ⟨List.forall_mem_singleton.mpr (.mk (.even ⟨⟨u,b,rfl,congrArg List.length n⟩,
    by simp [All],by simp,by simp⟩ (by simp [collect]))
    (.mk (by simp) R5ZFrontBook.Checks.nilTail)),?_⟩
  change [Tree.mk (.even two (frame.body u) []) (.mk [] [])].flatMap _ ⊆ _
  simp [Tree.support,Tip.support,Packet.support]
  exact List.nil_subset _

theorem real : yFace.real f := (Y.descend parent.1 parent.2 copied).1

theorem sources : Origins (weak (port H f)) Tip.k H [tree f] (originY H) := by
  refine List.forall_mem_singleton.mpr (.mk (.even ?_ (by simp [collect]))
    (.mk (by simp) R5ZFrontBook.Checks.nilTail))
  intro x as e
  change some (f,[]) = some (x,as) at e
  cases e
  exact ⟨fun _ i => False.elim (List.not_mem_nil i),.here copied⟩

open R5ZTipDepth (returns children seek liftY crownY)

def next : Word := [4,10,35,60,61,63]

theorem seek_eq (q : Port Forest) (n : ℕ) (x : Word) :
    seek yRun (forward (port H f) q) n x = seek yRun (forward (port H f) R5ZTipDepth.Checks.dst) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let q' := R5ZTipDepth.Checks.dst
    let a := forward (port H f) q
    let b := forward (port H f) q'
    change (if yRun.stable x then [x] else (children yRun a x).flatMap (seek yRun a n)) =
      (if yRun.stable x then [x] else (children yRun b x).flatMap (seek yRun b n))
    rw [show seek yRun a n = seek yRun b n from funext ih]
    split
    · rfl
    next h => simp [children,h]

theorem request (q : Port Forest) :
    inner (forward (port H f) q) H = [f] ∧ ¬ f <+: H ∧ yRun.stable f = false ∧
    Prior (weak (port H f)) yFace H f ∧ returns yRun (forward (port H f) q) H = [next] ∧
    yFace.Fin next ∧ yRun.stable next = true ∧ next < H := by
  have a := priorY parent.1 parent.2 (read H f) (reads H real (by decide +kernel)) sources q
  have n : inner (forward (port H f) q) H = [f] := rfl
  have b : returns yRun (forward (port H f) q) H = [next] := by
    rw [R5ZTipDepth.returns,n,List.flatMap_singleton,R5ZTipDepth.frontier,seek_eq];decide +kernel
  have m := R5ZTipDescent.returned R5ZTipDescent.weak crownY liftY parent.1 parent.2 (entry a)
    (x:=next) (by rw [b];exact .head _)
  exact ⟨n,by decide +kernel,by decide +kernel,a f (by rw [n];exact .head _),b,m⟩

/-- 同一合法低包树改用母头本身，原机压名成功，回调却形成自环。 -/
theorem loop (q : Port Forest) : Reads (weak (port H H)) H [tree H] ∧
    inner (forward (port H H) q) H = [H] ∧
    ¬ Origins (weak (port H H)) Tip.k H [tree H] (originY H) := by
  have a := reads H parent.1.1 (by decide +kernel)
  have i : inner (forward (port H H) q) H = [H] := rfl
  refine ⟨a,i,fun o => lt_irrefl H ?_⟩
  exact (entryY parent.1 parent.2 (read H H) a o q H (by rw [i];exact .head _)).2
end R5ZFrontCallEntry.Grid
