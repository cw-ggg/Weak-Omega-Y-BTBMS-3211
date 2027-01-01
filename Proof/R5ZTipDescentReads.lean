import R5ZTipDescentForest
import R5ZStableScanYDescent
import R5ZStableCrownBT

namespace R5ZTipDescent
open R5ZTipDepth R5ZTipStruct R5ZHeadWF R5Z.Cantor.Queries
open R5Z.Cantor.Queries.LiftRun (yRun bRun)
open BTBMS (Forest)
open R5Z.Cantor.Weak (Word)
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
variable {p : Port Word} {q : Port Forest}

namespace ScanY
open R5ZStableScanY

theorem node {y : Word} {i m : ℕ} {t : YTree} {B : Word → Prop}
    (r : child y i = some t) (v : B [4]) : TreeOK (sourceY p) m B t := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at r
  obtain ⟨u,_,l,k,rfl⟩ := r
  have z : l = empty ∨ l = .mk [evenTree] [] := by
    rw [lower] at k
    split at k
    · exact .inl (Option.some.inj k).symm
    split at k
    · exact .inr (Option.some.inj k).symm
    contradiction
  have fees : ∀ pair ∈ [(0,up u)], PacketOK (sourceY p) m B pair.2 :=
    List.forall_mem_singleton.mpr repeated
  rcases z with rfl|rfl
  · exact tree (odd fees (ts:=[]) (by simp)) bare
  have c : (sourceY p).compressTip m two (R5ZTipCompress.YSide.encode [1,2,4]) [] =
      some ([4],[]) := rfl
  have innerTree : TreeOK (sourceY p) m B evenTree := tree (even c v (by simp)) bare
  exact tree (odd fees (List.forall_mem_singleton.mpr innerTree)) bare

/-- 只要成功读树的结果来自这一原生分支，任意结构预算均可。 -/
theorem initial (q : Port Forest) (r : ∀ c, yFace.Fin c → yRun.stable c = true →
    ∀ ts, p.read c = some ts → read c = some ts) : Initial yRun yFace (forward p q) := by
  intro c f h
  apply entry
  intro ts e t j
  obtain ⟨_,_,b⟩ := R5Z.Cantor.Table.memberRight (R5Z.Cantor.Table.map_iff.mp (r c f h ts e)) j
  refine node (p:=p) (B:=Prior yFace c) b ?_
  refine ⟨small_head,?_⟩
  obtain ⟨v,rfl,_⟩ := f.1.2
  obtain ⟨ne,_,_⟩ := R5ZStableY.stable_iff.mp h
  cases v with
  | nil => contradiction
  | cons => exact List.Lex.cons List.Lex.nil

theorem solved (p : Port Word) (q : Port Forest) :
    Solved yRun bRun (forward {p with read := read} q) yFace.Fin :=
  solvedY (initial q (fun _ _ _ _ e => e))
end ScanY

namespace ScanB
open R5ZStableCrownBT R5ZStableInflate

theorem quiet {z u m : ℕ} {path : List ℕ} {R : List BTBMS.Column} {ts : List BTree}
    (r : Reads z u path R ts) (a : Codec Forest) (B : Forest → Prop) :
    ∀ t ∈ ts, TreeOK a m B t := by
  induction r with
  | nil => simp
  | @node z u p j path c Y T D S r hs ls us _ _ _ _ pay _ _ _ _ _ _ sub rest =>
    rw [List.forall_mem_cons]
    refine ⟨tree (odd ?_ (fun _ i => sub _ (List.mem_append_left _ i)))
      (packet (fun _ i => sub _ (List.mem_append_right _ i))),rest⟩
    intro t i
    obtain ⟨_,_,h⟩ := R5Z.Cantor.Table.memberRight pay i
    rw [h.2.2.2]
    exact repeated

/-- 这个奇头分支的全部高低孩子及价内包均不请求偶头。 -/
theorem initial (p : Port Word) (r : ∀ c, bFace.Fin c → bRun.stable c = true →
    ∀ ts, q.read c = some ts → R5ZStableCrownBT.ReadHead c ts) : Initial bRun bFace (backward q p) := by
  intro c f h
  apply entry
  intro ts e
  obtain ⟨_,_,_,a,_⟩ := r c f h ts e
  exact quiet a _ _

theorem solved (p : Port Word) (r : ∀ c, bFace.Fin c → bRun.stable c = true →
    ∀ ts, q.read c = some ts → R5ZStableCrownBT.ReadHead c ts) : Solved bRun yRun (backward q p) bFace.Fin :=
  solvedB (initial p r)
end ScanB
end R5ZTipDescent
