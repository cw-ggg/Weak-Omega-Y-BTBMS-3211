import R5ZSelfWriteYLow
import R5ZSelfWriteYCrown
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table
open R5ZFullWriteY.Reduced (D I)
open R5ZFullRealY (lo hi ext K route axisAt finishD finishI granted charges)
open R5ZTipStruct (resolveTrees)

/-- 与双向换树器对接。普通侧只用空、单位、一次双宿主三种包。 -/
def forestB : List (R5ZTipStruct.Tree BTBMS.Forest) :=
  let e := R5ZFullReadY.vacuum
  let d := R5ZFullReadY.delta
  let i : R5ZTipStruct.Packet BTBMS.Forest := .mk [] R5ZStableScanY.one
  let z : R5ZTipStruct.Tree BTBMS.Forest := .mk (.odd 2 [(2,d),(2,i),(2,e)] []) e
  let t : R5ZTipStruct.Tree BTBMS.Forest := .mk (.odd 1 [(1,d),(1,i)] [z]) e
  let s : R5ZTipStruct.Tree BTBMS.Forest := .mk (.odd 1 [(1,d),(1,i)] []) (.mk [t] .empty)
  [.mk (.odd 0 [(0,d)] [s]) e]

theorem swap (q : BTBMS.Forest → Option Y) (d : BTBMS.Forest) :
    resolveTrees bCodec yCodec (back q) d 11 forestB = some ([],forest) := rfl

def writeOriginal (ts : List YTree) := (R5ZSelfWriteY.writeY ts).bind (fun v => YRestore.read? [v])

theorem inverse (q : BTBMS.Forest → Option Y) (d : BTBMS.Forest) :
    (resolveTrees bCodec yCodec (back q) d 11 forestB).bind (fun p => writeOriginal p.2) = some y := by
  rw [swap,Option.bind_some,writeOriginal,written,Option.bind_some,restored.2.2]

theorem output : R5ZSelfWriteY.writeY forest = some w ∧
    (R5ZSelfWriteY.writeY forest).map (fun v => YRestore.restoreY [v]) = some y ∧
    writeOriginal forest = some y ∧ R5Z.LetterRun.entry y = [w] := by
  rw [writeOriginal,written,Option.map_some,Option.bind_some,restored.2.1,restored.2.2]
  exact ⟨rfl,rfl,rfl,encoded.2⟩

open R5Z.LetterRun R5Z.StrongRun
open R5Z.Fee.Pieces.Forest.Relative.Cert (record rest)
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Normalization.Scale.Machine (quickInput)

/-- 从最高格表的有限验证得到原生许可和每条实际严格记录。 -/
theorem from_rows {g : Grid} {r : ℕ} (v : Valid g) (c : Returns g r) :
    ∃ s : Expr, s.val = decode g ∧ rows (quickInput s) = g ∧ Local (code s) r ∧
      after (code s) r = rest (cells g) g.length r := by
  obtain ⟨s,e,b,l,a⟩ := represent v
  have k := c.1
  simp only [List.mem_range] at k
  refine ⟨s,e,a,Fee.Pieces.Forest.Relative.Cert.inside b l (code_order _) k c.2,?_⟩
  rw [after,l,rest]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range'_1.mp hi
  exact record b _ (k _ (by omega))

theorem native_trace : ∃ s : Expr, s.val = 1 :: 2 :: w ∧ Local (code s) 2 ∧
    R5ZSelfWriteY.render forest = some (after (code s) 2) ∧
    (R5ZSelfWriteY.render forest).bind fill = some (rows (quickInput s)) ∧
    decode (rows (quickInput s)) = s.val := by
  obtain ⟨s,e,a,t,b⟩ := from_rows actual.1 actual.2
  refine ⟨s,e.trans decoded,t,?_⟩
  rw [rendered,b,Option.bind_some,filled,a,e]
  exact ⟨by decide +kernel,rfl,rfl⟩

theorem stable : R5ZZoneYRun.treeHead w = w ∧ R5ZZoneYRun.supportLeaves w = [] ∧
    R5ZHeadWF.yFace.Fin w ∧ R5ZStableY.stable w = true := by
  obtain ⟨s,e,t,_⟩ := native_trace
  exact R5ZYLiftPosition.stable_head (d:=w)
    ⟨⟨⟨[9,24,38,79],rfl,by decide⟩,s,e,t⟩,[9,24,38,79],rfl,by intro x m;simp at m;omega⟩
    (by unfold R5ZYLiftPosition.Spaced;decide) ⟨[38,79],rfl⟩

theorem from_bills : (assemble bills).bind R5ZSelfWriteY.writeY = some w ∧
    (assemble bills).bind writeOriginal = some y := by
  rw [assembled,Option.bind_some,Option.bind_some]
  exact ⟨written,output.2.2.1⟩
end R5ZSelfWriteY
