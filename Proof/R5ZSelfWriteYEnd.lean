import R5ZSelfWriteYLow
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
open R5ZFullRealY (pre pre_lt diff_pre costI)
open R5ZStableLineY (add difference)

def finalGroup (j u : ℕ) : Group := ⟨u,j+2,j+1,u,[],pre j [I,unit]⟩

def postLow (s : Allocation) (l : Addr) (a : Key) : Allocation :=
  {s with last := l,total := add s.total [a],axis.rows := s.axis.rows ++ [(l,[a])]}

theorem plus_unit (j : ℕ) : add (pre j [I]) [unit] = pre j [I,unit] := by
  simp [add,pre,costI.not_gt]

theorem plus_private (j : ℕ) : add (pre j []) [I] = pre j [I] :=
  R5ZFullRealY.add_pre j ((R5ZFullWriteY.Reduced.low_lt 0).trans
    (R5ZFullWriteY.Reduced.top_lt 0)).le

/-- 先有整费前段，再继承一笔单位私价。此时目标还差一裸，不能在旧低行停止。 -/
theorem inherited_private {j u : ℕ} {s : Allocation} (t : s.total = pre j []) (l : s.last < lo j) :
    visit (finalGroup j u) s (some (lo j,[I])) = some (postLow s (lo j) I) := by
  apply R5ZFullRealY.low_visit rfl l
  · rw [t];exact pre_lt j List.Lex.nil
  rw [t,plus_private];exact pre_lt j (List.Lex.cons List.Lex.nil)

/-- 有剩余的一裸时，自由组实际只开零次。 -/
theorem final_unit {j u : ℕ} {s : Allocation} (t : s.total = pre j [I]) (l : s.last < bare u 0) :
    visit (finalGroup j u) s none = some (postLow s (bare u 0) unit) := by
  have n : pre j [I] ≠ pre j [I,unit] := (pre_lt j (List.Lex.cons List.Lex.nil : [I] < [I,unit])).ne
  simp [visit,finalGroup,t,n,lowPay,l,diff_pre,show difference [I] [I,unit] = [unit] from rfl,
    save,guard,postLow,show pureFee unit = true from rfl,show exponent unit = 0 from rfl]

def postHigh : Allocation :=
  let rows := ({} : Axis).rows ++ [(lo 0,[K 0]),(ext 0 1,[K 1]),((hi 0).tip 5 0,[K 2]),(hi 0,[D])]
  {axis := ⟨rows,[⟨hi 0,[K 2],K 3⟩]⟩,total := [D],last := hi 0}

theorem extension :
    ((finishI 1).axis.rows.map some ++ [none]).foldlM (visit (finalGroup 1 5)) {} =
      some {terminal with grants := []} := by
  let v := visit (finalGroup 1 5)
  let rs := ({} : Axis).rows ++ [(lo 0,[K 0]),(ext 0 1,[K 1]),(hi 0,[D])]
  have a : (rs.map some).foldlM v {} = some postHigh := rfl
  change (rs.map some ++ [some (lo 1,[I]),none]).foldlM v {} = _
  rw [List.foldlM_append,a,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons]
  unfold v
  rw [inherited_private (j:=1) rfl (by decide),Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,
    final_unit (j:=1) rfl (by decide)]
  rfl

theorem allocated_tail : allocate 5 path2 tailCharges = some terminal := by
  change (( ((finishI 1).axis.rows.map some ++ [none]).foldlM (visit (finalGroup 1 5)) {}).bind
    fun a => do
      guard (decide (a.total = (finalGroup 1 5).target))
      let b := if secondRow = a.last then a else {a with grants := a.grants ++ [entry 5 a.last]}
      if b.rest.isEmpty then groups 5 path2 2 [] b else return b) = _
  rw [extension];rfl
end R5ZSelfWriteY
