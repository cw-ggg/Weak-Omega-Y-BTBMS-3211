import R5ZEvenBodySwap
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace R5ZEvenBody
open BTBMS (Forest)
open R5ZTipStruct
open R5ZStableScanY (Y YTree two yCodec bCodec go back)
open R5Z.Cantor.Queries.LiftRun (toY terminalB)
open R5ZHeadWF (bFace)

theorem single {X Z A B : Type} (f : A → Out X Z B) (x : A) :
    batch f [x] = (f x).map (fun p => (p.1,[p.2])) := by
  unfold batch
  rw [show R5Z.Joint.Program.gather f [x] = (f x).bind (fun v => some [v]) from rfl]
  cases f x with
  | none => rfl
  | some v => simp

/-- 整次换树在回调不成功时也有精确公式。 -/
theorem trace (q : Forest → Option Y) (n : ℕ) :
    resolveTrees bCodec yCodec (back q) (head n) 4 (trees n) =
      ((q (R5ZEvenBT.head n)).filter R5ZStableY.stable).bind (fun w =>
        (yCodec.expandTip 0 two w []).map (fun r =>
          ([(R5ZEvenBT.head n,w)],[R5ZEvenY.host [] [.mk (.even two r.1 r.2) (.mk [] [])]]))) := by
  let s := stage bCodec yCodec (back q) 0
  have k : (back q).head (R5ZEvenBT.head n) = (q (R5ZEvenBT.head n)).filter R5ZStableY.stable :=
    terminalB q (R5ZEvenBT.stable_head n)
  have e : (s 1).convertTip (.even two (skeleton n) []) =
      ((q (R5ZEvenBT.head n)).filter R5ZStableY.stable).bind (fun w =>
        (yCodec.expandTip 0 two w []).map (fun r => ([(R5ZEvenBT.head n,w)],.even two r.1 r.2))) := by
    change tipStep bCodec yCodec (back q) 0 (s 0) (.even two (skeleton n) []) = _
    simp only [tipStep,(compressed n 0).1,Option.bind_some,batch_nil,seq,k]
    simp
  have g : (s 3).convertTip (.odd 0 [(0,R5ZEvenBT.blank)] [tip (skeleton n)]) =
      ((s 2).cross (tip (skeleton n))).map (fun p =>
        (p.1,.odd 0 [(0,.mk [] [])] [p.2])) := by
    change tipStep bCodec yCodec (back q) 0 (s 2) (.odd 0 [(0,R5ZEvenBT.blank)] [tip (skeleton n)]) = _
    rw [tipStep,single,single,show (s 2).price (0,R5ZEvenBT.blank) = some ([],0,.mk [] []) from rfl]
    simp [seq,Function.comp_def]
  rw [resolveTrees,(tree_support n).2,forest,trees,single]
  change (crossStep (s 3) (.mk (.odd 0 [(0,R5ZEvenBT.blank)] [tip (skeleton n)]) R5ZEvenBT.blank)).map _ = _
  rw [crossStep,g,show (s 3).change R5ZEvenBT.blank = some ([],.mk [] []) from rfl,
    show (s 2).cross (tip (skeleton n)) = crossStep (s 1) (.mk (.even two (skeleton n) []) R5ZEvenBT.blank) from rfl,
    crossStep,e,show (s 1).change R5ZEvenBT.blank = some ([],.mk [] []) from rfl]
  simp [seq]
  cases (q (R5ZEvenBT.head n)).filter R5ZStableY.stable with
  | none => rfl
  | some w => simp only [Option.bind_some];cases yCodec.expandTip 0 two w [] <;> rfl

theorem descent {q : Forest → Option Y} {d : Forest} {log : List (Forest × Y)} {w : Y}
    (run : runB q d = some (log,w)) :
    bFace.Fin d ∧ ∃ n y, d = head n ∧ log = [(R5ZEvenBT.head n,y)] ∧
      q (R5ZEvenBT.head n) = some y ∧ R5ZStableY.stable y = true ∧
      bFace.Fin (R5ZEvenBT.head n) ∧ R5ZEvenBT.head n < d ∧
      (R5ZEvenBT.head n).cols.length + 2 = d.cols.length := by
  obtain ⟨a,h,e⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ts,r,t⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,rfl,rfl⟩ := read_range.mp r
  rw [trace] at t
  obtain ⟨y,u,v⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp v
  obtain ⟨_,_,g⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨z,p⟩ := Option.filter_eq_some_iff.mp u
  exact ⟨ready n,n,y,rfl,(congrArg Prod.fst g).symm,z,p,R5ZEvenBT.ready n,smaller n⟩

end R5ZEvenBody
