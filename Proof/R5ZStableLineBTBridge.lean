import R5ZStableLineBT

/-! 稳定单根的交界。闭式读回只解释这个形状的弱侧树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
namespace R5ZStableLineBT
open BTBMS (Forest)
open R5ZTipStruct
open R5ZStableScanY hiding read
open R5ZStableInflate (BTree)
open R5ZStableBT (encodeHead decodeHead)
open R5TriProbe (L)

theorem swap (r : Y → Option Forest) (q : Forest → Option Y) (k : ℕ) :
    ((R5ZStableScanY.read (line k)).bind (resolveTrees yCodec bCodec (go r) (line k) 5)).bind
        (fun v => (write v.2).map (fun d => (v.1,decodeHead d))) = some ([],L k) ∧
    ((read (encodeHead (L k))).bind (resolveTrees bCodec yCodec (back q) (head k) 5)).bind
        (fun v => (v.2.head?.bind recover).map (fun w => (v.1,w))) = some ([],line k) := by
  constructor
  · rw [(line_swap r q k).1,Option.bind_some]
    change (write (trees k)).map _ = _
    rw [write_trees,Option.map_some,decoded]
  change ((read (head k)).bind _).bind _ = _
  have t : resolveTrees bCodec yCodec (back q) (head k) 5 (trees k) = some ([],[tower k]) := by
    rw [resolveTrees,forest]
    exact batch_cons (run_units bCodec yCodec (back q) _ k (x:=.empty) (z:=[]) (x':=one)
      (z':=[1]) rfl one_swap.2) (batch_nil _)
  have b := line_back k
  rw [line_read,Option.bind_some] at b
  rw [read_head,Option.bind_some,t,Option.bind_some]
  change ([tower k].head?.bind recover).map _ = _
  rw [b];rfl

abbrev bareTrees : List BTree := [unitTree .empty .empty 0]
abbrev baseTrees : List YTree := [unitTree [] [] 0]

theorem bare_read : R5ZStableScanY.read [4,8] = some baseTrees := by rfl

theorem bare_roundtrip : R5ZStableY.stable [4,8] = true ∧
    R5ZStableBT.stable (R5ZStableInflate.letter 0) = true ∧
    R5ZStableInflate.ReadHead (encodeHead (R5ZStableInflate.original 0)) bareTrees ∧
    (∀ d, R5ZStableInflate.BackHead bareTrees d ↔ d = R5ZStableInflate.letter 0) := by
  have t : R5ZStableInflate.Spine 0 (0+1) bareTrees := .cons .nil
  rw [R5ZStableInflate.encoded]
  exact ⟨by decide +kernel,R5ZStableInflate.letter_stable _,R5ZStableInflate.read_iff.mpr t,
    R5ZStableInflate.write_spine t⟩

theorem bare_swap (r : Y → Option Forest) (q : Forest → Option Y) :
    (R5ZStableScanY.read [4,8]).bind (resolveTrees yCodec bCodec (go r) [4,8] 5) = some ([],bareTrees) ∧
    resolveTrees bCodec yCodec (back q) (R5ZStableInflate.letter 0) 5 bareTrees = some ([],baseTrees) ∧
    (baseTrees.head?.bind recover) = some [4,8] := by
  rw [bare_read,Option.bind_some,resolveTrees,resolveTrees,forest,forest]
  exact ⟨batch_cons (run_units yCodec bCodec (go r) _ 0 (x:=[]) (z:=.empty) (x':=[]) (z':=.empty) rfl rfl)
    (batch_nil _),batch_cons (run_units bCodec yCodec (back q) _ 0 (x:=.empty) (z:=[]) (x':=.empty)
      (z':=[]) rfl rfl) (batch_nil _),rfl⟩

theorem separate (k : ℕ) : bareTrees ≠ trees k ∧
    R5ZStableInflate.letter 0 ≠ head k ∧ read (R5ZStableInflate.letter 0) = none ∧ write bareTrees = none := by
  refine ⟨?_,?_,rfl,rfl⟩
  · simp [bareTrees,trees,unitTree,one,BTBMS.Tree.empty]
  rw [encoded];simp [R5ZStableInflate.letter,R5Z.HistStart.Bare.bar,List.replicate_succ]

end R5ZStableLineBT
