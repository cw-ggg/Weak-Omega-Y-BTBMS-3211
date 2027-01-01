import R5ZSelfPacketBTGraph
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace R5ZSelfPacketBT
open BTBMS (Forest)
open R5ZTipStruct (resolveTrees)
open R5ZStableScanY (Y yCodec bCodec go back)

theorem resolve (r : Y → Option Forest) (q : Forest → Option Y) :
    (∀ h, resolveTrees yCodec bCodec (go r) h 11 weakTrees = some ([],trees)) ∧
    (∀ d, resolveTrees bCodec yCodec (back q) d 11 trees = some ([],weakTrees)) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem swap (r : Y → Option Forest) (q : Forest → Option Y) :
    (∀ h, (resolveTrees yCodec bCodec (go r) h 11 weakTrees).bind
      (fun out => (writeBT 4 out.2).map (out.1,·)) = some ([],table)) ∧
    ∀ d, (readBT table).bind (resolveTrees bCodec yCodec (back q) d 11) =
      some ([],weakTrees) := by
  obtain ⟨f,g⟩ := resolve r q
  constructor
  · intro h;rw [f,Option.bind_some];simp only [write_trees le_rfl];rfl
  intro d;rw [read_table,Option.bind_some,g]

end R5ZSelfPacketBT
