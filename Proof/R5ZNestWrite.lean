import R5ZNestWriteDecode
set_option autoImplicit false
set_option maxRecDepth 16000
namespace R5ZNestWrite
open R5Z R5Z.Fee
open R5ZEvenY (writeY host childOf move spine readSpine)
open R5ZEvenFamily (original physical highLine rootLine)

/-- 每个自然数 n，实偶孩子的骨架含 n 条后继高行。 -/
theorem written (n : ℕ) : writeY [host [] [childOf (original n)]] =
    some ([4,8,13,20] ++ List.replicate n 28) := by
  rw [writeY,rendered_filled,Option.map_some,decoded];rfl

/-- 读回时，去掉外层四格后，空格仍在原骨架所要求的位置。 -/
theorem spine_back (n : ℕ) : readSpine 4 (((grid n).drop 5).map (List.drop 4)) = original n := by
  have body : spine (original n) = rootLine :: (List.range n).map highLine := by
    rw [spine,(physical n).1];rfl
  have e : ((grid n).drop 5).map (List.drop 4) = (spine (original n)).map (move 4) := by
    have a : List.drop 4 ∘ high = move 4 ∘ highLine := by
      funext k
      rw [Function.comp_apply,Function.comp_apply,move_high];rfl
    rw [body,List.map_cons,List.map_map,←a,←List.map_map];rfl
  have h : ∀ c ∈ spine (original n), c.take 2 = [some ground,some secondRow] := by
    rw [body]
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  obtain ⟨s,v,_⟩ := R5ZEvenFamily.native n
  rw [e,←v]
  rw [←v] at h
  exact R5ZEvenY.recover_spine (by rw [v];rfl) (by decide) h
end R5ZNestWrite
