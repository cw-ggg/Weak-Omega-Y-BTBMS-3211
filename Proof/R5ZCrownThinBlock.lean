import R5ZCrownThinStop

/-! `primitive` 在全部相对许可单块上的精确图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open Letter
variable {s t r v w : Expr} {a : List ℕ}

theorem head_loop (h : R5Z.Thin.Head s) (k : Relative s) : Loop s (normal s) := by
  obtain ⟨_,g,_⟩ := loop_exists h k
  rwa [(normal_iff _ _).mpr (loop_sound h k g)]

theorem three_loop (h : R5Z.Thin.Head v) (k : Relative v) (b : R5Z.Thin.Block w)
    (m : Relative w) (y : w.val = v.val ++ 3 :: a) : Loop w (normal w) := by
  have e := after_three h.block.toThin k b m y
  have tail := R5Z.Thin.shape_cases (.inr h.block.toThin)
  rcases h with d|u
  · rw [d] at y
    have n : normal v = v := by
      have g : v = (OmegaY.PTO.root 0).val := Subtype.ext d
      exact (OmegaY.Normalization.fixed v).mpr (g.symm ▸ (OmegaY.PTO.root 0).property)
    apply small_first y (by decide)
    apply Subtype.ext;rw [e,n,d,y];rfl
  rcases exit_total u k with ⟨l,z⟩|⟨s,x,g⟩|⟨s,t,x,l,g,z⟩|⟨s,t,x,p,g⟩
  · have n := (crown_four_iff u k).mpr (by rw [z];rfl)
    rw [z] at y
    apply small_first (a:=l ++ 3 :: a) (i:=4) y le_rfl
    apply Subtype.ext;rw [e,n,z,y];rfl
  · apply small_later g y (by decide)
    rw [e]
    by_cases d : AboveB v (x+1)
    · have f := trim g.source.high (d:=[]) (.inl rfl)
      rw [List.append_nil] at f
      rw [(g.finish k).1 d,f]
    rw [(g.finish k).2 d,trim g.source.high tail]
  · rw [z,List.append_assoc,List.cons_append] at y
    apply small_later g y le_rfl
    rw [e,g.stop_four u k ⟨_,z⟩,trim g.source.high tail]
  obtain ⟨r,_,f,j,_⟩ := g.corrected
  apply low_later g y
  rw [e,g.finish u k,← f]
  split
  · rw [trim j.high (d:=[]) (.inl rfl)]
  rw [trim j.high tail]

theorem block_loop (b : R5Z.Thin.Block w) (m : Relative w) : Loop w (normal w) := by
  obtain ⟨s,u,_,_,h,z,w',_⟩ := R5Z.Thin.split_three b
  have k := ((R5Z.Thin.block_relative h z w').mp m).1
  rcases z with d|d
  · have e : w = s := Subtype.ext (by rw [w',R5Z.Thin.join,d];simp)
    rw [e];exact head_loop h k
  obtain ⟨l,f⟩ := d.start
  exact three_loop h k b m (a:=l.map (· + 1)) (by rw [w',R5Z.Thin.join,f];rfl)

theorem block_iff (b : R5Z.Thin.Block w) (m : Relative w) :
    Loop w r ↔ r = normal w :=
  ⟨fun g => g.unique (block_loop b m),fun e => e.symm ▸ block_loop b m⟩

end R5Z.CrownThin
