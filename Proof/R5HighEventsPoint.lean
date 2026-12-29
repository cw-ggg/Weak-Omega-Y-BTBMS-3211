import R5HighEventsData

/-! 可变记录与可变事件上的停止测试给游标的有界图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5HighEvents.Tariff
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj)
open R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} (L : Tariff G)

theorem unique {e : G.E} {x : Obj B} {i : Num B.V} (h : L.First e x i) : L.point e x = i := by
  letI := numOrder B.H
  have a : ∃ j, L.First e x j := ⟨_,h⟩
  rw [point,dif_pos a]
  exact le_antisymm (le_of_not_gt fun l => a.choose_spec.2 _ l h.1)
    (le_of_not_gt fun l => h.2 _ l a.choose_spec.1)

theorem calculate (D : G.Detectable)
    (p : Def B.V (up (up {D.events.code} old) nat) (fun y => L.Stops y.1.1 y.1.2 y.2)) :
    Calc B.H (up {D.events.code} old) (fun y => L.point y.1 y.2) := by
  letI := numOrder B.H
  let Γ := up {D.events.code} (old (V:=B.V))
  let Δ := up Γ (nat (V:=B.V))
  have lt : Def B.V (up Δ nat) (fun y => y.2 < y.1.2) :=
    Def.mem (Term.snd _ _) ((Term.snd _ _).fst _)
  have q : Def B.V (up Δ nat) (fun y => L.Stops y.1.1.1 y.1.1.2 y.2) := by
    apply p.comp (fun y : ((G.E × Obj B) × Num B.V) × Num B.V => (y.1.1,y.2))
    rintro _ (rfl|⟨t,rfl⟩)
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst _).fst _
  refine (p.and ((lt.imp q.neg).all (numbers B.H))).congr ?_
  rintro ⟨⟨u,x⟩,i⟩
  change L.First u x i ↔ L.point u x = i
  refine ⟨L.unique,?_⟩
  rintro rfl
  have d : Def B.V {nat} (L.Stops u x) := by
    apply p.comp (fun j => ((u,x),j))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨t,h⟩,rfl⟩⟩,rfl⟩)
    · exact .inl rfl
    · exact Term.const x.val
    obtain rfl : t = D.events.code := h
    exact Term.const (D.events.code u)
  obtain ⟨j,h⟩ : ∃ j, L.First u x j := leastNum B.H d ⟨L.len x,fun t => lt_irrefl _ t.1⟩
  rw [L.unique h]
  exact h

end
end R5HighEvents.Tariff
