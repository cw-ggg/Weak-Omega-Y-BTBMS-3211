import R5ZFrontBoundNative
import R5ZTipDescentGap

/-! 单看压紧词中的所有 Calls，即使限制到非稳定输入也不足。 -/
namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open Weak (Word)
open R5ZTipDescent (plain)
open R5ZTipDescent.Gap (u uc)
open Named (Books)
set_option maxHeartbeats 2200000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {A : LiftRun X} {S : X → Prop}
  {k d : X}

/-- 复制稳定上层单字。旧名原样保留，没有高叶，结果严格越过原界。 -/
theorem duplicate (a : Rules A F N S) (v : F.Fin k) (s : A.stable k = true)
    (e : F.dense k = some d) (l : d < k) :
    ∃ x, F.Fin x ∧ A.stable x = false ∧ A.raise x = some (plain F k,[d,d]) ∧
      (∀ h, A.Calls (plain F k) [d,d] h → h < k) ∧ k < x := by
  obtain ⟨t,m,j,g⟩ := a.point_info (level_zero.mpr ⟨v,s⟩)
  have eq := Option.some.inj (m.symm.trans e)
  subst d
  have cov := a.cover _ v.1 _ _ j
  have twice : A.Cover N S F.real (plain F k) [t,t] := by
    refine ⟨cov.old,cov.high,cov.real,fun _ i => ?_,by simp,?_⟩
    · simp at i;subst_vars;exact cov.supply _ List.mem_cons_self
    intro z
    simpa using cov.full z
  have lands := (a.image _ _ twice).mpr (fun _ i => False.elim (List.not_mem_nil i))
  obtain ⟨x,r,p⟩ := lands
  have fin : F.Fin x := by
    refine ⟨r,fun z i => v.2 _ ?_⟩
    have b := (a.uses _ r _ _ p z).mp i
    simpa [plain] using b
  refine ⟨x,fin,Bool.eq_false_iff.mpr ?_,p,?_,?_⟩
  · intro st
    obtain ⟨_,_,h,_⟩ := (a.self _ r _ _ p).mp st
    simp at h
  · intro h i
    have eq : h = t := by simpa [Calls,plain,(a.single _ g.fin.1).2,Named.heads] using i
    exact eq.symm ▸ l
  rcases lt_trichotomy k x with b|b|b
  · exact b
  · subst x
    simp [j] at p
  obtain ⟨_,_,left,right,lt⟩ := (a.compare _ _ r v.1 _ _ _ _ p j).mp b
  cases Table.map_iff.mp left with
  | cons m₁ m₂ =>
    cases Table.map_iff.mp right with
    | cons m₃ m₄ =>
      cases m₄
      obtain rfl := Option.some.inj (m₁.symm.trans m₃)
      exact ((List.cons_lt_cons_iff.mp lt).elim (lt_irrefl _) (fun h => List.not_lt_nil _ h.2)).elim

theorem counterexample : yFace.Fin u ∧ yRun.stable u = true ∧
    ∃ x, yFace.Fin x ∧ yRun.stable x = false ∧ yRun.raise x = some (plain yFace u,[uc,uc]) ∧
      (∀ h, yRun.Calls (plain yFace u) [uc,uc] h → h < u) ∧ u < x := by
  have v := R5ZTipDescent.Gap.finite.2
  have s := R5ZTipDescent.Gap.stable.2
  have e := R5ZTipDescent.Gap.order
  exact ⟨v,s,duplicate rulesY v s e.2.1 (e.2.2.1.trans e.2.2.2.1)⟩
end R5ZFrontBound
