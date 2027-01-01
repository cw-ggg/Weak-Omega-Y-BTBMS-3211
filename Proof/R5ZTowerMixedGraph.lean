import R5ZTowerMixedLift
/-! 只限制输入端。反向在任意原始表上的结论另外使用原生检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open R5Translator (EqualRank)
open R5ZSupportBT (Native)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5Z.Roots (raw)

variable {f f' : Forward} {g g' : Backward} {x z : Word} {y d : Forest}
    {U U' : Word → Prop} {V V' : Forest → Prop}

theorem compare (p : EqualRank x y) (q : EqualRank z d) : x < z ↔ y < d := by
  obtain ⟨s,t,rfl,rfl,i⟩ := p
  obtain ⟨a,b,rfl,rfl,j⟩ := q
  rw [← R5Global.less s a,← R5TriProbe.compare t b,i,j]

namespace Exact
variable (e : Exact f g U V)
include e

theorem graphY (u : U x) (y : Forest) : f x = some y ↔ EqualRank x y := by
  constructor
  · intro h
    obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp (e.valid h)
    obtain ⟨t,p,_⟩ := e.fromWord s u
    rw [Option.some.inj (h.symm.trans (e.check p.1))];exact p.2
  intro h
  obtain ⟨s,t,rfl,rfl,k⟩ := h
  obtain ⟨w,p,_⟩ := e.fromWord s u
  rw [(EqualRank.identify ⟨s,t,rfl,rfl,k⟩ p.2).mp rfl];exact e.check p.1

theorem reverseY (u : U x) (y : Forest) : g y = some x ↔ EqualRank x y := by
  refine ⟨fun h => (e.graphY u y).mp (e.check h),fun h => ?_⟩
  obtain ⟨s,t,rfl,rfl,k⟩ := h
  obtain ⟨w,p,_⟩ := e.fromWord s u
  rw [(EqualRank.identify ⟨s,t,rfl,rfl,k⟩ p.2).mp rfl];exact p.1

theorem graphB (v : V y) (n : Native y) (x : Word) : g y = some x ↔ EqualRank x y := by
  obtain ⟨t,rfl⟩ := n
  obtain ⟨s,p,_⟩ := e.fromForest t v
  rw [p.1,Option.some.injEq]
  exact ⟨fun i => i ▸ p.2,fun a => (p.2.identify a).mpr rfl⟩

theorem rawB (guard : ∀ {y x}, g y = some x → Native y) (v : V y) (x : Word) :
    g y = some x ↔ EqualRank x y := by
  refine ⟨fun h => (e.graphB v (guard h) x).mp h,fun h => ?_⟩
  obtain ⟨s,t,rfl,rfl,k⟩ := h
  exact (e.graphB v ⟨t,rfl⟩ _).mpr ⟨s,t,rfl,rfl,k⟩

theorem ordered (e' : Exact f' g' U' V') (u : U x) (w : U' z)
    (i : f x = some y) (j : f' z = some d) : x < z ↔ y < d :=
  compare ((e.graphY u y).mp i) ((e'.graphY w d).mp j)

theorem orderedB (e' : Exact f' g' U' V') (v : V y) (w : V' d) (n : Native y) (m : Native d)
    (i : g y = some x) (j : g' d = some z) : y < d ↔ x < z :=
  (compare ((e.graphB v n x).mp i) ((e'.graphB w m z).mp j)).symm

theorem domainY (u : U x) : (∃ y, f x = some y) ↔ Weak.valid x = true := by
  refine ⟨fun ⟨_,h⟩ => e.valid h,fun v => ?_⟩
  obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp v
  obtain ⟨t,p,_⟩ := e.fromWord s u
  exact ⟨_,e.check p.1⟩

theorem domainB (guard : ∀ {y x}, g y = some x → Native y) (v : V y) :
    (∃ x, g y = some x) ↔ Native y := by
  refine ⟨fun ⟨_,h⟩ => guard h,?_⟩
  rintro ⟨t,rfl⟩
  obtain ⟨s,p,_⟩ := e.fromForest t v
  exact ⟨_,p.1⟩
end Exact
end R5ZTowerMixed
