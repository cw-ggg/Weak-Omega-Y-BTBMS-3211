import R5ZHistGrowthMain
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 同一早额在两根上同时扫描。允许已读过任意多列和内层。 -/
structure Sync (w d : ℕ) (g j : Port) (m v : Scope) : Prop where
  base : w ≤ g.x
  pos : j.x = g.x+d
  same : j.s = g.s
  early : Early w g.s
  left : m.good g.x
  right : v.good j.x
  index : v.z = m.z+d
  active : ∀ p, v.live (shiftVal w d p) = m.live p

theorem rootSync (base : w ≤ g.x) (pos : j.x = g.x+d) (same : j.s = g.s) (early : Early w g.s) :
    Sync w d g j g.start j.start := by
  refine ⟨base,pos,same,early,g.first,j.first,?_,?_⟩
  · simp only [Port.start,pos];omega
  intro p
  have u : j.x = shiftVal w d g.x := by rw [pos,shiftVal,if_pos base]
  apply Bool.eq_iff_iff.mpr
  simp only [Port.start,u,beq_iff_eq,(ker_shiftVal_strictMono w d).injective.eq_iff]

namespace Sync
variable (h : Sync w d g j m v)
include h

theorem deeper : Sync w d g j m.inner v.inner :=
  ⟨h.base,h.pos,h.same,h.early,Scope.deeper h.left,Scope.deeper h.right,
    by simp only [Scope.inner,h.index];omega,h.active⟩

theorem baseZ : w ≤ m.z := h.base.trans h.left.1.le

theorem prices (c : Column) : priceRow v.z (move w d c) = moved w d (priceRow m.z c) := by
  rw [h.index];exact moved_inner d h.baseZ c

theorem upper : j.upper = kappa w d 1 g.upper := by
  have f := (List.append_singleton_inj.mp h.same).2
  obtain ⟨Y,t⟩ := h.early g.upper (by simp [Port.s])
  rw [f,t,kappa_fix w d 1 w le_rfl]

theorem lower : j.lo = kappa w d 1 g.lo := by
  have e : j.x = shiftVal w d g.x := by rw [shiftVal,if_pos h.base,h.pos]
  simp only [Port.lo,floorLast,e,h.upper,moved_positive,moved_degree]
  split <;> simp [moved_floor]

theorem mounted : mount v.z j.lo = shift w d (mount m.z g.lo) := by
  apply relKey_injective v.z
  rw [j.real_lo h.right.1,h.index]
  have r := relKey_shift w d 1 m.z h.baseZ (mount m.z g.lo)
  rw [one_mul,g.real_lo h.left.1] at r
  exact h.lower.trans r.symm

theorem keysEq : j.s = fees w d g.s := h.same.trans (early_fixed _ le_rfl h.early).symm

theorem firesEq (c : Column) : fires j v (tokens (move w d c)) = fires g m (tokens c) := by
  have test (i : ℕ) : j.s < due (priceRow v.z (move w d c)) i ↔ g.s < due (priceRow m.z c) i := by
    rw [h.prices,moved_due,h.keysEq,fees_lt]
  have u (a : Column) : Protect.unpack (tokens a) = a := by simp [Protect.unpack,tokens,Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  rw [fires_iff,fires_iff,u,u]
  constructor
  · rintro ⟨i,b,k,t,r⟩
    simp only [tokens,move,mapCol_eq_map,List.getElem?_map] at k
    obtain ⟨b,f,rfl⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp f
    exact ⟨i,toLex a,by rw [tokens,List.getElem?_map,l];rfl,(h.active a.1).symm.trans t,(test _).mp r⟩
  rintro ⟨i,b,k,t,r⟩
  rw [tokens,List.getElem?_map] at k
  obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp k
  exact ⟨i,toLex (shiftVal w d a.1,shift w d a.2),by rw [tokens,move,mapCol_eq_map,List.getElem?_map,List.getElem?_map,l];rfl,(h.active a.1).trans t,(test _).mpr r⟩

theorem after (c : Column) : Sync w d g j (advance g m (tokens c)) (advance j v (tokens (move w d c))) := by
  refine ⟨h.base,h.pos,h.same,h.early,advance_good h.left _,advance_good h.right _,
    by simp only [advance,h.index];omega,?_⟩
  intro p
  have eq : v.z = shiftVal w d m.z := by rw [h.index,shiftVal,if_pos h.baseZ]
  simp only [advance,eq,(ker_shiftVal_strictMono w d).injective.eq_iff,h.firesEq,h.active]
end Sync
end R5Z.HistPrefix
