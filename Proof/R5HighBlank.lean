import R5HighLevelsRecord

/-! 只检验物理首列至给定位置的全部空格。读取不依赖时刻、行表或实选性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
namespace R5HighBlank
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighLevels
open R5HighUp (Entry Fees)
open R5WInternal R5WPool R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons

section
variable {X : Ty} {v : Layout X} {x : Fn X U} {i j : Fn X N}

theorem bare (p : At v x) (q : IsN v i) :
    Read v (fun m t => R5WFreeze.bareSlot m.R m.B.H (x m t) (i m t)) := by
  refine (addr p).bind (p:=fun m t z => i m t < len m.R (head m.R z) ∧
    m.R.right (R5WInternal.get m.R (head m.R z) (i m t)) = m.R.zero) ?_
  have z := loc_pr.comp Raw.PR.id.left
  have y := get_pr z.left.left z.right
  have h := test ((Raw.PR.id.right.lt (len_pr y)).and ((get_pr y Raw.PR.id.right).right.eq Raw.PR.zero))
    (snd v nat) (At.fst q nat)
  exact h.congr fun m _ => by simp only [m.R.left_pair,m.R.right_pair]

theorem before (p : At v x) (q : IsN v j) :
    Read v (fun m t => j m t < R5WFreeze.clear m.R m.e.X.names (x m t)) := by
  have h := (natLt (At.fst q nat) (snd v nat)).neg.imp (bare (p.fst nat) (snd v nat))
  refine (Read.allN (p:=fun m t k => ¬ j m t < k → R5WFreeze.bareSlot m.R m.B.H (x m t) k) h).congr ?_
  intro m t
  have a := (R5WFreeze.stop_at m.R m.e.X.names (x m t)).choose_spec
  exact ⟨fun u => by_contra fun l => a.1 (u _ l),fun l k w => a.2 k ((le_of_not_gt w).trans_lt l)⟩
end

abbrev Args : Ty := fun m => N m × U m × Env m.B

def layout : Layout Args := fun m t => num m.B t.1 ::: t.2.1 ::: t.2.2

theorem lookup : Read layout (fun m t => t.1 < R5WFreeze.clear m.R m.e.X.names t.2.1) :=
  before ⟨1,fun _ _ => rfl⟩ ⟨0,fun _ _ => rfl⟩

def blank (K : ℕ) : Code K 1 := (lookup K 1).choose

variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} (f : Fees (B:=B) e)

/-- 直接用于构造段秩之前的物理价格表。 -/
theorem physicalClear (e : Entry B.H K n z) {C : Type} [LinearOrder C]
    (trim : R5WPrices.Trim e.order (R5WPrices.pureZero e.sound e.X.names) C) :
    R5HighEvents.Book.Clear (R5HighPrice.physicalTable e.sound e.complete e.X.names trim K n) :=
  fun _ _ h => R5HighPrice.blank_iff e.sound e.complete e.X.names e.check trim h

theorem clear : R5HighEvents.Book.Clear f.tar := R5HighSend.clearRule f.len e.check e.complete

theorem blank_eval {J : Oracle K 1 B} {v : Env B} (x : Obj B) (j : Num B.V) :
    (blank K).eval J (num B j ::: x ::: v) ↔ j < R5WFreeze.clear e.R f.tar.names x :=
  (lookup K 1).choose_spec ⟨B,K,n,z,e⟩ J (j,x,v)

/-- 越界时读式为假。物理行内与实际 trim 所定的表格谓词等价。 -/
theorem tariff_eval {J : Oracle K 1 B} {v : Env B} (x : Obj B) (j : Num B.V) :
    (blank K).eval J (num B j ::: x ::: v) ↔ j < f.tar.len x ∧ f.tar.blank x j := by
  rw [blank_eval f]
  have bound (h : j < R5WFreeze.clear e.R f.tar.names x) : j < f.tar.len x := by
    rw [f.len]
    exact ((R5WFreeze.stop_at e.R f.tar.names x).choose_spec.2 j h).1
  exact ⟨fun h => ⟨bound h,(clear f x j (bound h)).mpr h⟩,fun h => (clear f x j h.1).mp h.2⟩

theorem low (t : Time K B) (x : Obj B) (j : Num B.V) :
    (blank K).eval (R5HighRoot.Syntax.empty K B) (num B j ::: x ::: R5HighBody.base t z) ↔
      j < R5WFreeze.clear e.R f.tar.names x := blank_eval f x j

end
end R5HighBlank
