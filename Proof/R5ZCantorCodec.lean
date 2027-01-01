import R5ZCantorGuard
/-! Temporary names are materialized as genuine native values, one per whole weak zone.
    The suffix-only test is used only after constructing an indexed name. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Cantor
open R5Z.Cantor.Small (Label score limit)
open Ordinal hiding zero
open scoped Ordinal
open Weak (Word)
open BTBMS (Forest)

structure Codec (α : Type) where
  read : α → Sized α
  write : Sized α → α
  tag : ℕ → α
  index : α → Option ℕ

namespace Codec
variable {α : Type} {C : Codec α} {N : Names α} {a : Sized α} {t u : Label}

def words : Codec Word := ⟨Direct.cnf,Direct.expand,Small.weak,Small.finiteIndex⟩
def forests : Codec Forest := ⟨BT.cnf,BT.expand,R5ZFan.finite,R5ZFan.finiteIndex⟩

def labels (C : Codec α) (x : α) := changeNames C.index (C.read x)
def build (C : Codec α) (t : Label) := (changeNames (some ∘ C.tag) t).map C.write

def Encoded (C : Codec α) (x : α) (t : Label) : Prop :=
  Across (fun i y => y = C.tag i) t.term (C.read x).term

structure Correct (C : Codec α) (N : Names α) : Prop where
  read : ∀ x : N.point, Normal N.score (C.read (N.raw x)).term ∧
    val N.score (C.read (N.raw x)).term = N.rank x
  write : ∀ a : Sized α, Normal N.score a.term →
    ∃ x : N.point, C.write a = N.raw x ∧ N.rank x = val N.score a.term
  tag : ∀ i, N.score (C.tag i) = score i
  index : ∀ i, C.index (C.tag i) = some i

theorem words_ok : words.Correct Y :=
  ⟨Direct.read,Direct.write,Small.scoreY,Small.actual⟩

theorem forests_ok : forests.Correct B :=
  ⟨BT.read,BT.output,Small.scoreB,R5ZFan.finite_read⟩

namespace Correct
variable (p : C.Correct N)
include p

theorem fixed_write (h : Normal N.score a.term) : (C.read (C.write a)).term = a.term := by
  obtain ⟨x,e,k⟩ := p.write a h
  rw [e]
  exact Normal.unique N.identify (p.read x).1 h ((p.read x).2.trans k)

theorem fixed_read (x : N.point) : C.write (C.read (N.raw x)) = N.raw x := by
  obtain ⟨y,e,k⟩ := p.write _ (p.read x).1
  rwa [N.unique (k.trans (p.read x).2)] at e

theorem realize (h : Normal score t.term) :
    ∃ x : N.point, C.build t = some (N.raw x) ∧ N.rank x = val score t.term ∧
      C.Encoded (N.raw x) t := by
  obtain ⟨a,g⟩ := (accepts (s:=t) (f:=some ∘ C.tag)).mpr (fun _ _ => ⟨_,rfl⟩)
  have q : ∀ i y, (some ∘ C.tag) i = some y → score i = N.score y :=
    fun i _ e => (p.tag i).symm.trans (congrArg N.score (Option.some.inj e))
  have w : run (some ∘ C.tag) t.budget t.term = some a.term := change_iff.mp ⟨_,g,rfl⟩
  have n := normal q w h
  obtain ⟨x,e,k⟩ := p.write _ n
  refine ⟨x,Option.map_eq_some_iff.mpr ⟨_,g,e⟩,k.trans (evaluation q w).1.symm,?_⟩
  rw [Encoded,← e,p.fixed_write n]
  exact (Across.change g).sub fun _ _ e => (Option.some.inj e).symm

theorem decoded {x : α} (k : C.Encoded x t) :
    ∃ u, C.labels x = some u ∧ u.term = t.term :=
  change_iff.mpr (k.reverse.execute (by rintro _ _ h;rw [h,p.index]) (C.read x).bound)

theorem exact {x : α} (k : C.Encoded x t) (y : α) : y ∈ leaves (C.read x).term ↔
    ∃ i ∈ leaves t.term, y = C.tag i ∧ C.index y = some i := by
  constructor
  · intro m
    obtain ⟨i,b,e⟩ := k.reverse.each m
    exact ⟨i,b,e,by rw [e,p.index]⟩
  rintro ⟨i,m,rfl,_⟩
  obtain ⟨z,v,e⟩ := k.each m
  rwa [← e]

theorem tag_inj : Function.Injective C.tag := fun i j e =>
  Small.increase.injective ((p.tag i).symm.trans ((congrArg N.score e).trans (p.tag j)))

end Correct
end Codec
end R5Z.Cantor
