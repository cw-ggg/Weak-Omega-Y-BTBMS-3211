import R5ZCantorNativeTables
/-! `moveSmall` from convert.cpp on the full domain of finite-index names. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (Label score limit)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {x : α} {y : β} {t u : Label}

def moveSmall (C : Codec α) (D : Codec β) (x : α) := (C.index x).map D.tag

def changeSmall (C : Codec α) (D : Codec β) (x : α) := C.move D (C.moveSmall D) x

namespace Correct
variable (p : C.Correct N) (q : D.Correct M)
include p

theorem move_tag (D : Codec β) (i : ℕ) : C.moveSmall D (C.tag i) = some (D.tag i) := by
  rw [moveSmall,p.index];rfl

theorem indexed {a : N.point} (h : C.Encoded (N.raw a) t) :
    Normal score t.term ∧ val score t.term = N.rank a := by
  have k : Increasing N.score score (fun z i => z = C.tag i) := by
    constructor
    · exact fun {_ i} _ _ => Small.epsilon i
    · rintro _ _ _ _ rfl rfl
      rw [p.tag,p.tag]
  have v := Across.lawful k h.reverse (p.read a).1
  have e : run (some ∘ C.tag) t.budget t.term = some (C.read (N.raw a)).term :=
    h.execute (by rintro _ _ rfl; rfl) t.bound
  have b : ∀ i z, (some ∘ C.tag) i = some z → score i = N.score z :=
    fun i _ l => (p.tag i).symm.trans (congrArg N.score (Option.some.inj l))
  exact ⟨v,(evaluation b e).1.trans (p.read a).2⟩

theorem integer {a : N.point} (l : N.rank a < limit) :
    ∃ t, C.labels (N.raw a) = some t ∧ C.Encoded (N.raw a) t ∧
      Normal score t.term ∧ val score t.term = N.rank a := by
  have e : ∃ t, C.labels (N.raw a) = some t := by
    apply accepts.mpr
    intro y m
    obtain ⟨i,_,b⟩ := (p.safe a).mp l y m
    exact ⟨i,b⟩
  obtain ⟨t,g⟩ := e
  have k := p.read_tags l g
  exact ⟨_,g,k,p.indexed k⟩

theorem build_tag {a : N.point} (h : C.Encoded (N.raw a) t) :
    C.build t = some (N.raw a) := by
  obtain ⟨v,e⟩ := p.indexed h
  obtain ⟨b,g,k,_⟩ := p.realize v
  rwa [N.unique (k.trans e)] at g

include q

theorem materialize {b : M.point} (h : C.Encoded x t) (k : D.Encoded (M.raw b) t) :
    C.changeSmall D x = some (M.raw b) := by
  apply q.apply_move
  apply (h.reverse.compose k).sub
  rintro _ _ ⟨i,rfl,rfl⟩
  exact p.move_tag D i

theorem change_integer (h : C.Encoded x t) (v : Normal score t.term) :
    C.changeSmall D x = D.build t := by
  obtain ⟨b,g,_,k⟩ := q.realize v
  exact (p.materialize q h k).trans g.symm

theorem change_value {a : N.point} (l : N.rank a < limit) :
    ∃ b : M.point, C.changeSmall D (N.raw a) = some (M.raw b) ∧ M.rank b = N.rank a ∧
      D.changeSmall C (M.raw b) = some (N.raw a) ∧
      ∃ t u, C.labels (N.raw a) = some t ∧ D.labels (M.raw b) = some u ∧ u.term = t.term := by
  obtain ⟨t,e,h,v,s⟩ := p.integer l
  obtain ⟨b,_,k,w⟩ := q.realize v
  obtain ⟨u,g,r⟩ := q.decoded w
  exact ⟨b,p.materialize q h w,k.trans s,q.materialize p w h,t,u,e,g,r⟩

end Correct
end R5Z.Cantor.Codec
