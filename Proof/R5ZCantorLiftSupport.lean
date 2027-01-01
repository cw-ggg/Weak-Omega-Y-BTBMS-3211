import R5ZCantorLiftInputs
/-! A strict directory is reconstructed from its elements. This works even
    when different high heads use the same names or leave index gaps. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open Named (Books)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} {F : Face α} {G : Face β} {N : Names α} {M : Names β}
variable {x : α} {y : β} {b : Books α α} {c : Books β β} {f : α → Option β}

def Tracks (F : Face α) (G : Face β) (x : α) (y : β) :=
  (F.q.support x).mapM (F.c.moveSmall G.c) = some (G.q.support y)

theorem tag_member {C : Codec α} {D : Codec β} {s : List α} {t : List β}
    (a : C.Correct N) (l : D.Correct M) (u : Tagged C s)
    (e : s.mapM (C.moveSmall D) = some t) (i : ℕ) : C.tag i ∈ s ↔ D.tag i ∈ t := by
  have d := R5ZTipTails.move_indices a l u e
  rw [← R5ZTipTails.index_mem a u,← R5ZTipTails.index_mem l d.1,d.2.2.1]

theorem Uses.tracks [LinearOrder α] [LinearOrder β]
    (a : F.Model N) (l : G.Model M) (v : F.Fin x) (r : G.real y)
    (s : Uses F x b) (t : Uses G y c)
    (o : b.old.mapM (F.c.moveSmall G.c) = some c.old) (p : b.high.mapM f = some c.high)
    (k : ∀ h ∈ b.high, ∀ j, f h = some j → Tracks F G h j) :
    G.Fin y ∧ Tracks F G x y := by
  have u : Tagged F.c b.old := fun _ m => v.2 _ ((s _).mpr (.inl m))
  have w : ∀ h ∈ b.high, Tagged F.c (F.q.support h) :=
    fun h m _ i => v.2 _ ((s _).mpr (.inr ⟨h,m,i⟩))
  have yfin : Tagged G.c (G.q.support y) := by
    intro z m
    rcases (t _).mp m with n|⟨j,n,d⟩
    · exact (R5ZTipTails.move_indices a.ready.toCorrect l.ready.toCorrect u o).1 _ n
    obtain ⟨h,i,g⟩ := Table.memberRight (Table.map_iff.mp p) n
    exact (R5ZTipTails.move_indices a.ready.toCorrect l.ready.toCorrect (w _ i) (k _ i _ g)).1 _ d
  refine ⟨⟨r,yfin⟩,(R5ZTipTails.move_iff a.ready l.ready v.2 yfin
    (a.law.valid _ v.1).order (l.law.valid _ r).order).mpr ?_⟩
  intro i
  rw [s,t,tag_member a.ready.toCorrect l.ready.toCorrect u o]
  apply or_congr_right
  constructor
  · rintro ⟨h,m,g⟩
    obtain ⟨j,n,e⟩ := Table.memberLeft (Table.map_iff.mp p) m
    exact ⟨_,n,(tag_member a.ready.toCorrect l.ready.toCorrect (w _ m) (k _ m _ e) i).mp g⟩
  rintro ⟨j,n,g⟩
  obtain ⟨h,m,e⟩ := Table.memberRight (Table.map_iff.mp p) n
  exact ⟨_,m,(tag_member a.ready.toCorrect l.ready.toCorrect (w _ m) (k _ m _ e) i).mpr g⟩

theorem Tracks.back {A : Face α} {D : Face β} [LinearOrder α] [LinearOrder β]
    (a : A.Model N) (l : D.Model M) (v : A.Fin x) (k : Tracks A D x y) :
    Tracks D A y x ∧ (A.q.support x).filterMap A.c.index = (D.q.support y).filterMap D.c.index ∧
    A.c.width (A.q.support x) = D.c.width (D.q.support y) :=
  (R5ZTipTails.move_indices a.ready.toCorrect l.ready.toCorrect v.2 k).2
end R5Z.Cantor.Queries.LiftRun
