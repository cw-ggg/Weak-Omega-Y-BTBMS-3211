import R5ZTipDescentJoint
import R5ZLiftJointY
import R5ZLiftJointBT
import R5ZSiteSweepTree
import R5ZStableBTSelf

namespace R5ZTipDescent
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF R5ZTipDepth
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open Named (Books)
set_option maxHeartbeats 2300000
variable {X Z : Type} [LinearOrder X] {F : Face X} {A : LiftRun X} {D : LiftRun Z}
  {P : Machine X Z} {b : Books X X} {w : List X} {x c : X}

/-- 本侧许可实头严格小于一个稳定实头时，整个升层词的首根仍严格在界内。 -/
def Keeps (A : LiftRun X) (F : Face X) := ∀ {c x}, F.Fin c → A.stable c = true →
  F.Fin x → x < c → ∀ {b w}, A.raise x = some (b,w) → ∀ h ∈ R5ZTipDepth.top A w, h < c

theorem weak : Keeps yRun yFace := by
  intro c x v t r l b w e
  obtain ⟨u,j,d,p,q,_⟩ := R5ZRaiseSelfY.stable_run v.1 t
  have eq : R5ZRaisedY.book c = plain yFace c := congrArg₂ Named.Books.mk u j
  rw [eq] at q
  have g := (R5ZLiftJointY.imageOrder.compare _ _ r.1 v.1 _ _ _ _ e q).mp l
  have a : Side yRun yFace Y R5ZYFirst.Native :=
    ⟨rfl,rfl,Heads.weak_model,Site.weak_source,Site.weak_support,Site.weak_graft⟩
  exact joint a wellY R5ZLiftJointY.renameTree (fun _ => List.not_lt_nil _)
    (fun _ h => ⟨R5ZYFirst.native_iff.mpr h.1,R5ZSiteSweep.rootY h⟩)
    (R5ZCoverY.of_raise r.1 e).1 (fun _ m => r.2 _ ((usesY r.1 e _).mpr (.inl m))) v p g

theorem ordinary : Keeps bRun bFace := by
  intro c x v t r l b w e
  have st := R5ZStableBT.stable_iff.mp t
  obtain ⟨d,m,h,_⟩ := R5ZStableBT.stable_run v.1 st
  obtain ⟨j,u⟩ := R5ZStableBT.books v.1.1 st.2.2.2
  have i : bFace.q.support c = R5ZBTZone.atoms c := R5ZZoneBTRun.support_exact c
  have p : bFace.dense c = some d := by
    rw [Face.dense,shrink,i];exact (R5ZRenameBT.lowered v.1.1 m).run
  have q : bRun.raise c = some (plain bFace c,[d]) :=
    (R5ZCoverBT.raise_iff.mpr ⟨congrArg₂ Named.Books.mk u (j.trans i.symm),h⟩).2
  have g := (R5ZLiftJointBT.imageOrder.compare _ _ r.1 v.1 _ _ _ _ e q).mp l
  have a : Side bRun bFace B R5ZSupportBT.Supplied :=
    ⟨rfl,rfl,Heads.ordinary_model,Site.ordinary_source,Site.ordinary_support,Site.ordinary_graft⟩
  exact joint a wellB R5ZLiftJointBT.renameTree (fun _ => BTBMS.Closure.not_lt_empty_E5 _)
    (fun _ z => ⟨z.1,R5ZSiteSweep.rootB z⟩) (R5ZCoverBT.cover_of_raise r.1 e)
    (fun _ k => r.2 _ ((usesB r.1 e _).mpr (.inl k))) v p g

/-- 对任意实际升层调用，包括旧表以外各个未改名的高头。 -/
theorem all_calls (k : Keeps A F) (o : Crown A F.Fin) (v : F.Fin c) (t : A.stable c = true)
    (r : F.Fin x) (l : x < c) (e : A.raise x = some (b,w)) :
    ∀ h, A.Calls b w h → h < c := (o.roots r e l).mpr (k v t r l e)

/-- 仅就本次稳定体要求入口条件，与其它稳定头的读端口无关。 -/
def Entry (F : Face X) (P : Machine X Z) (c : X) := ∀ z ∈ inner P c, F.Fin z ∧ z < c

def Initial (A : LiftRun X) (F : Face X) (P : Machine X Z) :=
  ∀ c, F.Fin c → A.stable c = true → Entry F P c

variable (k : Keeps A F) (o : Crown A F.Fin) (q : Lift A D F.Fin)
include k o q

theorem inner_step (v : F.Fin c) (t : A.stable c = true) (r : F.Fin x) (l : x < c)
    (s : A.stable x = false) {y : X} (m : y ∈ children A P x) : F.Fin y ∧ y < c := by
  obtain ⟨b,w,e⟩ := q.drop.raise x r s
  rw [raised s e] at m
  have call := (q.mem r s e y).mp m
  exact ⟨(q.drop.drop _ r s _ _ e _ call).1,all_calls k o v t r l e _ call⟩

theorem inside (v : F.Fin c) (t : A.stable c = true) (i : Entry F P c) (j : Inside A P c x) :
    F.Fin x ∧ x < c := by
  induction j with
  | start m => exact i _ m
  | next _ s m ih => exact inner_step k o q v t ih.1 ih.2 s m

theorem local_iff : Local A P F.Fin ↔ Initial A F P := by
  refine ⟨fun d => d.initial,fun i => ⟨i,?_⟩⟩
  intro c v t x j l _ b w e
  exact k v t (inside k o q v t (i _ v t) j).1 l e

theorem returned (v : F.Fin c) (t : A.stable c = true) (i : Entry F P c)
    (m : x ∈ returns A P c) : F.Fin x ∧ A.stable x = true ∧ x < c := by
  obtain ⟨z,j,h⟩ := List.mem_flatMap.mp m
  have start := i _ j
  unfold frontier at h
  generalize A.budget z + 1 = n at h
  clear j
  induction n generalizing z with
  | zero => contradiction
  | succ n ih =>
    change x ∈ (if A.stable z then [z] else (children A P z).flatMap (seek A P n)) at h
    split at h
    · next s => obtain rfl := List.mem_singleton.mp h; exact ⟨start.1,s,start.2⟩
    next s =>
      obtain ⟨u,p,g⟩ := List.mem_flatMap.mp h
      exact ih _ (inner_step k o q v t start.1 start.2 (Bool.eq_false_iff.mpr s) p) g

theorem descent {N : Names X} (a : F.Model N) (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (v : F.Fin c) (t : A.stable c = true) (i : Entry F P c) (m : x ∈ returns A P c) :
    ∃ u, F.dense x = some u ∧ F.Fin u ∧ u ≤ x ∧ x < c := by
  obtain ⟨r,_,l⟩ := returned k o q v t i m
  obtain ⟨u,e,p,g⟩ := dense a wf r
  exact ⟨_,e,p,g,l⟩

omit k o q in
theorem solvedY {p : Port Word} {s : Port Forest} (i : Initial yRun yFace (forward p s)) :
    Solved yRun bRun (forward p s) yFace.Fin := solveY ((local_iff weak crownY liftY).mpr i)

omit k o q in
theorem solvedB {p : Port Word} {s : Port Forest} (i : Initial bRun bFace (backward s p)) :
    Solved bRun yRun (backward s p) bFace.Fin := solveB ((local_iff ordinary crownB liftB).mpr i)
end R5ZTipDescent
