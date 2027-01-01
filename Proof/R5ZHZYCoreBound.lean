import R5ZHZYCoreRun
import OneYTruth.BareGap.Cut
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef PacketTower
open OneY.PairPTO.ACA Second Bare.Endpoint
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {c g z i N : U} {L : U → U}

/-- 锚点之后的每一层都容纳其下的全部外层序数。 -/
theorem indices (H : HeadData V) (F : Family V c g z L) (head : L H.height = H.carrier) :
    ∀ i, Levels.Through V c i → Mem V H.height i → Below V i (L i) := by
  refine F.process H (Q:=fun i a => Mem V H.height i → Below V i a)
    ((Def.mem (Term.const _) (ident.fst id)).imp (sub (ident.fst id) (Term.snd _ _))) ?_
  intro i mi ih hi j mj
  have o := mi.ord F.run.1
  rcases PacketTower.compare H (PairLex.member_ord o mj) H.height_ord with l|rfl|l
  · have old := (H.old _).mp ((H.ordinals _).mp l).1
    rw [← head] at old
    exact F.nested H _ _ hi mi _ old
  · exact at_height H F head mi hi
  by_cases p : Mem V j (L j)
  · exact F.nested H _ _ mj mi _ p
  obtain ⟨k,m,b⟩ := PacketTower.succ H o mj
  have s := next_level F H (mi.trans F.run.1 m) b
  obtain ⟨t,h,a⟩ := trace_exists s (s.level H (ih j mj l _ l))
  obtain rfl := a.born H s.tr (PairLex.member_ord o mj) (ih j mj l) p
  rcases m with r|rfl
  · exact F.nested H _ _ r mi _ h
  exact h

def Room (V : ℕ → U → U → Prop) (c z : U) :=
  ∀ i, Mem V i c → ∀ x : Old V, ∃ w, Mem V w z ∧ Graph.Pair V w i x.val

theorem room (H : HeadData V) (history : Bare.Strict V c g z)
    (anc : Bare.Anchor V H.height H.carrier c g z) (prod : Index.Times V H.height N c) :
    Room V c z := by
  rcases anc with ⟨rfl,rfl⟩|⟨u,v,row⟩
  · intro i mi x
    let y : Old V := ⟨i,((H.ordinals _).mp mi).1⟩
    obtain ⟨p,a⟩ := Image.pair H.model y x
    exact ⟨_,(H.old _).mp p.property,(Image.pair_part H _ _ _).mp a⟩
  have lim : Limit V c := prod_open prod (Bare.height_open H)
  have hi := history.pre row
  intro i mi x
  obtain ⟨j,mj,ij,hj⟩ : ∃ j, Mem V j c ∧ Mem V i j ∧ Mem V H.height j := by
    by_cases a : Mem V i H.height
    · obtain ⟨j,h,m⟩ := lim _ hi
      exact ⟨j,m,history.1.2 _ m _ h _ a,h⟩
    obtain ⟨j,h,m⟩ := lim _ mi
    refine ⟨j,m,h,?_⟩
    by_cases b : Mem V H.height i
    · exact history.1.2 _ m _ h _ b
    exact (compareIn H history.1 mi hi a b) ▸ h
  obtain ⟨t,mt,p⟩ := lim.succ H history.1 mj
  obtain ⟨k,mk,q⟩ := lim.succ H history.1 mt
  obtain ⟨f,w,sl,r,sub⟩ := history.cut H mk
  obtain ⟨L,F⟩ := family H r
  have jk := r.1.1 _ q.1 _ p.1
  have hk := r.1.1 _ jk _ hj
  have head := (F.unique ((sl.same (.inl hk) _ _ _).mp row)).symm
  have m := indices H F head j (.inl jk) hj i ij
  have a := (H.old _).mp x.property
  rw [← head] at a
  have b := F.nested H _ _ hj (.inl jk) _ a
  obtain ⟨y,h,e⟩ := (next_level F H (.inl q.1) p).pair (next_level F H (.inr rfl) q) m b
  obtain ⟨_,_,d⟩ := r.2.2.2.2
  rw [F.unique d] at sub
  exact ⟨y,sub _ h,e⟩
end R5ZHZYCore
