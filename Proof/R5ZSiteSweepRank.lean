import R5ZSiteSweepPlus

/-! 实际双向程序保持段内序号，所有小于首个 ε 数的序号都有唯一实头对。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (yRun bRun toB toY)
open Weak (Word)
open BTBMS (Forest)
open Ordinal hiding zero
open scoped Ordinal
variable {r : Heads.Forward} {s : Heads.Backward} {h : Word} {k : Forest}

noncomputable abbrev iy := index yRun Y
noncomputable abbrev ib := index bRun B

theorem power_map {d : Word} {e : Forest} (v : LY d) (j : FE r d = some e) : power yRun Y d = power bRun B e := by
  obtain ⟨x,u,k⟩ := v
  obtain ⟨y,l,i,_,_⟩ := lineY.src.ready.toCorrect.change_value lineB.src.ready.toCorrect
    (k.trans ((Small.range (Small.epsilon 0)).mp ⟨0,rfl⟩))
  obtain ⟨z,t⟩ := lineB.make y
  obtain rfl := Option.some.inj (j.symm.trans (lineY.send lineB weak_empty (LiftRun.leastY r) u t l))
  rw [Line.exp_eq u,Line.exp_eq t,i]

theorem Stage.index_eq (a : Stage r s h k) : iy h = ib k := by
  obtain ⟨u,e,i⟩ := a.weak.2
  obtain ⟨v,t,m,_⟩ := (lines r s).1.words i
  obtain ⟨y,b,j⟩ := imageB.make lineB.free t
  obtain rfl := Option.some.inj (a.send.symm.trans (imageY.turn lineY.free imageB a.weak b e j m))
  rw [iy,ib,index,index,e,j];change total yRun Y u = total bRun B v
  suffices ∀ w z, OrderedWord LY w → List.mapM (FE r) w = some z → total yRun Y w = total bRun B z from
    this _ _ i m
  intro w
  induction w with
  | nil => intro z _ p;obtain rfl := Option.some.inj p;rfl
  | cons d w ih =>
    intro z q p
    rw [List.mapM_cons] at p
    cases l : FE r d with
    | none => rw [l] at p;contradiction
    | some e =>
      cases f : w.mapM (FE r) with
      | none => rw [l,f] at p;contradiction
      | some u =>
        rw [l,f] at p
        obtain rfl : e::u = z := Option.some.inj p
        change ω ^ power yRun Y d + total yRun Y w = ω ^ power bRun B e + total bRun B u
        rw [power_map (q.1 _ (.head _)) l,ih _ ⟨fun _ j => q.1 _ (.tail _ j),(List.pairwise_cons.mp q.2).2⟩ f]

theorem levels (r : Heads.Forward) (s : Heads.Backward) (o : Ordinal.{0}) :
    o < Small.score 0 ↔ ∃! p : Word × Forest, Stage r s p.1 p.2 ∧ iy p.1 = o ∧ ib p.2 = o := by
  constructor
  · intro l
    obtain ⟨h,v,i⟩ := lineY.onto imageY l
    obtain ⟨k,u,j,w⟩ := (paired r s).1.out h v
    have a : Stage r s h k := ⟨v,u,j,w⟩
    refine ⟨(h,k),⟨a,i,a.index_eq.symm.trans i⟩,?_⟩
    rintro ⟨x,y⟩ ⟨b,p,_⟩
    have z : x = h := congrArg Subtype.val ((lineY.iso imageY).injective
      (show (lineY.iso imageY) ⟨x,b.weak⟩ = (lineY.iso imageY) ⟨h,v⟩ from Subtype.ext (p.trans i.symm)))
    subst x
    exact Prod.ext rfl (Option.some.inj (b.send.symm.trans j))
  rintro ⟨_,⟨b,rfl,_⟩,_⟩;exact Line.bound b.weak
end R5ZSiteSweep
