import R5ZHZYCorePath
import R5ZHZYCoreCompress
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle
open OneY.PairPTO.ACA Second R5WDescent R5WChoose R5ZHZYScan
open R5HighFuse (Form Tables Vec All)
open R5ZHZYScan.Times
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 r}

theorem reverse {P : Y → O H → Prop} {Q : Y → O H → O H → Prop}
    (a : Rep (extend s (obj H)) (T ∘ Prod.fst) (fun y => P y.1 y.2))
    (b : Rep (extend (extend s (obj H)) (obj H)) (T ∘ Prod.fst ∘ Prod.fst)
      (fun y => Q y.1.1 y.1.2 y.2)) : Edges s T (fun y => backwards (P y) (Q y)) := by
  let o := obj H
  have x := Var.here s
  constructor
  · have t := Var.last (push s) o
    refine Rep.over (Rep.ords H) ((Rep.eq t (x.lift o)).and ?_)
    exact (a.sub ((((Copy.refl s).up id).up o).more o (t:=Prod.snd) t)).neg
  have y := Var.here (push s)
  have i := Var.last (push (push s)) o
  have j := Var.last (extend (push (push s)) o) o
  have l := ((((Copy.refl s).up id).up id).up o).up o
  refine Rep.over (Rep.ords H) (Rep.over (Rep.ords H) ?_)
  exact (Rep.eq (i.lift o) ((y.lift o).lift o)).and ((Rep.eq j ((x.up.lift o).lift o)).and
    (b.sub ((l.more o (t:=fun u => u.1.2) (i.lift o)).more o (t:=Prod.snd) j)))

variable {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} (X : Input H R d u (k+1) b) (D : Clock X)

structure Trial where
  e : X.E
  early : before X.code 0 e
  S : Tables V 1 1
  mid : middle X.code < e → (D.unpack S (middle X.code)).take = X.mid

variable {X D}
abbrev Trial.W (t : Trial X D) := D.unpack t.S
abbrev env (D : Clock X) (z : Old V) : Trial X D → Vec V 2 :=
  fun t i => if i = 0 then D.name t.e else z

/-- `init`、`hit`、`ok`、`dep` 均为非递归的局部判词。末两位是实切旧码、共同参数。 -/
structure Pieces (D : Clock X) (z : Old V) : Prop where
  init : Rep (push (env D z)) (Trial.S ∘ Prod.fst) (fun t => X.plan.initial t.1.W t.1.e t.2)
  hit : Rep (push (extend (env D z) (obj H))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => X.plan.hit t.1.1.W t.1.1.e t.1.2 t.2)
  ok : Rep (extend (env D z) (obj H)) (Trial.S ∘ Prod.fst) (fun t => X.plan.localOK t.1.W t.1.e t.2)
  dep : Rep (extend (extend (env D z) (obj H)) (obj H)) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => X.plan.depends t.1.1.W t.1.1.e t.1.2 t.2)

namespace Pieces
variable {z : Old V} (p : Pieces D z)
include p

theorem flags : Rep (extend (env D z) (obj H)) (Trial.S ∘ Prod.fst)
    (fun t => X.plan.flags t.1.W t.1.e t.2) := by
  let P := fun t : Trial X D => X.plan.localOK t.W t.e
  let Q := fun t : Trial X D => X.plan.depends t.W t.e
  have h := reverse (P:=P) (Q:=Q) p.ok p.dep
  have l := (Copy.refl (env D z)).up (obj H)
  exact ((h.pull l).reached X.names X.h (Var.last _ _)).neg

theorem take : Rep (push (env D z)) (Trial.S ∘ Prod.fst)
    (fun t => (X.plan.next t.1.W t.1.e).take t.2) := by
  have a := Var.last (push (env D z)) (obj H)
  have x := (Var.here (env D z)).lift (obj H)
  have l := (((Copy.refl (env D z)).up id).up (obj H)).more (obj H) (t:=Prod.snd) a
  exact p.init.or (Rep.over (Rep.ords H) ((p.flags.sub l).and
    (p.hit.sub (l.more id (t:=fun u => u.1.2) x))))

theorem both : Rep (push (env D z)) (Trial.S ∘ Prod.fst)
    (fun t => X.step (D.oracle t.1.S) (X.layout.events.code t.1.e) t.2) := by
  let v := env D z
  let K := fun t : Trial X D × Old V => ∃ a, key H 0 (obj H a) = t.2 ∧ (X.plan.next t.1.W t.1.e).keep a
  let A := fun t : Trial X D × Old V => ∃ x, key H 1 x = t.2 ∧ (X.plan.next t.1.W t.1.e).take x
  have u := Var.here v
  have k : Rep (push v) (Trial.S ∘ Prod.fst) K := by
    have a := Var.last (push v) (obj H)
    have l := (((Copy.refl v).up id).up (obj H)).more (obj H) (t:=Prod.snd) a
    exact Rep.over (Rep.ords H) ((Rep.keyEq H 0 a (u.lift (obj H))).and (p.flags.sub l))
  have m : Rep (push v) (Trial.S ∘ Prod.fst) A := by
    have x := Var.here (push v)
    have l := (((Copy.refl v).up id).up id).more id (t:=Prod.snd) x
    exact Rep.ex ((Rep.keyEq H 1 x u.up).and (p.take.sub l))
  apply (k.or m).congr
  intro t
  simp only [K,A,key,NameCode.pair_eq]
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  rintro ⟨e,w,h⟩
  obtain rfl := Schedule.injective X.layout.stamp w
  exact h

theorem correct : ∃ f, Correct X D f z := by
  let v := fun t : Trial X D × Old V => args (D.name t.1.e) t.2 z
  have l : Copy (push (env D z)) v id := by
    intro i
    fin_cases i
    · exact ⟨1,fun _ => rfl⟩
    · exact ⟨0,fun _ => rfl⟩
    exact ⟨2,fun _ => rfl⟩
  obtain ⟨f,h⟩ := p.both.sub l
  exact ⟨f,fun e a S b x => h (⟨e,a,S,b⟩,x)⟩
end Pieces
end
end R5ZHZYCore
