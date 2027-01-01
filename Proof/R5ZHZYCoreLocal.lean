import R5ZHZYCoreRaw
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle
open OneY.PairPTO.ACA Second R5WDescent R5WChoose R5ZHZYScan
open R5HighFuse (Form Tables Vec All)
open R5ZHZYScan.Times
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r : ℕ}
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b} {D : Clock X} {z : Old V}
namespace RawData
variable (p : RawData D z)
include p

theorem lower : Rep (push (extend (env D z) (obj H))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => (X.plan.raw t.1.1.e).name t.2 < (↑t.1.2 : Label H)) := by
  let s := env D z
  let o := obj H
  let c := tagOf H
  let v := push (extend s o)
  have a := (Var.last s o).up.lift c
  have x := (Var.here (extend s o)).lift c
  have b := Var.last v c
  have l := (((Copy.refl s).up o).up id).up c
  have f := p.label.sub ((l.more c (t:=Prod.snd) b).old x)
  have m : Rep v (Trial.S ∘ Prod.fst ∘ Prod.fst) (fun t => ∃ j,
      (X.plan.raw t.1.1.e).name t.2 = j ∧ ¬t.1.2 < R5WChoose.tag j) :=
    Rep.over (Rep.tags H) (f.and (Rep.mem a b).neg)
  apply m.congr
  intro t
  rw [exists_eq_left',not_lt,← lt_next_iff]
  exact (strict_tag H).lt_iff_lt (b:=↑t.1.2)

theorem dep : Rep (extend (extend (env D z) (obj H)) (obj H)) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => X.plan.depends t.1.1.W t.1.1.e t.1.2 t.2) := by
  let s := env D z
  let o := obj H
  let v := extend (extend s o) o
  have a := (Var.last s o).lift o
  have b := Var.last (extend s o) o
  have g := (Var.here v).up
  have x := Var.here (push v)
  have l := ((((Copy.refl s).up o).up o).up id).up id
  have issued := p.issue.sub ((l.more o (t:=fun y => y.1.1.1.2) a.up.up).old g)
  have i := p.initial.sub (l.old x)
  have t := p.hit.sub ((l.more o (t:=fun y => y.1.1.2) b.up.up).old x)
  exact (Rep.mem b a).and (Rep.ex (Rep.ex (issued.and ((Rep.mother H g x).and (i.neg.and t)))))

theorem ok : Rep (extend (env D z) (obj H)) (Trial.S ∘ Prod.fst)
    (fun t => X.plan.localOK t.1.W t.1.e t.2) := by
  let s := env D z
  let o := obj H
  let v := extend s o
  have g := Var.here v
  have x := Var.here (push v)
  have b := Var.last (push (push v)) o
  have l := (((Copy.refl s).up o).up id).up id
  have t := p.hit.sub (((l.up o).more o (t:=Prod.snd) b).old (x.lift o))
  have a := Var.last s o
  have k := (l.more o (t:=fun y => y.1.1.2) a.up.up).old x
  have m := p.lower.sub k
  have q := p.slots.sub k
  have i := p.initial.sub (l.old x)
  have pos : Rep v (Trial.S ∘ Prod.fst) (fun y => zero H < y.2) := by
    have e : Rep v (Trial.S ∘ Prod.fst) (fun y => ∃ z,
        obj H (digit H 0) = z ∧ Mem (part V) z (obj H y.2)) :=
      Rep.ex ((Rep.digitEq H 0 g).and (Rep.mem g a.up))
    exact e.congr fun _ => by rw [exists_eq_left'];rfl
  exact pos.and ((p.history o 0).and (Rep.ex (p.issue.and ((Rep.on H g).and
    (Rep.all ((Rep.mother H g.up x).imp (m.and (q.and
      (i.or (Rep.over (Rep.ords H) t))))))))))

theorem pieces : Pieces D z := ⟨p.initial,p.hit,p.ok,p.dep⟩
end RawData
end
end R5ZHZYCore
