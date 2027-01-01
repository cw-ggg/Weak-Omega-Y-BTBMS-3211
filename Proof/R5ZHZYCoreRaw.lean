import R5ZHZYCoreChoice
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

/-- 只读实切名称、未筛选的原始数据、初切源和价格优先级。 -/
structure RawData (D : Clock X) (z : Old V) : Prop where
  earlier : Rep (push (env D z)) (Trial.S ∘ Prod.fst) (fun t => ∃ e, e < t.1.e ∧ D.name e = t.2)
  source : Rep (push (env D z)) (Trial.S ∘ Prod.fst)
    (fun t => t.1.e = X.plan.first → (X.plan.raw t.1.e).member t.2)
  label : Rep (push (extend (env D z) (tagOf H))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => (X.plan.raw t.1.1.e).name t.2 = t.1.2)
  less : Rep (push (push (env D z))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => (X.plan.raw t.1.1.e).key t.1.2 < (X.plan.raw t.1.1.e).key t.2)
  rank : Rep (push (push (env D z))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => X.plan.p.rank t.1.2 ≤ X.plan.p.rank t.2)
  issue : Rep (push (extend (env D z) (obj H))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => Issued H t.1.2 t.2)
  slots : Rep (push (extend (env D z) (obj H))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => ∀ i a, X.plan.slots.atSlot t.2 i a → a < t.1.2)

namespace RawData
variable (p : RawData D z)
include p

theorem history {I : Type} (c : I → Old V) (j : ℕ) :
    Rep (extend (env D z) c) (Trial.S ∘ Prod.fst) (fun t => ∀ e, e < t.1.e →
      ∃ x, Graph.Pair (part V) x (obj H (digit H j)) (c t.2) ∧ D.oracle t.1.S (X.layout.events.code e) x) := by
  let s := extend (env D z) c
  let P := fun (y : Trial X D × I) (a : Old V) => ∃ x,
    key H j (c y.2) = x ∧ y.1.S 0 (fun _ => a) x
  have q : Rep s (Trial.S ∘ Prod.fst) (fun y => ∀ a, (∃ e, e < y.1.e ∧ D.name e = a) → P y a) := by
    have a := Var.here s
    have l := (((Copy.refl (env D z)).up c).up id).old a
    have b := p.earlier.sub l
    exact Rep.all (b.imp (Rep.ex ((Rep.keyEq H j (Var.last _ c).up.up (.here _)).and
      (Rep.row 0 a.up (.here _)))))
  apply q.congr
  intro y
  simp only [D.oracle_at X.layout.stamp,P,key,NameCode.pair_eq]
  constructor
  · exact fun h e t => h _ ⟨e,t,NameCode.pair_spec H _ _⟩
  rintro h _ ⟨e,l,f⟩
  obtain rfl := (NameCode.pair_eq (H:=H)).mpr f
  exact h e l

theorem first : Rep (env D z) Trial.S (fun y => y.e = X.plan.first) := by
  apply (Rep.ex (D:=fun y t => ∃ e, e < y.e ∧ D.name e = t) p.earlier).neg.congr
  intro y
  constructor
  · exact fun h => le_antisymm (le_of_not_gt (fun l => h ⟨_,_,l,rfl⟩)) (X.plan.bottom _)
  rintro h ⟨_,e,l,_⟩
  exact l.not_ge (h ▸ X.plan.bottom e)

abbrev base (t : Trial X D) := X.plan.base t.W t.e

theorem sheet : Sheet (extend (env D z) (tagOf H)) (Trial.S ∘ Prod.fst)
    (base ∘ Prod.fst) Prod.snd X.plan.p := by
  have x := Var.here (extend (env D z) (tagOf H))
  have y := Var.here (push (extend (env D z) (tagOf H)))
  have l := ((Copy.refl (env D z)).up (tagOf H)).up id
  have v := ((l.up id).old x.up).old y
  have m := (p.source.and (p.history id 1)).sub (l.old x)
  exact ⟨m.and p.label,p.less.sub v,p.rank.sub v⟩

def occurrence (t : Trial X D) (a : Label H) (x : Old V) :=
  let A := R.toRaw
  let P := X.plan
  let B := base t
  letI := numOrder H
  letI := numBot (H:=H) P.h
  Occurs P.D P.p A B a x

theorem hit : Rep (push (extend (env D z) (obj H))) (Trial.S ∘ Prod.fst ∘ Prod.fst)
    (fun t => X.plan.hit t.1.1.W t.1.1.e t.1.2 t.2) := by
  have w := p.sheet.occurs X.names X.h X.plan.D X.adm
  let s := extend (env D z) (obj H)
  let L := tagOf H
  have a := Var.last (env D z) (obj H)
  have x := Var.here s
  have l := Var.last (push s) L
  have h := (((Copy.refl (env D z)).up (obj H)).up id).up L
  have v := w.sub ((h.more L (t:=Prod.snd) l).old (x.lift L))
  have keyEq := (Rep.nextEq H (a:=fun y => y.1.1.2) (a.up.lift L) l (T:=Trial.S ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst))
  have e : Rep (push s) (Trial.S ∘ Prod.fst ∘ Prod.fst) (fun t => ∃ b : Label H,
      (↑t.1.2 : Label H) = b ∧ occurrence t.1.1 b t.2) := by
    refine Rep.over (Rep.tags H) (Rep.and ?_ v)
    exact keyEq.congr fun y => ((obj_inj H).eq_iff.trans ((strict_tag H).injective.eq_iff (a:=↑y.1.1.2) (b:=y.2)))
  exact e.congr fun _ => by rw [exists_eq_left'];rfl

def bad (t : Trial X D) (a : Label H) (x : Old V) :=
  let P := X.plan
  let B := base t
  letI := numOrder H
  letI := numBot (H:=H) P.h
  B.bad P.D a x

def minimal (t : Trial X D) (a : Label H) :=
  (∃ x, bad t a x) ∧ ∀ b x, bad t b x → a ≤ b

theorem least : Rep (extend (env D z) (tagOf H)) (Trial.S ∘ Prod.fst)
    (fun t => minimal t.1 t.2) := by
  let v := env D z
  let c := tagOf H
  have w := p.sheet.bad X.names X.h X.plan.D X.adm
  have a := Var.last v c
  have b := Var.last (extend v c) c
  have x := Var.here (extend (extend v c) c)
  have l := (((Copy.refl v).up c).up c).up id
  have m := w.sub ((l.more c (t:=fun t => t.1.2) b.up).old x)
  refine Rep.and (Rep.ex w) (Rep.every (Rep.tags H) (Rep.all (Rep.imp m ?_)))
  apply (Rep.mem b.up (a.lift c).up).neg.congr
  exact fun y => (not_congr ((strict_tag H).lt_iff_lt (a:=y.1.2) (b:=y.1.1.2))).trans not_lt

theorem initial : Rep (push (env D z)) (Trial.S ∘ Prod.fst) (fun t => X.plan.initial t.1.W t.1.e t.2) := by
  let s := env D z
  let c := tagOf H
  have a := Var.last (push s) c
  have x := (Var.here s).lift c
  have h := ((Copy.refl s).up id).up c
  have l := h.more c (t:=Prod.snd) a
  have y := p.first.sub h
  have m := p.least.sub l
  have o := (p.sheet.occurs X.names X.h X.plan.D X.adm).sub (l.old x)
  have z0 : Rep (extend (push s) c) (Trial.S ∘ Prod.fst ∘ Prod.fst)
      (fun t => t.2 = (↑(zero H) : Label H)) := by
    apply (Rep.digitEq H 1 a).congr
    intro t
    exact (obj_inj H).eq_iff.trans (((strict_tag H).injective.eq_iff (a:=↑(zero H)) (b:=t.2)).trans eq_comm)
  refine Rep.over (Rep.tags H) (Rep.and ?_ o)
  apply ((y.imp z0).and (y.neg.imp m)).congr
  intro t
  simp only [comp_apply,id_eq]
  split <;> rename_i e <;> simp only [e, true_implies,not_true_eq_false,false_implies,
    not_false_eq_true,true_and,and_true]
  rfl
end RawData
end
end R5ZHZYCore
