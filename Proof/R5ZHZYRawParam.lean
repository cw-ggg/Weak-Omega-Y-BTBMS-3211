import R5ZHZYCore
/-! 旧常量可配对为同一旧参数。所有判词在整族赋值及表上统一。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second
open R5HighFuse (Form Tables Vec All)
noncomputable section
variable {U X Y I : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n m r : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {w : Y → Vec V m} {π : Y → X}
  {P Q : X → Prop} {a b : X → Old V} {z : Old V}

abbrev Read (s : X → Vec V n) (T : X → Tables V 1 r) (a : X → Old V) :=
  Rep (push s) (T ∘ Prod.fst) (fun t => a t.1 = t.2)

theorem varRead (v : Var s a) : Read s T a := Rep.eq v.up (.here _)

theorem pull (h : Read s T a) (l : Copy s w π) : Read w (T ∘ π) (a ∘ π) :=
  Rep.sub h ((l.up id).old (.here _))

abbrev Const (s : X → Vec V n) (T : X → Tables V 1 r) (z : Old V) := Read s T (fun _ => z)

theorem split {x y : Old V} (t : Const s T (NameCode.pair H x y)) : Const s T x ∧ Const s T y := by
  have p : Rep (push (push s)) (T ∘ Prod.fst ∘ Prod.fst) (fun u =>
      ∃ z, NameCode.pair H x y = z ∧ Graph.Pair (part V) z u.1.2 u.2) :=
    Rep.ex ((pull t (((Copy.refl s).up id).up id)).and
      (Rep.pair (.here _) (Var.here s).up.up (Var.here _).up))
  have q : Rep (push (push s)) (T ∘ Prod.fst ∘ Prod.fst) (fun u => x = u.1.2 ∧ y = u.2) := by
    apply p.congr
    intro u
    rw [exists_eq_left',← NameCode.pair_eq (H:=H)]
    exact ⟨fun e => NameCode.pair_inj e.symm,fun ⟨e,f⟩ => by rw [e,f]⟩
  refine ⟨(Rep.ex (D:=fun u v => x = u.2 ∧ y = v) q).congr fun _ => by simp,?_⟩
  have l := (((Copy.refl s).up id).up id).old (Var.here (push s))
  exact (Rep.ex (D:=fun u v => x = v ∧ y = u.2) (q.sub (l.old (Var.here _).up))).congr fun _ => by simp

/-- 对本语境及所有复制语境使用同一旧参数。 -/
def Free (_H : HeadData V) (s : X → Vec V n) (T : X → Tables V 1 r) (P : X → Prop) :=
  ∃ z : Old V, ∀ {Y : Type} {m : ℕ} (π : Y → X) {w : Y → Vec V m}, Copy s w π →
    Const w (T ∘ π) z → Rep w (T ∘ π) (P ∘ π)

namespace Free
theorem ofRep (p : Rep s T P) : Free H s T P := ⟨NatPlus.wObj H,fun {_ _} _ {_} l _ => p.sub l⟩

theorem sub (p : Free H s T P) (l : Copy s w π) : Free H w (T ∘ π) (P ∘ π) := by
  obtain ⟨z,p⟩ := p
  exact ⟨z,fun {_ _} ρ {_} k => p (π ∘ ρ) (fun i => by
    obtain ⟨j,h⟩ := l i
    simp only [comp_apply,← h];exact k j)⟩

theorem congr (p : Free H s T P) (h : ∀ t, P t ↔ Q t) : Free H s T Q :=
  (show P = Q from funext fun t => propext (h t)) ▸ p

theorem neg (p : Free H s T P) : Free H s T (fun u => ¬ P u) := by
  obtain ⟨z,p⟩ := p
  exact ⟨z,fun {_ _} π {_} l a => (p π l a).neg⟩

theorem and (p : Free H s T P) (q : Free H s T Q) : Free H s T (fun u => P u ∧ Q u) := by
  obtain ⟨z,p⟩ := p
  obtain ⟨t,q⟩ := q
  exact ⟨NameCode.pair H z t,fun {_ _} π {_} l a => (p π l (split a).1).and (q π l (split a).2)⟩

theorem imp (p : Free H s T P) (q : Free H s T Q) : Free H s T (fun u => P u → Q u) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem iff (p : Free H s T P) (q : Free H s T Q) : Free H s T (fun u => P u ↔ Q u) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem or (p : Free H s T P) (q : Free H s T Q) : Free H s T (fun u => P u ∨ Q u) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem over {c : I → Old V} {D : X → I → Prop}
    (d : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ i, c i = u.2))
    (p : Free H (extend s c) (T ∘ Prod.fst) (fun u => D u.1 u.2)) : Free H s T (fun t => ∃ i, D t i) := by
  obtain ⟨z,p⟩ := p
  refine ⟨z,?_⟩
  intro Y m π w l a
  exact Rep.over (d.sub ((l.up id).old (.here _)))
    (p _ ((l.up c).more c (t:=Prod.snd) (Var.last w c)) (pull a ((Copy.refl w).up c)))

theorem ex {D : X → Old V → Prop}
    (p : Free H (push s) (T ∘ Prod.fst) (fun u => D u.1 u.2)) : Free H s T (fun t => ∃ i, D t i) :=
  over (c:=id) ((Rep.eq (.here _) (.here _)).congr fun _ => by simp) p

theorem every {c : I → Old V} {D : X → I → Prop}
    (d : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ i, c i = u.2))
    (p : Free H (extend s c) (T ∘ Prod.fst) (fun u => D u.1 u.2)) : Free H s T (fun t => ∀ i, D t i) :=
  (over (D:=fun u i => ¬D u i) d p.neg).neg.congr fun _ => by simp
end Free
end
end R5ZHZYRaw
