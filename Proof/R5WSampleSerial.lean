import R5WLimits
import R5WFreezePriority

/-! Recover a limiting bit without choosing an old path through the observations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}

/-- Edges are stored with the later observation in the first coordinate. -/
def Serial (w r : Old V) (P : Old V → Prop) :=
  ∃ s : Old V, (∃ x, Mem (part V) x s) ∧ ∀ x, Mem (part V) x s →
    Mem (part V) x w ∧ P x ∧ ∃ y, Mem (part V) y s ∧ Graph.Entry (part V) r y x

theorem serial_of_tail (H : HeadData V) (h : letI := numOrder H; KeyDecode.Numbers A)
    (w r : Old V) {P : Old V → Prop} (test : Bare.Endpoint.Local.Def H {old} P)
    (read : Eval V {nat} old d) (k : Num V)
    (tail : letI := numOrder H; ∀ i, k ≤ i → Mem (part V) (d i) w ∧ P (d i) ∧
      Graph.Entry (part V) r (d (A.S i)) (d i)) : Serial w r P := by
  letI := numOrder H
  obtain ⟨u,t⟩ := R5WFreeze.Safe.slice test w
  obtain ⟨b,e⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => w) 6 u) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at e
  have spec (x) : Mem (part V) x b ↔ Mem (part V) x w ∧ P x :=
    (e x).trans (and_congr_right (t x))
  have hit (i) (l : k ≤ i) := (spec _).mpr ⟨(tail i l).1,(tail i l).2.1⟩
  suffices ¬SetRank.Min (part V) b r by
    unfold SetRank.Min at this
    push Not at this
    obtain ⟨s,sub,ne,step⟩ := this
    exact ⟨s,ne,fun x m => ⟨((spec _).mp (sub x m)).1,((spec _).mp (sub x m)).2,step x m⟩⟩
  intro wf
  obtain ⟨g,_,total,down⟩ := SetRank.collapse H.model wf
  let Γ := up {old (V := V)} (nat (V := V))
  have a : Term {old} (old (V := V)) := .inl rfl
  have j : Term Γ (fun z => nat z.2) := Term.snd _ _
  have stream : Eval V Γ old (fun z => d z.2) := read.comp Prod.snd (by rintro _ rfl;exact j)
  have q : Def V {old (V := V)} (fun y => ∃ i, k ≤ i ∧ Graph.Entry (part V) g (d i) y) := by
    refine Def.ex (S := fun z : Old V × Num V => k ≤ z.2 ∧ Graph.Entry (part V) g (d z.2) z.1) ?_ (numbers H)
    refine ((Def.mem (V := V) j (Term.const k.val)).neg.congr (fun z => show ¬ z.2 < k ↔ k ≤ z.2 from not_lt)).and ?_
    refine stream.bind (olds H) (S := fun z => Graph.Entry (part V) g z.2 z.1.1) ?_
    exact HullTriangle.entry_old_def (H := H) (z := fun _ => g) (x := Prod.snd)
      (y := fun z : (Old V × Num V) × Old V => z.1.1) (Term.const _) (Term.snd _ _) ((a.fst nat).fst old)
  obtain ⟨c,sub,eq⟩ := q.separate H H.carrier fun y => (H.old _).mp y.property
  obtain ⟨y,_,f⟩ := total _ (hit k le_rfl)
  obtain ⟨z,m,minimal⟩ := regular H c ⟨y.val,(eq y).mpr ⟨k,le_rfl,f⟩⟩
  let v : Old V := ⟨z,(H.old _).mpr (sub _ m)⟩
  obtain ⟨i,l,bv⟩ := (eq v).mp m
  have s := l.trans (h.step i).le
  obtain ⟨o,_,fo⟩ := total _ (hit _ s)
  exact minimal _ ((down _ _ bv o).mpr ⟨_,hit _ s,(tail i l).2.2,fo⟩) ((eq o).mpr ⟨_,s,fo⟩)

theorem serial_test (H : HeadData V) (w r o : Old V) :
    Bare.Endpoint.Local.Def H {old} (fun y => Serial w r (fun x => Graph.Entry (part V) o x y)) := by
  have a : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  refine R5WFreeze.Safe.exOld H ?_
  intro X Γ u m s p
  refine (R5WFreeze.Safe.exOld H ?_).and (R5WFreeze.Safe.allOld H ?_)
  · intro Y Δ π l x b
    exact Bare.Endpoint.Local.Def.mem b (l.term p)
  intro Y Δ π l x b
  refine (Bare.Endpoint.Local.Def.mem b (l.term p)).imp
    ((Bare.Endpoint.Local.Def.mem b (.const _ (.old w.property))).and ?_)
  refine (R5WFreeze.Safe.entry_old_def (z := fun _ => o) (x := x) (y := u ∘ π)
    (.const _ (.old o.property)) b ((m.trans l).term a)).and (R5WFreeze.Safe.exOld H ?_)
  intro Z Θ ρ f y e
  exact (Bare.Endpoint.Local.Def.mem e ((l.trans f).term p)).and
    (R5WFreeze.Safe.entry_old_def (z := fun _ => r) (x := y) (y := x ∘ ρ)
      (.const _ (.old r.property)) e (f.term b))

/-- Extra edges and vertices are permitted. Only two old serial subsets with
opposite constant readings of the same bit are forbidden. -/
def Consistent (b w r o : Old V) := ∀ y, Mem (part V) y b →
  Serial w r (fun x => Graph.Entry (part V) o x y) →
    ¬ Serial w r (fun x => ¬Graph.Entry (part V) o x y)

theorem recover (H : HeadData V) (h : letI := numOrder H; KeyDecode.Numbers A)
    (b w r o : Old V) (read : Eval V {nat} old d)
    (edges : ∀ i, Mem (part V) (d i) w ∧ Graph.Entry (part V) r (d (A.S i)) (d i))
    (consistent : Consistent b w r o) (P : Old V → Prop)
    (conv : letI := numOrder H; ∀ y, Mem (part V) y b →
      ∃ k, ∀ i, k ≤ i → (Graph.Entry (part V) o (d i) y ↔ P y)) : Window b P := by
  letI := numOrder H
  obtain ⟨s,t⟩ := R5WFreeze.Safe.slice (serial_test H w r o) b
  refine ⟨s,fun y m => (t y m).trans ?_⟩
  obtain ⟨k,v⟩ := conv y m
  have test : Bare.Endpoint.Local.Def H {old} (fun x => Graph.Entry (part V) o x y) :=
    R5WFreeze.Safe.entry_old_def (z := fun _ => o) (x := id) (y := fun _ => y)
      (.const _ (.old o.property)) (.inl rfl) (.const _ (.old y.property))
  constructor
  · intro z
    by_contra no
    exact consistent y m z (serial_of_tail H h w r test.neg read k
      (fun i l => ⟨(edges i).1,mt (v i l).mp no,(edges i).2⟩))
  intro yes
  exact serial_of_tail H h w r test read k
    (fun i l => ⟨(edges i).1,(v i l).mpr yes,(edges i).2⟩)
end R5WSample
