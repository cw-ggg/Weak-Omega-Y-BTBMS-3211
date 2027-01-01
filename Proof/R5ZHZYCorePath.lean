import R5ZHZYCoreSort
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA Second R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X Y I : Type} {V : ℕ → U → U → Prop} {n r m : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {w : Y → Vec V m}
  {π : Y → X} {P : X → Prop} {H : HeadData V}

def Copy (s : X → Vec V n) (w : Y → Vec V m) (π : Y → X) := ∀ i, Var w (fun y => s (π y) i)

theorem Copy.refl (s : X → Vec V n) : Copy s s id := fun i => ⟨i,fun _ => rfl⟩
theorem Copy.up (h : Copy s w π) (c : I → Old V) : Copy s (extend w c) (π ∘ Prod.fst) :=
  fun i => (h i).lift c
theorem Copy.more (h : Copy s w π) (c : I → Old V) {t : Y → I} (v : Var w (c ∘ t)) :
    Copy (extend s c) w (fun y => (π y,t y)) := by
  intro i
  cases i using Fin.cases with
  | zero => simp only [extend,Fin.cons_zero];exact v
  | succ i => simp only [extend,Fin.cons_succ];exact h i

theorem Rep.sub (p : Rep s T P) (h : Copy s w π) : Rep w (T ∘ π) (P ∘ π) := by
  obtain ⟨f,e⟩ := p
  exact (plug (T:=T ∘ π) (v:=s ∘ π) f h).congr fun y => e _

variable {A : Raw (Tests V)} (names : BareRun.Named H)
  (h : letI := numOrder H; KeyDecode.Numbers A)

/-- 只要求单步证书的两种旧部判词。 -/
structure Edges (s : X → Vec V n) (T : X → Tables V 1 r) (F : X → Rule V) : Prop where
  root : Rep (push s) (T ∘ Prod.fst) (fun y => (F y.1).root y.2)
  edge : Rep (push (push s)) (T ∘ Prod.fst ∘ Prod.fst) (fun y => (F y.1.1).step y.1.2 y.2)

variable {F : X → Rule V}

theorem Edges.pull (p : Edges s T F) (l : Copy s w π) : Edges w (T ∘ π) (F ∘ π) := by
  have a := (l.up id).more id (t:=Prod.snd) (Var.here w)
  exact ⟨p.root.sub a,p.edge.sub ((a.up id).more id (t:=Prod.snd) (Var.here _))⟩

include names h in
theorem Edges.trail (p : Edges s T F) {g : X → Old V} (t : Var s g) :
    Rep s T (fun u => (F u).Trail H A (g u)) := by
  letI := numOrder H
  let o := OldInduction.old H
  have i := Var.last s o
  have y := Var.here (extend s o)
  have j := Var.last (push (extend s o)) o
  have x := Var.here (extend (push (extend s o)) o)
  have k := ((Copy.refl s).up o).up id
  have l := (k.up o).up id
  have z : Rep (push (extend s o)) (T ∘ Prod.fst ∘ Prod.fst)
      (fun u => u.1.2 = A.zero) := (Rep.emptySet i.up).congr fun _ => OldInduction.ozero H names.frame A h.zero _
  have q : Rep (extend (push (extend s o)) o) (T ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst)
      (fun u => A.S u.2 = u.1.1.2) := (Rep.successor j (i.up.lift o)).congr fun _ =>
        (OldInduction.osucc H names.frame A h.succ _ _).trans eq_comm
  refine Rep.every (Rep.numbers H) (Rep.all ((Rep.entry (t.lift o).up i.up y).imp ?_))
  refine (z.imp (p.root.sub (k.more id (t:=Prod.snd) y))).and (Rep.every (Rep.numbers H) (q.imp (Rep.ex ?_)))
  exact (Rep.entry (((t.lift o).up.lift o).up) j.up x).and (p.edge.sub
    ((l.more id (t:=Prod.snd) x).more id (t:=fun u => u.1.1.2) (y.lift o).up))

include names h in
theorem Edges.reached (p : Edges s T F) {a : X → Old V} (v : Var s a) :
    Rep s T (fun u => ∃ i, (F u).Reach H A i (a u)) := by
  let o := OldInduction.old H
  have i := Var.last s o
  have t := Var.here (extend s o)
  have q := p.pull (((Copy.refl s).up o).up id)
  exact Rep.over (Rep.numbers H) (Rep.ex ((q.trail names h t).and (Rep.entry t i.up (v.lift o).up)))
end
end R5ZHZYCore
