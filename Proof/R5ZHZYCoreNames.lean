import R5ZHZYCoreWire
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle
open OneY.PairPTO.ACA Second R5WDescent R5WChoose R5ZHZYScan
open R5HighFuse (Form Tables Vec All)
open R5ZHZYScan.Times
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 r}

abbrev tagOf (H : HeadData V) : Label H → Old V := obj H ∘ R5WChoose.tag

theorem Rep.nextEq (H : HeadData V) {a : Y → O H} {t : Y → Old V}
    (x : Var s (obj H ∘ a)) (y : Var s t) : Rep s T (fun u => obj H (HeadClock.next H (a u)) = t u) := by
  apply (Rep.successor x y).congr
  exact fun u => ⟨fun h => Image.ext H.model fun z => (HeadClock.succ H _ z).trans (h z).symm,
    fun e => e ▸ HeadClock.succ H (a u)⟩

theorem Rep.tags (H : HeadData V) : Rep (push s) (T ∘ Prod.fst) (fun u => ∃ a, tagOf H a = u.2) := by
  have y := Var.here s
  have w : Rep (push s) (T ∘ Prod.fst) (fun u => obj H (zero H) = u.2 ∨
      ∃ a, obj H (HeadClock.next H a) = u.2) :=
    (Rep.digitEq H 0 y).or (Rep.over (Rep.ords H) (Rep.nextEq H (a:=Prod.snd)
      (Var.last _ _) (y.lift _)))
  apply w.congr
  intro u
  constructor
  · rintro (p|⟨a,p⟩)
    · exact ⟨⊥,p⟩
    exact ⟨↑a,p⟩
  rintro ⟨a,p⟩
  cases a with
  | none => exact .inl p
  | some a => exact .inr ⟨a,p⟩

theorem Rep.on (H : HeadData V) {g : Y → Old V} (v : Var s g) :
    Rep s T (fun u => Graph.OnDomain (part V) (g u) (NatPlus.wObj H)) := by
  let o := OldInduction.old H
  have z := Var.here s
  have i := Var.last s o
  have x := Var.here (extend s o)
  have y := Var.here (push (extend s o))
  let P := fun u => (∀ t, Mem (part V) t (g u) → ∃ j r, Graph.Pair (part V) t (o j) r) ∧
    (∀ j, Graph.UniqueAt (part V) (g u) (o j))
  have p : Rep s T P := by
    refine Rep.and (Rep.all ((Rep.mem z v.up).imp (Rep.over (Rep.numbers H) (Rep.ex ?_))))
      (Rep.every (Rep.numbers H) (Rep.ex ((Rep.entry (v.lift o).up i.up x).and (Rep.all ?_))))
    · exact Rep.pair (z.lift o).up (Var.last (push s) o).up (.here _)
    exact (Rep.entry (v.lift o).up.up i.up.up y).imp (Rep.eq y x.up)
  apply p.congr
  intro u
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro t l
      obtain ⟨j,r,e⟩ := a t l
      exact ⟨_,_,NatPlus.mem H j,e⟩
    intro t l
    obtain ⟨j,rfl⟩ := NatPlus.numbers H t l
    exact b j
  rintro ⟨a,b⟩
  refine ⟨fun t l => ?_,fun j => b _ (NatPlus.mem H j)⟩
  obtain ⟨i,r,m,e⟩ := a t l
  obtain ⟨j,rfl⟩ := NatPlus.numbers H i m
  exact ⟨j,r,e⟩

theorem Rep.mother (H : HeadData V) {g x : Y → Old V} (v : Var s g) (t : Var s x) :
    Rep s T (fun u => R5WModelReview.Mother H (g u) (x u)) :=
  Rep.over (Rep.numbers H) (Rep.entry (v.lift _) (Var.last _ _) (t.lift _))
end
end R5ZHZYCore
