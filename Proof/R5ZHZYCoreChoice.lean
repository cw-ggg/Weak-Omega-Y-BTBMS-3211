import R5ZHZYCoreNames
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
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R4Forest
variable {K S : Type} [LinearOrder K] {A : Raw (Tests V)} {B : Y → Fibre H K S}
  {a : Y → Label H} {p : Ranking H}

structure Sheet (s : Y → Vec V n) (T : Y → Tables V 1 r) (B : Y → Fibre H K S)
    (a : Y → Label H) (p : Ranking H) : Prop where
  member : Rep (push s) (T ∘ Prod.fst) (fun y => (B y.1).member y.2 ∧ (B y.1).name y.2 = a y.1)
  less : Rep (push (push s)) (T ∘ Prod.fst ∘ Prod.fst) (fun y => (B y.1.1).key y.1.2 < (B y.1.1).key y.2)
  rank : Rep (push (push s)) (T ∘ Prod.fst ∘ Prod.fst) (fun y => p.rank y.1.2 ≤ p.rank y.2)

variable {Z : Type} {m : ℕ} {w : Z → Vec V m} {π : Z → Y}
theorem Copy.old (l : Copy s w π) {x : Z → Old V} (h : Var w x) :
    Copy (push s) w (fun z => (π z,x z)) := l.more id (t:=x) h

namespace Sheet
variable (q : Sheet s T B a p) (names : BareRun.Named H)
  (h : letI := numOrder H; KeyDecode.Numbers A)
include q names h

theorem bad : letI := numOrder H
    letI := numBot (H:=H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    Rep (push s) (T ∘ Prod.fst) (fun y => (B y.1).bad D (a y.1) y.2) := by
  letI := numOrder H
  letI := numBot (H:=H) h
  intro D adm
  let o := OldInduction.old H
  let v := push (push s)
  let L := ((Copy.refl s).up id).up id
  have x := (Var.here s).up
  have g := Var.here (push s)
  have i := Var.last v o
  have j := Var.last (extend v o) o
  let w := extend (extend v o) o
  let P := fun (y : Y × Old V) (t : Old V) => Graph.OnDomain (part V) t (NatPlus.wObj H) ∧
    (∃ l, Index.Zero (part V) (o l) ∧ At H t l y.2) ∧
    (∀ l u, At H t l u → (B y.1).member u ∧ (B y.1).name u = a y.1) ∧
    ∀ l m, l < m → ∀ u v, At H t l u → At H t m v → (B y.1).key v < (B y.1).key u
  have d : Rep (push s) (T ∘ Prod.fst) (fun y => ∃ t, P y t) := by
    refine Rep.ex ((Rep.on H g).and ((Rep.over (Rep.numbers H)
      ((Rep.emptySet i).and (Rep.entry (g.lift _) i (x.lift _)))).and (Rep.and ?_ ?_)))
    · have u := Var.here (extend v o)
      exact Rep.every (Rep.numbers H) (Rep.all ((Rep.entry (g.lift o).up i.up u).imp
        (q.member.sub (((L.up o).up id).old u))))
    have u := (Var.here w).up
    have t := Var.here (push w)
    have k := ((g.lift o).lift o).up.up
    refine Rep.every (Rep.numbers H) (Rep.every (Rep.numbers H) ((Rep.mem (i.lift o) j).imp
      (Rep.all (Rep.all ((Rep.entry k (i.lift o).up.up u).imp ((Rep.entry k j.up.up t).imp ?_))))))
    exact q.less.sub ((((((L.up o).up o).up id).up id).old t).old u)
  have zero := OldInduction.ozero H names.frame A h.zero
  apply d.congr
  rintro ⟨y,t⟩
  constructor
  · rintro ⟨b,onD,⟨l,e,root⟩,mem,strict⟩
    obtain rfl := (zero l).mp e
    choose f v uniq using fun n => onD.2 _ (NatPlus.mem H n)
    have rep : Represents H b f := ⟨onD,fun n y => ⟨fun z => (uniq n _ z).symm,fun e => e ▸ v n⟩⟩
    exact ⟨f,⟨adm.symm ▸ (show Admissible H f from ⟨_,rep⟩),fun n => mem n _ (v n),
      fun {j k} l => strict j k l _ _ (v j) (v k)⟩,(rep.2 _ _).mp root⟩
  rintro ⟨f,⟨ad,m,l⟩,e⟩
  rw [adm] at ad
  obtain ⟨b,onD,atF⟩ := ad
  refine ⟨_,onD,⟨A.zero,(zero _).mpr rfl,(atF _ _).mpr e⟩,fun j u p => ?_,fun i j a u v p q => ?_⟩
  · rw [← (atF j u).mp p];exact m j
  rw [← (atF _ _).mp p,← (atF _ _).mp q];exact l a

theorem occurs : letI := numOrder H
    letI := numBot (H:=H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    Rep (push s) (T ∘ Prod.fst) (fun y => Occurs D p A (B y.1) (a y.1) y.2) := by
  letI := numOrder H
  letI := numBot (H:=H) h
  intro D adm
  have d := q.bad names h D adm
  have l := (Copy.refl s).up id
  have m := l.up id
  have n := m.up id
  have x := Var.here s
  have y := Var.here (push s)
  have z := Var.here (push (push s))
  have e : Edges s T (fun u => greedy D p (B u) (a u)) := by
    constructor
    · exact d.and (Rep.all ((d.sub (m.old y)).imp q.rank))
    have yx := q.less.sub ((m.old y).old x.up)
    have zx := q.less.sub ((n.old z).old x.up.up)
    have yz := q.rank.sub ((n.old y.up).old z)
    exact ((d.sub (m.old y)).and yx).and (Rep.all (((d.sub (n.old z)).and zx).imp yz))
  exact (e.pull l).reached names h x
end Sheet
end
end R5ZHZYCore
