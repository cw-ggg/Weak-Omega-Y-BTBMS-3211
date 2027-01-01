import R5ZHZYTraceGround
import R5ZHZYScanActual
import R5ZHZYScanWire
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second R5ZHZYTrace
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r l : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {P Q : X → Prop} {a b c : X → Old V}

/-- 同一公式同时适用于所有赋值及所有变化的表。 -/
def Rep (s : X → Vec V n) (T : X → Tables V 1 r) (P : X → Prop) :=
  ∃ f : Form 1 r n, ∀ u, f.holds (All V) (T u) (s u) ↔ P u

def Var (s : X → Vec V n) (a : X → Old V) := ∃ i, ∀ u, s u i = a u
abbrev push (s : X → Vec V n) : X × Old V → Vec V (n+1) := fun u => Fin.cons u.2 (s u.1)
theorem Var.here (s : X → Vec V n) : Var (push s) Prod.snd := ⟨0,fun _ => Fin.cons_zero ..⟩
theorem Var.up (h : Var s a) : Var (push s) (a ∘ Prod.fst) := by
  obtain ⟨i,w⟩ := h
  exact ⟨i.succ,fun u => (Fin.cons_succ ..).trans (w u.1)⟩

namespace Rep
theorem congr (p : Rep s T P) (e : ∀ u, P u ↔ Q u) : Rep s T Q :=
  (show P = Q from funext fun u => propext (e u)) ▸ p

theorem neg (p : Rep s T P) : Rep s T (fun u => ¬P u) := by
  obtain ⟨f,h⟩ := p
  exact ⟨f.neg,fun u => not_congr (h u)⟩
theorem and (p : Rep s T P) (q : Rep s T Q) : Rep s T (fun u => P u ∧ Q u) := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  exact ⟨f.and g,fun u => and_congr (h u) (k u)⟩
theorem or (p : Rep s T P) (q : Rep s T Q) : Rep s T (fun u => P u ∨ Q u) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto
theorem imp (p : Rep s T P) (q : Rep s T Q) : Rep s T (fun u => P u → Q u) :=
  (p.and q.neg).neg.congr fun _ => by tauto
theorem iff (p : Rep s T P) (q : Rep s T Q) : Rep s T (fun u => P u ↔ Q u) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem ex {D : X → Old V → Prop} (p : Rep (push s) (T ∘ Prod.fst) (fun u => D u.1 u.2)) :
    Rep s T (fun u => ∃ y, D u y) := by
  obtain ⟨f,h⟩ := p
  refine ⟨f.ex,fun u => exists_congr fun y => ?_⟩
  exact (Iff.of_eq (true_and _)).trans (h (u,y))
theorem all {D : X → Old V → Prop} (p : Rep (push s) (T ∘ Prod.fst) (fun u => D u.1 u.2)) :
    Rep s T (fun u => ∀ y, D u y) :=
  (ex (D:=fun u y => ¬D u y) p.neg).neg.congr fun _ => by simp

theorem eq (x : Var s a) (y : Var s b) : Rep s T (fun u => a u = b u) := by
  obtain ⟨i,h⟩ := x
  obtain ⟨j,g⟩ := y
  exact ⟨.eq i j,fun u => by change s u i = s u j ↔ _;rw [h,g]⟩
theorem mem (x : Var s a) (y : Var s b) : Rep s T (fun u => Mem (part V) (a u) (b u)) := by
  obtain ⟨i,h⟩ := x
  obtain ⟨j,g⟩ := y
  exact ⟨.mem i j,fun u => by change Mem (part V) (s u i) (s u j) ↔ _;rw [h,g]⟩
theorem row (j : Fin r) (x : Var s a) (y : Var s b) : Rep s T (fun u => T u j (fun _ => a u) (b u)) := by
  obtain ⟨i,h⟩ := x
  obtain ⟨k,g⟩ := y
  exact ⟨.row j (fun _ => i) k,fun u => by change T u j (fun _ => s u i) (s u k) ↔ _;rw [h,g]⟩

theorem any {I : Type} [Fintype I] {D : I → X → Prop} (x : Var s a)
    (p : ∀ i, Rep s T (D i)) : Rep s T (fun u => ∃ i, D i u) := by
  classical
  have f (w : Finset I) : Rep s T (fun u => ∃ i ∈ w, D i u) := by
    induction w using Finset.induction_on with
    | empty => exact (eq x x).neg.congr fun _ => by simp
    | insert i w _ ih => exact ((p i).or ih).congr fun _ => by simp
  simpa using f Finset.univ

theorem double (z : Var s c) (x : Var s a) (y : Var s b) :
    Rep s T (fun u => Graph.Double (part V) (c u) (a u) (b u)) :=
  all ((mem (.here _) z.up).iff ((eq (.here _) x.up).or (eq (.here _) y.up)))

theorem pair (z : Var s c) (x : Var s a) (y : Var s b) :
    Rep s T (fun u => Graph.Pair (part V) (c u) (a u) (b u)) := by
  refine ex (ex ?_)
  have t := (Var.here s).up
  have d := Var.here (push s)
  exact (double t x.up.up x.up.up).and ((double d x.up.up y.up.up).and (double z.up.up t d))

theorem entry (z : Var s c) (x : Var s a) (y : Var s b) :
    Rep s T (fun u => Graph.Entry (part V) (c u) (a u) (b u)) :=
  ex ((mem (.here _) z.up).and (pair (.here _) x.up y.up))
end Rep

def digit (H : HeadData V) (j : ℕ) := (HeadClock.next H)^[j] (zero H)
theorem digit_strict (H : HeadData V) : StrictMono (digit H) := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold digit
  rw [iterate_succ_apply']
  exact lt_next H _

def key (H : HeadData V) (j : ℕ) (q : Old V) := NameCode.pair H (obj H (digit H j)) q

theorem key_inj {i j : ℕ} {x y : Old V} (h : key H i x = key H j y) : i = j ∧ x = y := by
  obtain ⟨e,u⟩ := NameCode.pair_inj h
  exact ⟨(digit_strict H).injective (obj_inj H e),u⟩

theorem Rep.digitEq (H : HeadData V) (j : ℕ) (x : Var s a) :
    Rep s T (fun u => obj H (digit H j) = a u) := by
  induction j generalizing X n with
  | zero =>
    apply (all (D:=fun u t => ¬Mem (part V) t (a u)) (mem (.here _) x.up).neg).congr
    intro u
    exact ⟨fun h => Image.ext H.model fun t => iff_of_false (empty H t) (h t),
      fun h => h ▸ empty H⟩
  | succ j ih =>
    have p : Rep s T (fun u => ∃ v : Old V, obj H (digit H j) = v ∧
        ∀ t, Mem (part V) t (a u) ↔ Mem (part V) t v ∨ t = v) := by
      have t := Var.here (push s)
      have v := (Var.here s).up
      exact ex ((ih (.here _)).and (all ((mem t x.up.up).iff ((mem t v).or (eq t v)))))
    apply p.congr
    intro u
    rw [show digit H (j+1) = HeadClock.next H (digit H j) from iterate_succ_apply' ..]
    constructor
    · rintro ⟨_,rfl,h⟩
      exact Image.ext H.model fun t => (HeadClock.succ H _ t).trans (h t).symm
    exact fun h => ⟨_,rfl,h ▸ HeadClock.succ H _⟩

theorem Rep.keyEq (H : HeadData V) (j : ℕ) (x : Var s a) (y : Var s b) :
    Rep s T (fun u => key H j (a u) = b u) := by
  apply (ex (D:=fun u v => obj H (digit H j) = v ∧ Graph.Pair (part V) (b u) v (a u)) ((digitEq H j (.here _)).and (pair y.up (.here _) x.up))).congr
  intro u
  simp only [key,NameCode.pair_eq,exists_eq_left']
end
end R5ZHZYCore
