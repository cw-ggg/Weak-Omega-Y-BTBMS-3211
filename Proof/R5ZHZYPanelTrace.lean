import R5ZHZYCore
import R5ZHZYPanelData
/-! 把核心程序的比较和前驱查询专门化到同一个完成表。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZHZYPanel
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle
open OneY.PairPTO.ACA Second R5WDescent R5WRegister R5ZHZYScan R5ZHZYScan.Times
open R5ZHZYCore
open R5ZHZYTrace (Run Tab Rules Expressed spread spread_at)
open R5HighFuse (Vec Form All Tables)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b n r : ℕ}
  {T : Tab H r} {f : Rules r} {z : Old V} {s : Y → Vec V n}

theorem packed {a b : Y → Old V} (u : Var s a) (v : Var s b) :
    Rep s (fun _ => spread T) (fun y => pack H (spread T) 0 (fun _ => a y) (b y)) := by
  refine Rep.any u ?_
  intro j
  exact Rep.ex ((Rep.keyEq H j.val (.here _) u.up).and (Rep.row j (.here _) v.up))

theorem unpack {p : Form 1 1 (n+1)} (v : Vec V n) :
    Expressed T (fun x => p.holds (All V) (pack H (spread T)) (Fin.cons x v)) := by
  let e : Old V → Vec V (n+1) := fun x => Fin.cons x v
  have q : Rep e (fun _ => spread T) (fun y => p.holds (All V) (pack H (spread T)) (e y)) := by
    refine Rep.eval (v:=e) p (Copy.refl e) ?_
    intro B k π w j a b x y
    exact packed x y
  obtain ⟨g,h⟩ := q
  exact ⟨_,g,v,h⟩

theorem window {P : Old V → Prop} (t : Run f z T) (p : Expressed T P) :
    ∀ s, Window s P := by
  intro s
  obtain ⟨a,l⟩ := t.trace p s
  exact ⟨a,fun x m => (l x).trans (and_iff_right m)⟩

theorem on_square (t : Run f z T) {P : Old V → Old V → Prop}
    (p : Expressed T (fun w => ∃ x y, Graph.Pair (part V) w x y ∧ P x y)) : Square V P := by
  intro s
  obtain ⟨u,r⟩ := TestGraphs.product H.model s s
  obtain ⟨g,l⟩ := t.trace p u
  refine ⟨g,fun x y hx hy => ?_⟩
  constructor
  · rintro ⟨w,m,h⟩
    obtain ⟨_,a,b,z,p⟩ := (l _).mp m
    obtain ⟨rfl,rfl⟩ := h.injective z
    exact p
  intro h
  obtain ⟨w,a⟩ := Image.pair H.model x y
  exact ⟨w,(l w).mpr ⟨(r w).mpr ⟨_,hx,_,hy,a⟩,x,y,a,h⟩,a⟩

variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b} {D : Clock X}
  {B : Tab H (k+1)} {W : X.E → Row H} {F : Rules (k+1)} {a : Old V}

theorem row_eq (D : Clock X) (B : Tab H (k+1)) (e) (l : before X.code 0 e) :
    D.unpack (pack H (spread B)) e = D.rows B e := by
  have eq : D.oracle (pack H (spread B)) (X.layout.events.code e) = D.bits B (X.layout.events.code e) := by
    funext x
    apply propext
    rw [D.oracle_at X.layout.stamp,D.bits_at X.layout.stamp B e l]
    constructor
    · rintro ⟨j,q,h,m⟩
      obtain ⟨v,rfl⟩ := key_inj h
      obtain rfl : j = D.block e := Fin.ext v
      exact (spread_at ..).mp m
    exact fun h => ⟨_,_,rfl,(spread_at ..).mpr h⟩
  simp only [Schedule.unpack,Schedule.rows,Plan.unpack,show ∀ x, D.oracle (pack H (spread B)) (X.layout.events.code e) x = D.bits B (X.layout.events.code e) x from congrFun eq]

theorem rank (raw : RawData D z) (run : Run F a B) :
    Square V (fun x y => X.cost.rank x ≤ X.cost.rank y) := by
  let t : Trial X D := ⟨X.startCut,by trivial,pack H (spread B),fun h => ((bottom _ _).not_gt h).elim⟩
  let v := env D z t
  let s : Old V → Vec V 3 := fun w => Fin.cons w v
  let P := fun w => ∃ x y, Graph.Pair (part V) w x y ∧ X.cost.rank x ≤ X.cost.rank y
  have expr : Rep s (fun _ => pack H (spread B)) P := by
    have c : Copy (env D z) s (fun _ => t) := fun i => ⟨i.succ,fun _ => Fin.cons_succ ..⟩
    have x := Var.here s
    have y := Var.here (push s)
    have l := (c.up id).old x
    refine Rep.ex (Rep.ex ((Rep.pair (show Var s id from ⟨0,fun _ => rfl⟩).up.up x.up y).and ?_))
    exact raw.rank.sub ((l.up id).old y)
  obtain ⟨p,h⟩ := expr
  apply on_square run
  obtain ⟨n,g,w,q⟩ := unpack (T:=B) (p:=p) v
  exact ⟨n,g,w,fun x => (q x).trans (h x)⟩

variable (v : X.Done W) (same : ∀ e, before X.code 0 e → W e = D.rows B e)
include v same in
theorem past (raw : RawData D z) (e : X.E) (l : before X.code 0 e) :
    Expressed B (fun x => ∀ t, t < e → (W t).take x) := by
  have m : (D.unpack (pack H (spread B)) (middle X.code)).take = X.mid := by
    rw [row_eq D B _ (by trivial),← same _ (by trivial),v.mid]
  let t : Trial X D := ⟨e,l,pack H (spread B),fun _ => m⟩
  obtain ⟨p,h⟩ := raw.history id 1
  obtain ⟨n,g,w,u⟩ := unpack (T:=B) (p:=p) (env D z t)
  refine ⟨n,g,w,fun x => (u x).trans ((h (t,x)).trans ?_)⟩
  refine forall_congr' fun i => forall_congr' fun lt => ?_
  have q := earlier X.code lt (grows _ l)
  rw [same i q,← row_eq D B i q]; rfl
end
end R5ZHZYPanel
