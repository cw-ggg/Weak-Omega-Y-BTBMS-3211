import R5ZHZYPanelTrace
/-! 越过全部核心实切时只查一个共尾子集。 -/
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
variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b} {D : Clock X}
  {B : Tab H (k+1)} {W : X.E → Row H} {F : Rules (k+1)} {a : Old V}

def Cofinal (D : Clock X) (B : Tab H (k+1)) :=
  ∃ P : Old V → Prop, Expressed B P ∧
    (∀ x, P x → ∃ e, before X.code 0 e ∧ D.name e = x) ∧
    ∀ e, before X.code 0 e → ∃ t, before X.code 0 t ∧ e ≤ t ∧ P (D.name t)

theorem of_image (p : Expressed B (fun x => ∃ e, before X.code 0 e ∧ D.name e = x)) :
    Cofinal D B := ⟨_,p,fun _ h => h,fun e h => ⟨e,h,le_rfl,e,h,rfl⟩⟩

theorem of_last (e : X.E) (l : before X.code 0 e) (h : ∀ t, before X.code 0 t → t ≤ e) :
    Cofinal D B := by
  have p : Expressed B (fun x => x = D.name e) :=
    ⟨1,.eq 0 1,fun _ => D.name e,fun _ => Iff.rfl⟩
  exact ⟨_,p,fun _ w => ⟨e,l,w.symm⟩,fun t lt => ⟨e,l,h t lt,rfl⟩⟩

theorem covered (run : X.plan.Runs W) (same : ∀ e, before X.code 0 e → W e = D.rows B e)
    (p : Cofinal D B) : Expressed B (fun x => ∀ e, before X.code 0 e → (W e).take x) := by
  obtain ⟨P,⟨n,g,v,q⟩,real,cof⟩ := p
  let s : Old V → Vec V (n+1) := fun x => Fin.cons x v
  have x : Var s id := ⟨0,fun _ => rfl⟩
  let L := fun y : Old V × Old V => ∃ w, key H 1 y.1 = w ∧
    pack H (spread B) 0 (fun _ => y.2) w
  have r : Rep (push s) (fun _ => spread B) L :=
    Rep.ex ((Rep.keyEq H 1 x.up.up (.here _)).and (packed (Var.here s).up (.here _)))
  have p : Rep (push s) (fun _ => spread B) (fun y => P y.2) := by
    refine (Rep.plug (v:=s ∘ Prod.snd) g ?_).congr fun y => q y.2
    intro i
    cases i using Fin.cases with
    | zero => exact Var.here s
    | succ j => exact (show Var s (fun _ => v j) from ⟨j.succ,fun _ => Fin.cons_succ ..⟩).up
  have h : Rep s (fun _ => spread B) (fun y => ∀ a, P a → L (y,a)) := Rep.all (p.imp r)
  obtain ⟨f,t⟩ := h
  refine ⟨n,f,v,fun y => (t y).trans ?_⟩
  have bit (e) (l : before X.code 0 e) : L (y,D.name e) ↔ (W e).take y := by
    rw [same e l,← row_eq D B e l]
    unfold Schedule.unpack Plan.unpack
    simp only [L,key,D.oracle_at X.layout.stamp,NameCode.pair_eq]
    rfl
  constructor
  · intro get e l
    obtain ⟨w,b,le,a⟩ := cof e l
    have k := (bit w b).mp (get _ a)
    rcases le.eq_or_lt with rfl|lt
    · exact k
    exact (Plan.present run k).1.2 _ lt
  intro h a u
  obtain ⟨e,l,rfl⟩ := real a u
  exact (bit e l).mpr (h e l)
end
end R5ZHZYPanel
