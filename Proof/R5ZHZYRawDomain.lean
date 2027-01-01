import R5ZHZYRawData
import R5ZHZYPanel
/-! 将严格早切测试中用到的全码域交给 Panel.of_image。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second R5WDescent R5ZHZYScan R5ZHZYScan.Times
open R5HighFuse (Tables Vec)
open R5ZHZYTrace (Tab Expressed spread)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d : Num V → Num V}
  {u : Num V → Old V} {X : Input H R d u (k+1) b} {D : Clock X}

theorem image (h : BareNames D) (g : Sales D) {B : Tab H (k+1)}
    (m : (D.rows B (middle X.code)).take = X.mid) {e : X.E} (v : before X.code 0 e)
    (l : middle X.code < e) : Expressed B (fun x => ∃ t, before X.code 0 t ∧ D.name t = x) := by
  let t : Trial X D := ⟨e,v,pack H (spread B),fun _ => by rw [R5ZHZYPanel.row_eq D B _ (by trivial),m]⟩
  let s := fun x : Old V => fun _ : Fin 1 => x
  have x : Var s id := ⟨0,fun _ => rfl⟩
  have p := (frontImage D (T:=fun _ => t.S) h x).or (backImage D g (τ:=fun _ : Old V => t) (fun _ => l) x)
  obtain ⟨z,c⟩ := p
  let w : Old V → Vec V 2 := fun x => Fin.cons x (fun _ => z)
  have a : Copy s w id := fun _ => ⟨0,fun _ => rfl⟩
  obtain ⟨f,q⟩ := c id a (varRead ⟨1,fun _ => rfl⟩)
  obtain ⟨n,j,u,r⟩ := R5ZHZYPanel.unpack (T:=B) (p:=f) (fun _ => z)
  refine ⟨n,j,u,fun y => (r y).trans ((q y).trans ?_)⟩
  constructor
  · rintro (⟨a,u,r⟩|⟨_,_,_,_,u,r⟩)
    · exact ⟨a,u.eq_or_lt.elim (fun f => f.symm ▸ (by trivial : before X.code 0 (middle X.code)))
        (fun k => Times.earlier _ k (by trivial)),r⟩
    exact ⟨_,u,r⟩
  rintro ⟨a,u,r⟩
  rcases le_or_gt a (middle X.code) with o|o
  · exact .inl ⟨a,o,r⟩
  rcases cases_cut _ a with rfl|⟨i,h,j,rfl⟩|rfl|⟨x,j,rfl⟩|rfl
  · exact (o.asymm (fm _)).elim
  · exact (o.asymm (high_bare ..)).elim
  · exact o.false.elim
  · exact .inr ⟨_,_,j,x.property,u,r⟩
  exact (Nat.not_lt_zero _ u).elim

variable {M : Bare.Ground V} {Y : Input M.toHeadData R d u (k+1) b} {E : Clock Y} {z : Old V}

theorem of_image (h : BareNames E) (g : Sales E) (m : Middle Y) : R5ZHZYPanel.Finish E z := by
  rintro ⟨_,_,_,_,many⟩ f c B r
  obtain ⟨e,v,l⟩ := many (middle Y.code) (by trivial)
  have p := R5ZHZYCore.start c m r
  exact R5ZHZYPanel.of_image (image h g p.2.mid v l)
end
end R5ZHZYRaw
