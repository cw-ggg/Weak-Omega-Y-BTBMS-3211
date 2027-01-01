import R5ZHZYPanelTail
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace R5ZHZYPanel
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open R4Forest R5WModelReview R5WChoose OneY.PairPTO.ACA Second R5WDescent R5WRegister R5ZHZYScan R5ZHZYScan.Times
open R5WArrivals (Test lift₁ lift₂)
open R5ZHZYCore (Clock RawData)
open R5ZHZYTrace (Run Tab Rules Expressed)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {M : Bare.Ground V}
  {X : Input M.toHeadData R d u (k+1) b} {D : Clock X}
  {B : Tab M.toHeadData (k+1)} {W : X.E → Row M.toHeadData} {F : Rules (k+1)} {a z : Old V}


omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem old_bound (names : BareRun.Named M.toHeadData) (s : Old V) :
    ∃ q : O M.toHeadData, ∀ y, Mem (part V) (obj M.toHeadData y) s → y < q := by
  let H := M.toHeadData
  by_cases ne : ∃ z, Mem (part V) z s
  case neg => exact ⟨zero H,fun _ m => (ne ⟨_,m⟩).elim⟩
  obtain ⟨g,r,p⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) s ne
  choose d af single using fun i => r.2 _ (NatPlus.mem H i)
  have ad : Admissible H d := ⟨g,r,fun i y =>
    ⟨fun u => (single i y u).symm,fun e => e ▸ af i⟩⟩
  have t : Term {old} (old (V:=V)) := .inl rfl
  let slots : Slots H := {
    atSlot := fun x _ a => obj H a = x
    single := fun _ _ _ _ h j => obj_inj H (h.trans j.symm)
    small := eq_old_def (x:=obj H ∘ Prod.snd) (y:=fun z : (Old V × Num V) × O H => z.1.1) (Term.snd _ _) ((t.fst _).fst _) }
  obtain ⟨q,h⟩ := R5ZHZYCover.Ground.boundSlots M names slots ad
  refine ⟨q,fun y m => ?_⟩
  obtain ⟨i,l⟩ := (p _).mp m
  obtain ⟨j,rfl⟩ := NatPlus.numbers H i (r.domain l)
  exact h j j y (single j _ l)

local notation "H₀" => M.toHeadData

def LastBlock (D : Clock X) (i : Fin (k+1)) :=
  ∀ e, before X.code 0 e → D.block e ≤ i

def Narrow (D : Clock X) := ∃ i, LastBlock D i ∧
    (∃ q, ∀ e, before X.code 0 e → D.block e = i → D.tick e < q) ∧
    (∃ e, before X.code 0 e ∧ D.block e = i) ∧
    ∀ e, before X.code 0 e → ∃ t, before X.code 0 t ∧ e < t

theorem lost (v : X.Done W) (D : Clock X) (i : Fin (k+1)) :
    Def V (up {old} old) (fun z => ∃ e, before X.code 0 e ∧ D.block e = i ∧
      obj H₀ (D.tick e) = z.2 ∧ ¬ (W e).take z.1) := by
  let C := X.layout.events
  let Γ := up {old (V:=V)} (old (V:=V))
  have t : Term {old} (old (V:=V)) := .inl rfl
  let P := fun z : (Old V × Old V) × X.E => ∃ y, (before X.code 0 z.2 ∧ D.block z.2 = i ∧
    D.tick z.2 = y) ∧ (obj H₀ y = z.1.2 ∧ ¬ (W z.2).take z.1.1)
  have d : Def V (up Γ C.code) P := by
    have vis : Def V (up Γ C.code) (fun z => (W z.2).take z.1.1) := by
      apply v.visible.take.comp (fun z : (Old V × Old V) × X.E => (z.2,z.1.1))
      rintro _ (rfl|⟨⟨g,hg⟩,rfl⟩)
      · exact (t.fst _).fst _
      obtain rfl : g = C.code := hg
      exact Term.snd _ _
    refine exOrd ?_
    intro Y Δ π m y l
    exact (D.read i (Prod.snd ∘ π) y (m.term (Term.snd _ _)) l).and
      ((eq_old_def (x:=obj H₀ ∘ y) (y:=fun j => (π j).1.2) l
        (m.term ((Term.snd _ _).fst _))).and (vis.neg.comp π m))
  apply (d.ex C.cover).congr
  intro t
  simp [P,and_assoc]

/-- 最后有实切的块在旧序数中无界时，每个旧窗口都在某个实切稳定。 -/
theorem stabilize (v : X.Done W) (D : Clock X) (gl : Bare.Global H₀ (k+2))
    (i : Fin (k+1)) (last : LastBlock D i)
    (unb : ∀ q, ∃ e, before X.code 0 e ∧ D.block e = i ∧ q ≤ D.tick e)
    (s : Old V) : ∃ t, before X.code 0 t ∧ ∀ x, Mem (part V) x s →
      ((W t).take x ↔ ∀ y, before X.code 0 y → (W y).take x) := by
  let P := fun x y => ∃ e, before X.code 0 e ∧ D.block e = i ∧
    obj H₀ (D.tick e) = y ∧ ¬ (W e).take x
  obtain ⟨u,b⟩ := R5ZHZYL.collectOld gl X.names (P:=P) (lost v D i) s
  obtain ⟨q,h⟩ := old_bound X.names u
  obtain ⟨t,l,a,m⟩ := unb q
  refine ⟨t,l,fun x mx => ⟨fun w y r => ?_,fun f => f _ l⟩⟩
  rcases le_or_gt y t with g|g
  · rcases g.eq_or_lt with rfl|g
    · exact w
    exact (Plan.present v.run w).1.2 _ g
  have i' : D.block y = i := by
    have e := D.lt _ _ l r g
    rw [a] at e
    rcases Prod.Lex.lt_iff.mp e with f | ⟨eq,_⟩
    · exact ((last y r).not_gt f).elim
    exact eq.symm
  by_contra bad
  obtain ⟨_,z,j,c,o,rfl,no⟩ := b x mx ⟨_,y,r,i',rfl,bad⟩
  have k := (h _ z).trans_le m
  have jt : j < t := by
    apply lt_of_not_ge
    intro lt
    rcases lt.eq_or_lt with rfl|lt
    · exact k.false
    have e := D.lt _ _ l c lt
    rw [a,o] at e
    rcases Prod.Lex.lt_iff.mp e with f|⟨_,f⟩
    · exact f.false
    exact k.asymm f
  exact no ((Plan.present v.run w).1.2 _ jt)
end
end R5ZHZYPanel
