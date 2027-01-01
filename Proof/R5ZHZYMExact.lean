import R5ZHZYMCompare
/-! 具备裸切戳图时，逐位对齐左右裸切。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R5ZHZYM
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WRegister R5WFreeze R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYFront R5ZHZYScan R5ZHZYScan.Times
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {m b n a : ℕ}
  {d : Num V → Num V} {u : Num V → Old V}
  {X : Input H R d u m b} {Y : Input H R d u n a}
  {W : X.E → Row H} {Z : Y.E → Row H}

variable (F : Chart X.code) (G : Chart Y.code)
    (h : X.layout = F.layout) (j : Y.layout = G.layout)
include h j

theorem align_def : Def V (up {X.layout.events.code} Y.layout.events.code)
    (fun z => Align X.code Y.code z.1 z.2) := by
  rw [h,j]
  let Γ := up {F.code} G.code
  let T := X.E × Y.E
  have x : Term {F.code} F.code := .inl rfl
  have i : Eval V (up Γ nat) mark (fun z => HeadClock.cast H z.2) :=
    eq_mark (x:=fun z : (T × Num V) × O H => HeadClock.cast H z.1.2) (y:=Prod.snd)
      ((Term.snd _ _).fst _) (Term.snd _ _)
  have longer : Def V (up Γ nat) (fun z => R5WChart.Longer H z.2) :=
    Def.mem (Term.const (num H 1).val) (Term.snd _ _)
  have sides : Def V (up Γ nat) (fun z => ∃ s,
      F.stamp (bareAt H z.2 s) = F.code z.1.1 ∧ G.stamp (bareAt H z.2 s) = G.code z.1.2) := by
    refine Def.any H.height fun s => ?_
    exact (F.empty s Prod.snd _ i ((x.fst _).fst _)).and
      (G.empty s Prod.snd _ i ((Term.snd _ _).fst _))
  have init := (first_def F.layout (g:=Prod.fst) (x.fst G.code)).and
    (first_def G.layout (g:=Prod.snd) (Term.snd _ _))
  apply (init.or ((longer.and sides).ex (numbers H))).congr
  rintro ⟨e,f⟩
  constructor
  · rintro (⟨r,t⟩|⟨k,l,s,r,t⟩)
    · change e = first X.code at r
      change f = first Y.code at t
      subst e f
      exact .init
    change R5WChart.Longer H k at l
    obtain rfl : bare X.code k l s = e := F.injective r
    obtain rfl : bare Y.code k l s = f := G.injective t
    exact .pair k l s
  intro q
  change Align X.code Y.code e f at q
  cases q with
  | init => exact .inl ⟨rfl,rfl⟩
  | pair k l s => exact .inr ⟨k,l,s,rfl,rfl⟩

theorem exact_bare (p : Common X Y) (v : Valid X W) (w : Valid Y Z) :
    readBare X.code W = readBare Y.code Z := by
  have z := relate (P:=Align X.code Y.code) p (align_def F G h j) .init
    (fun t => t.link X.h p.clear) (by
      intro t e u r l _ m
      obtain ⟨f,q⟩ := Align.copy Y.code l
      exact ⟨f,r.adj q m,q.flip.below,q⟩) v w
  funext k a s
  obtain ⟨f,_,q,r⟩ := z _ (high_bare X.code k a s)
  obtain rfl := q.same (.pair ..)
  exact r
end
end R5ZHZYM
