import R5ZHZYScanCursor
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
open R5WRegister
namespace Plan
variable {C : Events V E} {W : E → Row H} {P : Plan H A E K S}

structure Visible (C : Events V E) (W : E → Row H) : Prop where
  keep : Def V (up {C.code} mark) (fun z => (W z.1).keep z.2)
  take : Def V (up {C.code} old) (fun z => (W z.1).take z.2)

variable (vis : Visible C W)
include vis

theorem Visible.atCut (e : E) : Def V {old} (W e).take := by
  apply vis.take.comp (fun x => (e,x))
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact .inl rfl
  obtain rfl : j = C.code := h
  exact Term.const (C.code e)

theorem Visible.small (a : O H) : Def V {C.code} (fun e => (W e).keep a) := by
  apply vis.keep.comp (fun e => (e,a))
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact Term.const (mark a)
  obtain rfl : j = C.code := h
  exact .inl rfl

theorem Visible.table (w : TableData C P.raw) : TableData C (P.T W) := by
  let Γ := up {C.code} (old (V := V))
  have t : Term {C.code} C.code := .inl rfl
  have f : Def V {C.code} (fun e => e = P.first) :=
    (C.le (g := id) (h := fun _ => P.first) t (Term.const _)).congr fun _ =>
      ⟨fun l => le_antisymm l (P.bottom _),Eq.le⟩
  have b : Def V (up Γ C.code) (fun z => (W z.2).take z.1.2) := by
    apply vis.take.comp (fun z : (E × Old V) × E => (z.2,z.1.2))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    obtain rfl : j = C.code := h
    exact Term.snd _ _
  have l := (C.le (g := fun z : (E × Old V) × E => z.1.1) (h := Prod.snd)
    ((t.fst old).fst C.code) (Term.snd _ _)).neg.congr fun _ => not_le
  refine ⟨(((f.fst old).imp w.member).and ((l.imp b).all C.cover)).and
    ((f.fst old).imp (Def.or ?_ (exOrd ?_))),w.label,w.less⟩
  · exact ((Eval.of_term mark_inj (Term.const (mark (tag (↑(zero H) : Label H)))) :
      Eval V Γ mark (fun _ => tag (↑(zero H) : Label H))).bind (bounded H) w.label).congr
      fun z => (strict_tag H).injective.eq_iff (a := (P.raw z.1).name z.2) (b := ↑(zero H))
  intro Y Δ π m a v
  refine Def.and ?_ (((old_tag (a := a) v).bind (bounded H) (w.label.comp π m)).congr
      fun z => (strict_tag H).injective.eq_iff (a := (P.raw (π z).1).name (π z).2) (b := ↑(a z)))
  apply vis.keep.comp (fun z => ((π z).1,a z))
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact v
  obtain rfl : j = C.code := h
  exact m.term (t.fst _)

omit vis in
theorem unique (stamp : Stamped C) {W' : E → Row H} (p : Visible C W) (q : Visible C W')
    (r : P.Runs W) (s : P.Runs W') : W = W' := by
  have cmp : Def V {C.code} (fun e => W e = W' e) := by
    refine (((p.keep.iff q.keep).all (bounded H)).and ((p.take.iff q.take).all (olds H))).congr ?_
    intro e
    constructor
    · rintro ⟨f,g⟩
      exact congrArg₂ Row.mk (funext fun a => propext (f a)) (funext fun x => propext (g x))
    intro l
    simp [l]
  exact funext (stamp.induction H cmp fun e ih => (r e).trans ((P.causal W e ih).trans (s e).symm))
end Plan
end
end R5ZHZYScan
