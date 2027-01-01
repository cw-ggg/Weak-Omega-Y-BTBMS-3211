import R5ZHZYMRead
/-! 对可见前段逐步匹配。任意两张布局可以在不可见的裸位上采用不同外层戳。 -/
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

structure Valid (X : Input H R d u m b) (W : X.E → Row H) : Prop where
  visible : Plan.Visible X.layout.events W
  run : ∀ e, e ≤ middle X.code → W e = X.plan.next W e

structure Common (X : Input H R d u m b) (Y : Input H R d u n a) : Prop where
  clear : X.Y.clear = Y.Y.clear
  next : ∀ W Z e f, X.cursor e = Y.cursor f → (e = X.startCut ↔ f = Y.startCut) →
    past W e = past Z f → X.plan.next W e = Y.plan.next Z f

theorem Common.flip (p : Common X Y) : Common Y X :=
  ⟨p.clear.symm,fun W Z e f v i a => (p.next Z W f e v.symm i.symm a.symm).symm⟩

theorem Valid.past_eq (v : Valid X W) {e t : X.E} (l : e ≤ middle X.code) (p : Adjacent t e) :
    past W e = W t := by
  have eq (P : Row H → Prop) (anti : ∀ s, s < t → P (W t) → P (W s)) :
      (∀ s, s < e → P (W s)) ↔ P (W t) := by
    refine ⟨fun a => a _ p.1,fun a s m => ?_⟩
    rcases (p.2 s m).eq_or_lt with rfl|b
    · exact a
    exact anti _ b a
  refine congrArg₂ Row.mk (funext fun i => propext (eq (fun r => r.keep i) ?_))
    (funext fun x => propext (eq (fun r => r.take x) ?_))
  · intro s m k
    rw [v.run t (p.1.le.trans l)] at k
    exact ((X.plan.decision W t i).mp k).2.1 _ m
  intro s m r
  rw [v.run t (p.1.le.trans l)] at r
  exact earlier_of_next X.plan W t x r s m

variable {P : X.E → Y.E → Prop}

def MatchAt (X : Input H R d u m b) (Y : Input H R d u n a) (P : X.E → Y.E → Prop)
    (W : X.E → Row H) (Z : Y.E → Row H) (e : X.E) :=
  e < middle X.code → ∃ f, f < middle Y.code ∧ P e f ∧ W e = Z f

theorem match_def (link : Def V (up {X.layout.events.code} Y.layout.events.code) (fun z => P z.1 z.2)) (v : Valid X W) (w : Valid Y Z) :
    Def V {X.layout.events.code} (MatchAt X Y P W Z) := by
  let C := X.layout.events
  let F := Y.layout.events
  let Γ := up {C.code} F.code
  have x : Term {C.code} C.code := .inl rfl
  have e : Term Γ (C.code ∘ Prod.fst) := x.fst _
  have f : Term Γ (F.code ∘ Prod.snd) := Term.snd _ _
  have eq : Def V Γ (fun z => W z.1 = Z z.2) := by
    have r := Plan.uniform (Γ:=Γ) v.visible
    have t := Plan.uniform (Γ:=Γ) w.visible
    have pair := (r.keep Prod.fst (Map.fst Γ mark) (fun z => z.1.1) Prod.snd (e.fst _) (Term.snd _ _)).iff
      (t.keep Prod.fst (Map.fst Γ mark) (fun z => z.1.2) Prod.snd (f.fst _) (Term.snd _ _))
    have take := (r.take Prod.fst (Map.fst Γ old) (fun z => z.1.1) Prod.snd (e.fst _) (Term.snd _ _)).iff
      (t.take Prod.fst (Map.fst Γ old) (fun z => z.1.2) Prod.snd (f.fst _) (Term.snd _ _))
    refine ((pair.all (bounded H)).and (take.all (olds H))).congr ?_
    intro z
    constructor
    · rintro ⟨a,b⟩
      exact congrArg₂ Row.mk (funext fun i => propext (a i)) (funext fun x => propext (b x))
    intro h
    simp [h]
  exact (before_def X.layout (g:=id) x).imp
    (((before_def Y.layout (g:=Prod.snd) f).and (link.and eq)).ex F.cover)

theorem relate (p : Common X Y)
    (link : Def V (up {X.layout.events.code} Y.layout.events.code) (fun z => P z.1 z.2))
    (firsts : P X.startCut Y.startCut)
    (sound : ∀ {e f}, P e f → Linked X.code Y.code e f)
    (step : ∀ {t e u}, P t u → e < middle X.code → u < middle Y.code → Adjacent t e →
      ∃ f, Adjacent u f ∧ f < middle Y.code ∧ P e f)
    (v : Valid X W) (w : Valid Y Z) :
    ∀ e, MatchAt X Y P W Z e := by
  apply X.layout.stamp.induction H (match_def link v w)
  intro e ih l
  by_cases b : e = X.startCut
  · subst e
    have q := (Align.init (c:=X.code) (d:=Y.code)).link X.h p.clear
    refine ⟨_,fm _,firsts,?_⟩
    rw [v.run _ l.le,w.run _ (fm _).le]
    apply p.next _ _ _ _ (q.cursor p.clear X.layout Y.layout X.rising Y.rising l (fm _)) (iff_of_true rfl rfl)
    change past W X.plan.first = past Z Y.plan.first
    rw [past_first,past_first]
  obtain ⟨t,s⟩ := previous X.h l b
  obtain ⟨u,g,k,m⟩ := ih _ s.1 (s.1.trans l)
  obtain ⟨f,z,y,r⟩ := step k l g s
  refine ⟨f,y,r,?_⟩
  rw [v.run _ l.le,w.run _ y.le]
  apply p.next _ _ _ _ ((sound r).cursor p.clear X.layout Y.layout X.rising Y.rising l y)
    (iff_of_false b ((bottom _ u).trans_lt z.1).ne')
  rw [v.past_eq l.le s,w.past_eq y.le z,m]

/-- 每个严格早于中切的行值在另一表的严格前段也出现。 -/
theorem matchAt (p : Common X Y) (v : Valid X W) (w : Valid Y Z) :
    ∀ e, MatchAt X Y (Linked X.code Y.code) W Z e := by
  have x : Term {X.layout.events.code} X.layout.events.code := .inl rfl
  exact relate p (link_def X.layout Y.layout (g:=Prod.fst) (j:=Prod.snd) p.clear
    (x.fst _) (Term.snd _ _)) (.inl ⟨rfl,rfl⟩) (fun v => v)
    (fun k => k.advance X.h p.clear) v w

theorem common_past (p : Common X Y) (v : Valid X W) (w : Valid Y Z) :
    past W (middle X.code) = past Z (middle Y.code) := by
  have q (P : Row H → Prop) : (∀ e, e < middle X.code → P (W e)) ↔
      ∀ f, f < middle Y.code → P (Z f) := by
    constructor
    · intro h f l
      obtain ⟨e,b,_,r⟩ := matchAt p.flip w v f l
      rw [r]; exact h e b
    intro h e l
    obtain ⟨f,b,_,r⟩ := matchAt p v w e l
    rw [r]; exact h f b
  exact congrArg₂ Row.mk (funext fun i => propext (q (fun r => r.keep i)))
    (funext fun x => propext (q (fun r => r.take x)))

/-- 任意布局和任意块数。比较整行，包括保留位与选位。 -/
theorem common_middle (p : Common X Y) (v : Valid X W) (w : Valid Y Z) :
    W (middle X.code) = Z (middle Y.code) := by
  rw [v.run _ le_rfl,w.run _ le_rfl]
  refine p.next _ _ _ _ ?_ (iff_of_false (fm _).ne' (fm _).ne') (common_past p v w)
  exact (funext (X.layout.middle_cut X.rising)).trans
    (p.clear.trans (funext (Y.layout.middle_cut Y.rising)).symm)

end
end R5ZHZYM
