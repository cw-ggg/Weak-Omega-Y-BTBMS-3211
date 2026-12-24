import R5WChartRead

open OneY.PairPTO.ACA
/-! The first three rows can be executed before the paid carrier is known.
An extension may change the event type and every later table. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WLogic
noncomputable section
variable {U X Y K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {P : Source H n X} {Q : Source H n Y} {D : Five H (n+2)}
  [LinearOrder K]

def vacant (H : HeadData V) (n : ℕ) : Source H n Empty where
  code := Empty.elim
  bound := (num H 0).val
  cover u := iff_of_false ((PacketTower.zero H).choose_spec.2 u) fun ⟨x,_⟩ => x.elim
  key := Empty.elim
  read _ := (Def.constProp H.height False).congr fun z => z.1.elim

theorem copy (Q : Source H n Y) {e : Event P} (h : e ≤ middle P) :
    ∃ f : Event Q, e.val = f.val := by
  rcases cases_event P e with rfl|⟨k,g,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  · exact ⟨first Q,rfl⟩
  · exact ⟨empty Q k g b,rfl⟩
  · exact ⟨middle Q,rfl⟩
  all_goals exact (h.not_gt (by_row _ (by simp [row,middle,paid,last,site,single]))).elim

structure Common (R : Setup (events P D) H n K S) (T : Setup (events Q D) H n K S) : Prop where
  left : R.chart.site = Subtype.val
  right : T.chart.site = Subtype.val
  a : R.grid = D
  b : T.grid = D
  rank : R.p = T.p
  ar : R.A = T.A
  slots : R.slots = T.slots
  raw : ∀ e f, e ≤ middle P → e.val = f.val → R.raw e = T.raw f

namespace Common
variable {R : Setup (events P D) H n K S} {T : Setup (events Q D) H n K S} (h : Common R T)
  {e : Event P} {f : Event Q}
include h

theorem flip : Common T R :=
  ⟨h.right,h.left,h.b,h.a,h.rank.symm,h.ar.symm,h.slots.symm,fun e f l q =>
    (h.raw f e (show f.val ≤ (middle P).val by rw [← q]; exact l) q.symm).symm⟩

theorem tick (q : e.val = f.val) (s) : R.tick e s = T.tick f s := by
  simp only [Setup.tick,Chart.tick,Chart.pos,h.a,h.b,h.left,h.right,q]

theorem previous (l : e ≤ middle P) (q : e.val = f.val) (s) (φ : U → Prop) :
    (∀ u, u < e → φ (R.tick u s)) ↔ ∀ v, v < f → φ (T.tick v s) := by
  constructor
  · intro m v a
    obtain ⟨u,p⟩ := copy P (a.le.trans (show f.val ≤ (middle Q).val by rw [← q]; exact l))
    rw [← h.tick p.symm]
    exact m u (show u.val < e.val by rw [← p,q]; exact a)
  intro m u a
  obtain ⟨v,p⟩ := copy Q (a.le.trans l)
  rw [h.tick p]
  exact m v (show v.val < f.val by rw [← p,← q]; exact a)

theorem base (l : e ≤ middle P) (q : e.val = f.val) (W : Bits V) : R.base W e = T.base W f := by
  have a : R.first = first P := le_antisymm (R.bottom _) (bottom P _)
  have b : T.first = first Q := le_antisymm (T.bottom _) (bottom Q _)
  have m : (e = first P) = (f = first Q) := by
    apply propext
    rw [← Subtype.val_injective.eq_iff,← Subtype.val_injective.eq_iff (a := f),q]
    rfl
  dsimp only [Setup.base]
  rw [h.raw e f l q,a,b,m]
  congr 1
  funext x
  exact propext (and_congr Iff.rfl (h.previous l q _ (fun z => W z x)))

theorem initial (l : e ≤ middle P) (q : e.val = f.val) (W : Bits V) (x : Old V) :
    R.initial W e x ↔ T.initial W f x := by
  have a : R.first = first P := le_antisymm (R.bottom _) (bottom P _)
  have b : T.first = first Q := le_antisymm (T.bottom _) (bottom Q _)
  have m : (e = first P) = (f = first Q) := by
    apply propext
    rw [← Subtype.val_injective.eq_iff,← Subtype.val_injective.eq_iff (a := f),q]
    rfl
  have bad : R.bad = T.bad := by
    funext Z y
    have botEq (A : Raw (Tests V)) (w : letI := numOrder H; KeyDecode.Numbers A) :
        letI := numOrder H; letI := numBot (H := H) w; (⊥ : Num V) = A.zero := rfl
    simp only [Setup.bad,R4Forest.Table.bad,R4Forest.Table.candidate,R.adm,T.adm,
      botEq R.A R.h,botEq T.A T.h,h.ar]
  unfold Setup.initial Ne
  rw [R.hit_eq T h.rank h.ar,h.base l q W,h.raw e f l q,a,b,m,bad]

theorem picked (l : e ≤ middle P) (q : e.val = f.val) (W : Bits V) (x : Old V) :
    R.picked W e x ↔ T.picked W f x := by
  unfold Setup.picked Setup.kept
  simp only [R.hit_eq T h.rank h.ar,h.base l q W,h.tick q]

theorem accept (l : e ≤ middle P) (q : e.val = f.val) (W : Bits V) (a : O H) :
    R.accept W e a ↔ T.accept W f a := by
  unfold Setup.accept Setup.kept Setup.mother
  refine and_congr Iff.rfl (and_congr (h.previous l q _ (fun i => W i (NatPlus.wObj H))) ?_)
  simp only [h.picked l q W,h.raw e f l q,h.slots]

end Common
open R5WClock (Slot)

def stopAt (R : Setup (events P D) H n K S) := R.tick (middle P) (R5WClock.merge H)

theorem through (R : Setup (events P D) H n K S) (e : Event P) (s : Slot H) :
    Levels.Through V (stopAt R) (R.tick e s) ↔ e ≤ middle P := by
  constructor
  · intro a
    apply le_of_not_gt
    intro l
    have lt : Mem V (stopAt R) (R.tick e s) := R.chart.lt R.grid (.inl l)
    rcases a with t|t
    · exact irreflexive H _ (R.grid.grid.2.2.1.2 _ (inside R.grid _) _ t _ lt)
    rw [t] at lt
    exact irreflexive H _ lt
  intro l
  rcases l.eq_or_lt with rfl|t
  · rcases (show s ≤ R5WClock.merge H from le_top).eq_or_lt with rfl|m
    · exact .inr rfl
    exact .inl (R.chart.lt _ (.inr ⟨rfl,m⟩))
  exact .inl (R.chart.lt _ (.inl t))

namespace Common
variable {R : Setup (events P D) H n K S} {T : Setup (events Q D) H n K S} (h : Common R T)
include h

theorem stop_eq : stopAt R = stopAt T := h.tick (e := middle P) (f := middle Q) rfl _

theorem forward (W : Bits V) (i : U) (x : Old V) (t : Levels.Through V (stopAt R) i) :
    R.rule W i x → T.rule W i x := by
  have le {e s} (a : R.tick e s = i) : e ≤ middle P :=
    (through R e s).mp (a.symm ▸ t)
  rintro ⟨e,⟨a,g⟩|⟨a,g⟩|⟨u,a,g,v⟩⟩
  · obtain ⟨f,q⟩ := copy Q (le a)
    exact ⟨f,.inl ⟨(h.tick q _).symm.trans a,(h.initial (le a) q W _).mp g⟩⟩
  · obtain ⟨f,q⟩ := copy Q (le a)
    exact ⟨f,.inr (.inl ⟨(h.tick q _).symm.trans a,(h.picked (le a) q W _).mp g⟩)⟩
  obtain ⟨f,q⟩ := copy Q (le a)
  exact ⟨f,.inr (.inr ⟨u,(h.tick q _).symm.trans a,g,(h.accept (le a) q W _).mp v⟩)⟩

theorem agree {g j : U} (a : R.run g) (b : T.run j) (i : U) (m : Mem V i D.d)
    (t : Levels.Through V (stopAt R) i) (x : Old V) : view V g i x ↔ view V j i x := by
  have y : Valid V R.rule D.d (stopAt R) j := by
    intro z l r u
    have m : Mem V z T.grid.d := by rw [h.b]; exact l
    rw [b _ m (.inl m)]
    exact ⟨h.flip.forward _ _ _ (h.stop_eq ▸ r),h.forward _ _ _ r⟩
  have v : Valid V R.rule D.d D.d g := by rw [← congrArg (fun d : Five H (n+2) => d.d) h.a]; exact a
  have insideR : Mem V (stopAt R) D.d := by rw [← congrArg (fun d : Five H (n+2) => d.d) h.a]; exact inside _ _
  exact coherent H D.grid.2.2.1 (.inr rfl) (.inl insideR) v y m (.inl m) t x

theorem same {g j : U} (a : R.run g) (b : T.run j) {e : Event P} {f : Event Q}
    (l : e ≤ middle P) (q : e.val = f.val) :
    (∀ u, R.kept (view V g) u e ↔ T.kept (view V j) u f) ∧
    R.picked (view V g) e = T.picked (view V j) f := by
  have one (s) (x) : view V g (R.tick e s) x ↔ view V j (T.tick f s) x := by
    rw [← h.tick q]
    have mem : Mem V (R.tick e s) R.grid.d := inside _ _
    rw [h.a] at mem
    exact h.agree a b _ mem ((through _ _ _).mpr l) x
  refine ⟨fun u => one (R5WClock.issue u) _,?_⟩
  funext x
  exact propext ((R.merge_eq a e x).symm.trans ((one _ x).trans (T.merge_eq b f x)))

end Common
end
end R5WChart
