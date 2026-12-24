import R5WWindowsRecover
import R5WArrivals

/-! 逐个真实采样切取旧的完整落选集，不假定它们有旧函数图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}
  {p : Num V → Set.Iio t} {Q : Num V → Old V → Prop}

def Losses (b : Old V) (Q : Num V → Old V → Prop) (d : Num V → Old V) :=
  ∀ i y, Mem (part V) y (d i) ↔ Mem (part V) y b ∧ ¬ Q i y

theorem rows (names : BareRun.Named M.toHeadData)
    (read : Def V (up {nat} old) (fun z => Q z.1 z.2))
    (anti : letI := numOrder M.toHeadData; ∀ i j, i ≤ j → ∀ y, Q j y → Q i y)
    (b : Old V) (oldRows : ∀ i, Window b (Q i)) :
    ∃ d w, Losses b Q d ∧ Eval V {nat} old d ∧
      (letI := numOrder M.toHeadData; ∀ i j, i ≤ j → Sub (d i) (d j)) ∧ ∀ i, Mem (part V) (d i) w := by
  let H := M.toHeadData
  let L := fun i (x : Old V) => ∀ y, Mem (part V) y x ↔ Mem (part V) y b ∧ ¬ Q i y
  have each (i) : ∃ x, L i x := by
    obtain ⟨s,h⟩ := oldRows i
    obtain ⟨x,f⟩ := H.model.separate (.neg (bel 0 6)) (.neg (.mem _ _))
      (by simp [bel,Formula.free]) (update (fun _ => b) 6 s) (fun _ _ => False)
    simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at f
    exact ⟨x,fun y => (f y).trans (and_congr_right fun m => not_congr (h _ m))⟩
  choose d h using each
  have ev : Eval V {nat} old d := by
    have a : Term {nat} (nat (V := V)) := .inl rfl
    have q : Def V (up {nat} old) (fun z => L z.1 z.2) := by
      refine HullTriangle.allOld H ?_
      intro X Γ π m y p
      refine (Def.mem p (m.term (Term.snd _ _))).iff ((Def.mem p (Term.const _)).and (Def.neg ?_))
      apply read.comp (fun z => ((π z).1,y z))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact p
      obtain rfl : j = nat := hj
      exact m.term (a.fst old)
    exact q.congr fun z => ⟨fun r => Image.ext H.model fun y => (h z.1 y).trans (r y).symm,
      fun e => (show d z.1 = z.2 from e) ▸ h z.1⟩
  obtain ⟨w,k⟩ := R4ReverseRecursion.collect M names (fun i x => d i = x) ev (fun _ => ⟨_,rfl⟩)
  refine ⟨d,w,h,ev,fun i j l y m => ?_,fun i => ?_⟩
  · obtain ⟨my,no⟩ := (h i y).mp m
    exact (h j y).mpr ⟨my,mt (anti _ _ l y) no⟩
  obtain ⟨_,m,rfl⟩ := k i
  exact m

/-- 可保留任意晚的行。初次收集而来的旧集可以随意缩小。 -/
def ThinRows (H : HeadData V) (Q : Num V → Old V → Prop) :=
  ∀ b d u, Losses b Q d → (∀ i, Mem (part V) (d i) u) →
    ∃ w, Sub w u ∧ Often H d w ∧ MinimalOnSets (Split b w)

theorem lift_loss (run : P.run g) (ne : Nonempty (Set.Iio t)) (cof : Cofinal M.toHeadData p)
    {d : Num V → Old V} {b : Old V} (e : Losses b (Bit P g p) d)
    (q : Window b (fun y => ¬∃ i, Mem (part V) y (d i))) : Window b (P.actual (view V g) t).member := by
  letI := numOrder M.toHeadData
  obtain ⟨v,h⟩ := q
  refine ⟨v,fun y my => (h _ my).trans ?_⟩
  constructor
  · intro no
    obtain ⟨i,l⟩ := bit_limit run ne cof y
    exact (l i le_rfl).mp (Classical.byContradiction fun z => no ⟨i,(e i y).mpr ⟨my,z⟩⟩)
  rintro a ⟨i,k⟩
  exact ((e i y).mp k).2 ((P.inter run t ne y).mp a _ (p i).property)

theorem sample (run : P.run g) (ne : Nonempty (Set.Iio t))
    (mono : letI := numOrder M.toHeadData; Monotone p) (read : ReadableAt D p)
    (cof : Cofinal M.toHeadData p) (seen : ∀ i, SeenAt P g (p i).val)
    (thin : ThinRows M.toHeadData (Bit P g p)) : ∀ b, Window b (P.actual (view V g) t).member := by
  letI := numOrder M.toHeadData
  intro b
  obtain ⟨d,u,e,f,r,m⟩ := rows P.names (bit_def P g read)
    (fun i j l y => prior_pick M P run (mono l) y) b (fun i => seen i b)
  obtain ⟨w,_,o,s⟩ := thin b d u e m
  exact lift_loss run ne cof e (recover P.names f r b w o s)

/-- 兼容旧输入。新选项只检查无时标的完整行。 -/
def Ready (P : Setup (events F D) M.toHeadData n K S) (g : U) (p : Num V → Set.Iio t) :=
  LocalSource P g p ∨ ((letI := numOrder M.toHeadData; Monotone p) ∧ ThinRows M.toHeadData (Bit P g p))

theorem resolve (run : P.run g) (ne : Nonempty (Set.Iio t)) (read : ReadableAt D p)
    (cof : Cofinal M.toHeadData p) (seen : ∀ i, SeenAt P g (p i).val) (s : Ready P g p) :
    ∀ b, Window b (P.actual (view V g) t).member :=
  s.elim (via run ne read cof) (fun h => sample run ne h.1 read cof seen h.2)
end R5WWindows
