import R5HighLedgerTransfer
import R5HighPriceBands

/-! 用实际的纯塔标定价格字母。顶字等价在原物理行上成立，截短至任意有效定价长度。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighLedger
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA
open R5WPrices
open R5WKeys (Parts Complete TextOrder lengthAt expr text)
open R5WInternal (cap)
open R5HighPrice (Table)
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d K n : ℕ} {D : R5WCode.Decoder d} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : Parts H A J} {F : Alphabet A C} {q : TextOrder R H A} {x : Old V}

/-- 标定只用到纯塔的权，既不涉及段秩，也不要求一整套选择程序。 -/
def Calibrated (q : TextOrder R H A) (F : Alphabet A C) (x : Old V) :=
  ∀ j, F.cap j = q.weight x (tapeCap R (baseAt R H x) j)

theorem calibrated (s : Sound R D) (names : BareRun.Named H) (t : Trim q (pureZero s names) C)
    (x : Old V) : Calibrated q t.alpha x := by
  intro j
  rw [t.cap_eq]
  exact (cap_equal s names q x _ j).symm

variable (s : Sound R D) (c : Complete R q P) (a : Calibrated q F x)

include s in
/-- 与纯塔的首差不依赖已冻结名字的排序。纯塔上第二坐标只可能为零或物理列号的后继。 -/
theorem below_cap (q : TextOrder R H A) (x : Old V) {i : Num V} {k : ℕ}
    (lt : Tests V (indexOf D.compare.program) i (cap R (baseAt R H x) k)) :
    q.weight x (expr R i) < q.weight x (tapeCap R (baseAt R H x) k) := by
  obtain ⟨j,h,pre,step⟩ := (s.base _ _).1.1 lt
  apply (q.cmp ..).mpr
  refine ⟨j,fun u hu => ?_,?_⟩
  · have b := hu.trans_le (step.elim Eq.le fun w => w.1.le)
    rw [text,text,if_pos b,if_pos (hu.trans h),pre _ hu]
  rw [text,text,if_pos h]
  rcases step with e|⟨e,diff⟩
  · rw [if_neg e.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos e,WithBot.coe_lt_coe]
  apply Prod.Lex.lt_iff.mpr
  left
  apply Prod.Lex.lt_iff.mpr
  rcases diff with d|⟨eq,d⟩
  · exact .inl d
  have up : baseAt R H x < R.right (R5WInternal.get R (tapeCap R (baseAt R H x) k) j) := by
    have e' := cap_tokens s (baseAt R H x) R.zero k j h
    rcases e' with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
    · rw [a,R.right_pair] at d; exact ((R5WBlocks.zero_le R _).not_gt d).elim
    · rw [a,R.right_pair] at d; exact ((R5WBlocks.zero_le R _).not_gt d).elim
    rw [a,R.right_pair,R5WBlocks.lt_next]
  exact .inr ⟨eq,move_up s up d⟩

include s c a in
theorem lower (i : Num V) : F.cap 0 ≤ P.height x i := by
  rw [a 0,c.top]
  refine le_of_not_gt fun h => ?_
  obtain ⟨j,_,lt⟩ := (q.cmp ..).mp h
  have z := (s.base R.zero R.zero).2.2.2.1.mp rfl
  change _ < text R H x (expr R R.zero) j at lt
  rw [text,text,z,if_neg (R5WBlocks.zero_le R _).not_gt] at lt
  exact (not_lt_of_ge bot_le) lt

include s c a in
theorem Line.entry {k m : ℕ} (l : Line R D k m (baseAt R H x) (col R H x))
    {i : Num V} (hi : i < lengthAt R H x) :
    P.height x i ≤ F.cap k ∧
    (P.height x i = F.cap k ↔ val R (col R H x) i = cap R (baseAt R H x) k) := by
  rw [a k,c.top]
  change q.weight x (expr R (val R (col R H x) i)) ≤ _ ∧
    (q.weight x (expr R (val R (col R H x) i)) = _ ↔ _)
  have eq (e : val R (col R H x) i = cap R (baseAt R H x) k) :
      q.weight x (expr R (val R (col R H x) i)) = q.weight x (tapeCap R (baseAt R H x) k) := by
    rw [e]
  rcases l.1 i hi with lt|e
  · have u := below_cap s q x lt
    exact ⟨u.le,fun w => (u.ne w).elim,eq⟩
  exact ⟨(eq e).le,fun _ => e,eq⟩

include s c a in
theorem Line.bounds {k m : ℕ} (l : Line R D k m (baseAt R H x) (col R H x))
    {i : Num V} (hi : i < lengthAt R H x) : P.height x i ∈ Set.Icc (F.cap 0) (F.cap k) :=
  ⟨lower s c a i,(l.entry s c a hi).1⟩

include s c a in
theorem Line.no_extra {k m : ℕ} (l : Line R D k m (baseAt R H x) (col R H x))
    (f : Fin (m+1) → Num V) (inc : StrictMono f)
    (hit : ∀ j, f j < lengthAt R H x ∧ P.height x (f j) = F.cap k) : False := by
  apply l.2.reject R f inc
  exact fun j => ⟨(hit j).1,(l.entry s c a (hit j).1).2.mp (hit j).2⟩

include s c a in
theorem Line.price (T : Table R D P F K n) (le : T.len x ≤ lengthAt R H x)
    (r : Reads R D (col R H x) (P.height x) (T.len x))
    (l : Line R D (K+1) (n+1) (baseAt R H x) (col R H x)) : T.Row x := by
  refine ⟨r,fun _ hi => l.bounds s c a (hi.trans_le le),?_⟩
  intro f inc hit
  exact l.no_extra s c a f inc fun j => ⟨(hit j).1.trans_le le,(hit j).2⟩

section
variable {B : HeadClock.OldDef.Base} [LinearOrder (Num B.V)] [Zero (Num B.V)]
  {M : RawModel (Tests B.V)} {parts : Parts B.H A J} {txt : TextOrder M B.H A}
  {u f : Old B.V} {z : Num B.V}

/-- 旧降列终词上的实际行。即使表长截短，顶字检查仍在整行完成。 -/
theorem physical (h : R5HighUp.Checks B (K+1) n) (sound : Sound M D)
    (complete : Complete M txt parts) (cal : Calibrated txt F u) (T : Table M D parts F K n)
    (load : R5WFreeze.Load M B.H u z f) (v : R5WCrossStep.Valid M z)
    (e : R5HighUp.terminal (K+1) n (Tests B.V) (M.left z))
    (le : T.len u ≤ lengthAt M B.H u)
    (r : Reads M D (col M B.H u) (parts.height u) (T.len u)) : T.Row u :=
  (loaded D M T.names h load v e).price sound complete cal T le r

/-- 取实际截尾字母表，已登记名字给出行比较时的入口。 -/
theorem physicalLogged (h : R5HighUp.Checks B (K+1) n) (sound : Sound M D)
    (complete : Complete M txt parts) (names : BareRun.Named B.H)
    (t : Trim txt (pureZero sound names) C) (T : Table M D parts t.alpha K n)
    (load : R5WFreeze.Load M B.H u z f) (v : R5WCrossStep.Valid M z)
    (e : R5HighUp.terminal (K+1) n (Tests B.V) (M.left z))
    (ord : Ordered M B.H u)
    (log : ∀ i < lengthAt M B.H u, Logged M B.H u (val M (col M B.H u) i))
    (le : T.len u ≤ lengthAt M B.H u) : T.Row u :=
  physical h sound complete (calibrated sound names t u) T load v e le
    ((read sound complete ord log).short le)
end
end
end R5HighLedger
