import R5HighLevelsKey
import R5HighChoiceTie
import R5WLetterRowsReal

/-! 物理字母的旧式。先匹配任意旧记录和内部偏移所表示的余带，再以目录编号取最小代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
namespace R5HighLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5WDescent
open R5HighLevels R5WKeys R5HighUp R5WPrices
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X : Ty} {v : Layout X} {i j k l : Fn X N} {x y b : Fn X U}

theorem sameTape (a : At v x) (c : At v y) (h : Calc v i) (g : Calc v j)
    (u : Calc v k) (w : Calc v l) : Read v (fun m t =>
      tapeAt m.R m.B.H (x m t) (i m t) (j m t) = tapeAt m.R m.B.H (y m t) (k m t) (l m t)) := by
  have r := Calc.var (snd v nat)
  have p := sum (g.fst nat) r
  have q := sum (w.fst nat) r
  have s := glyphs (a.fst nat) (c.fst nat) (readGet (h.fst nat) p) (readGet (u.fst nat) q)
  exact Cmp.same (f:=fun m t => tapeAt m.R m.B.H (x m t) (i m t) (j m t))
    (g:=fun m t => tapeAt m.R m.B.H (y m t) (k m t) (l m t))
    (s.pad (p.lt (Calc.apply (R5WInternal.len_pr Raw.PR.id) (h.fst nat)))
      (q.lt (Calc.apply (R5WInternal.len_pr Raw.PR.id) (u.fst nat))))

theorem pairRead (a : At v x) (h : IsN v i) (c : At v b) : Read v (fun m t =>
    NameCode.pair m.B.H (x m t) (OldInduction.old m.B.H (i m t)) = b m t) := by
  obtain ⟨s,p⟩ := a
  obtain ⟨u,q⟩ := h
  obtain ⟨w,g⟩ := c
  intro K r
  refine ⟨R5HighActive.pairAt s u w,fun m J t => (R5HighActive.pairAt_eval s u w).trans ?_⟩
  rw [p,q,g]; rfl

theorem presents (a : At v x) (h : Calc v i) (g : Calc v j) (c : At v b) : Read v (fun m t =>
    Presents m.R m.B.H (tapeAt m.R m.B.H (x m t) (i m t) (j m t)) (b m t)) := by
  unfold Presents
  refine Read.exU (Read.exN (Read.exN ?_))
  have s := ((snd v old).fst nat).fst nat
  have u := Calc.var ((snd (extend v old) nat).fst nat)
  have w := Calc.var (snd (extend (extend v old) nat) nat)
  refine Read.and ?_ (sameTape s (((a.fst old).fst nat).fst nat) u w
    (((h.fst old).fst nat).fst nat) (((g.fst old).fst nat).fst nat))
  exact (u.pair w).bind (p:=fun m t z => NameCode.pair m.B.H t.1.1.2
    (OldInduction.old m.B.H z) = b m t.1.1.1)
    (pairRead (s.fst nat) (snd _ nat) ((((c.fst old).fst nat).fst nat).fst nat))

theorem precedes (a : At v x) (c : At v y) : Read v (fun m t =>
    R5HighChoice.precedes m.B (x m t) (y m t)) := by
  obtain ⟨s,p⟩ := a
  obtain ⟨u,q⟩ := c
  intro K r
  obtain ⟨f,h⟩ := pureCode K r (R5HighChoice.precedes_def s u)
  exact ⟨f,fun m J t => (h J _).trans (by simp only [p,q])⟩

def First (m : World) (x : U m) (i j : N m) (y : U m) :=
  let u := tapeAt m.R m.B.H x i j
  Presents m.R m.B.H u y ∧ ¬∃ z, Presents m.R m.B.H u z ∧ ¬R5HighChoice.precedes m.B y z

theorem firstRead (a : At v x) (h : Calc v i) (g : Calc v j) (c : At v b) : Read v (fun m t =>
    First m (x m t) (i m t) (j m t) (b m t)) := by
  unfold First
  exact (presents a h g c).and (Read.exU (p:=fun m t z =>
    Presents m.R m.B.H (tapeAt m.R m.B.H (x m t) (i m t) (j m t)) z ∧
    ¬R5HighChoice.precedes m.B (b m t) z)
    ((presents (a.fst old) (h.fst old) (g.fst old) (snd _ old)).and
      (precedes (c.fst old) (snd _ old)).neg)).neg

abbrev Input : Ty := fun m => U m × N m × U m × Env m.B
def slots : Layout Input := fun m t => t.1 ::: nat m t.2.1 ::: t.2.2.1 ::: t.2.2.2

theorem lookup (d : ℕ) : Read slots (fun m t => First m t.2.2.1
    (rise m.R (R5WFreeze.address m.R m.B.H t.2.2.1) t.2.1) (span m.B.H d) t.1) := by
  have a : At slots (fun _ t => t.2.2.1) := ⟨2,fun _ _ => rfl⟩
  refine firstRead a (rises a (Calc.var ⟨1,fun _ _ => rfl⟩)) ?_ ⟨0,fun _ _ => rfl⟩
  have k := Calc.apply (R5WLetterRows.lit_pr (6*d)) (Calc.zero slots)
  exact Read.congr k fun m _ => by simp only [span,R5WLetterRows.lit_num m.R m.e.X.names]

def letter (K r d : ℕ) : Code K r := (lookup d K r).choose

variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)]

def Onto (e : Entry B.H K n z) := ∀ x, ∃ r i, e.order.weight r i = x

def Reads (e : Entry B.H K n z) {C : Type} [LinearOrder C]
    (trim : Trim e.order (pureZero e.sound e.X.names) C) (b : Letters e.split trim.alpha) :=
  ∀ {r : ℕ} {I : Oracle K r B} (d : ℕ) (x : Obj B) (i : Num B.V) (y : Obj B) (v : Env B),
    (letter K r d).eval I (y ::: num B i ::: x ::: v) ↔
      b.code (trim.alpha.strip d (e.split.height x i)) = y
end
end R5HighLetters
