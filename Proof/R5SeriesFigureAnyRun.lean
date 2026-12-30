import R5SeriesFigureAnyScan

/-! 从实际原始输入识别全部标准双裸头后缀。两方向均不计算弱展开。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.All
open BTBMS (Forest)
open R5PointAnchor (code)
open R5Translator (EqualRank)
variable {K j i N n m r : ℕ} {p q : Data} {x : Forest} {s : List ℕ}

def checkB (x : Forest) : Test := fun i y => decide
  ((R4Validity.enc x).columns.take i = (R4Validity.enc y).columns.take i)

def checkY (s : List ℕ) : Test := fun i y => decide (s.take (i+2) = decode (Project.cutB y i))

def accept (x : Forest) := decide (run (tierB x) x.cols.length (checkB x) = some x)

def toWeak (x : Forest) := if accept x then some (decode x) else none

def toOrdinary (s : List ℕ) : Option Forest := do
  let x ← run (tierY s) (s.length-2) (checkY s)
  if s = decode x then some x else none

theorem matchB (K : ℕ) (p : Data) : Matches K p (checkB p.2) := by
  intro i q l g;exact decide_eq_true_iff

theorem matchY (a : Good K p) : Matches K p (checkY p.1) := by
  intro i q l g
  have h : decode (Project.cutB q.2 i) = (cut q i).1 := decode_eq (g.pre l)
  rw [checkY,decide_eq_true_eq,h,← cols_cut,← cols_cut]
  exact ⟨fun e => congrArg cols ((a.pre l).of_word (g.pre l) e),
    fun e => congrArg Prod.fst ((a.pre l).of_cols (g.pre l) e)⟩

theorem Double.tier (a : Double K x) : tierB x = K := by
  have t := (good_seed K 0).tier.2
  rw [tierB,← List.getElem?_take_of_lt (by decide : 1 < 3),a.base]
  rw [tierB,← List.getElem?_take_of_lt (by decide : 1 < 3),(double (good_seed K 0)).base] at t
  exact t

theorem Double.generate (a : Double K x) : Good K (decode x,x) := by
  obtain ⟨s,g⟩ := sound (complete (q:=([],x)) a (matchB K ([],x)))
  have e : decode x = s := decode_eq g
  rw [e];exact g

theorem Double.public (a : Double K x) (l : 2 ≤ i) (v : i < x.cols.length) :
    first x i < i ∧ Public (first x i) ∧ Public (Digit.parent x i) ∧ Digit.parent x i ≤ first x i := by
  obtain ⟨b,c,d,e,_⟩ := column a.generate l (by rw [Nest.Floor.wide];exact v)
  exact ⟨b,c,d,e⟩

theorem ordinary_iff (x : Forest) (K : ℕ) : Double K x ↔ ∃ s, Good K (s,x) :=
  ⟨fun a => ⟨_,a.generate⟩,fun ⟨_,a⟩ => double a⟩

theorem accept_iff (x : Forest) : accept x = true ↔ ∃ K, Double K x := by
  rw [accept,decide_eq_true_eq]
  refine ⟨fun e => ⟨_,(ordinary_iff _ _).mpr (sound e)⟩,?_⟩
  rintro ⟨K,d⟩
  rw [d.tier,← show width ([],x) = x.cols.length from Nest.Floor.wide _]
  exact complete (q:=([],x)) d (matchB K ([],x))

theorem pair (a : Good K p) : toOrdinary p.1 = some p.2 ∧ toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := by
  have d := double a
  refine ⟨?_,?_,a.rank⟩
  · simp [toOrdinary,a.tier.1,a.len,complete d (matchY a),decode_eq a]
  rw [toWeak,if_pos ((accept_iff _).mpr ⟨K,d⟩),decode_eq a]

theorem graph (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ ∃ K, Good K (s,x) := by
  refine ⟨fun h => ?_,fun ⟨_,g⟩ => (pair g).1⟩
  obtain ⟨z,e,t⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,a⟩ := sound e
  have v : decode z = y := decode_eq a
  simp only [v,ite_eq_iff,Option.some.injEq,reduceCtorEq,and_false,or_false] at t
  obtain ⟨rfl,rfl⟩ := t
  exact ⟨_,a⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  refine ⟨fun ⟨_,g⟩ => (pair g).2.1,?_⟩
  rw [toWeak];split
  · next h =>
    obtain ⟨K,d⟩ := (accept_iff _).mp h
    intro v;rw [← Option.some.inj v];exact ⟨_,d.generate⟩
  intro v;contradiction

theorem exact_B (x : Forest) : (∃ s, toWeak x = some s) ↔ ∃ K, Double K x := by
  simp only [← inverse,graph,ordinary_iff];exact exists_comm

end R5Series.Figure.All

open R5Series.Figure.All in
def R5Translator.doubles : R5Translator.Translation where
  toOrdinary := R5Series.Figure.All.toOrdinary
  toWeak := R5Series.Figure.All.toWeak
  inverse := R5Series.Figure.All.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (R5Series.Figure.All.graph _ _).mp h
    exact a.rank
