import R5SeriesFigureScan

/-! 公开双头切割任意有限次的同下标译码。程序只需一侧原始输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure

def checkY (s : List ℕ) : Test := fun i p => decide ((cut p i).1 = s.take (i+2))

def checkB (x : BTBMS.Forest) : Test := fun i p => decide ((cut p i).2 = .node (x.cols.take i))

def toOrdinary (s : List ℕ) : Option BTBMS.Forest := do
  let p ← run (tierY s) (s.length-2) (checkY s)
  if p.1 = s then some p.2 else none

def toWeak (x : BTBMS.Forest) : Option (List ℕ) := do
  let p ← run (tierB x) (R4Validity.enc x).columns.length (checkB x)
  if p.2 = x then some p.1 else none

variable {K n i j : ℕ} {p q : Data}

theorem checkedY (h : Reach K p) : Matches K p (checkY p.1) := by
  intro i q l a
  rw [checkY,decide_eq_true_eq]
  exact ⟨(a.good.pre l).of_word (h.good.pre l),fun e => congrArg Prod.fst e⟩

theorem checkedB (h : Reach K p) : Matches K p (checkB p.2) := by
  intro i q l a
  rw [checkB,decide_eq_true_eq]
  exact ⟨fun e => (a.good.pre l).of_word (h.good.pre l) ((a.good.compare h.good l).mpr e),
    fun e => congrArg Prod.snd e⟩

theorem pair (h : Reach K p) : toOrdinary p.1 = some p.2 ∧ toWeak p.2 = some p.1 ∧
    R5Translator.EqualRank p.1 p.2 := by
  refine ⟨?_,?_,h.good.rank⟩
  · simp only [toOrdinary,h.good.tier.1,h.good.len,Nat.add_sub_cancel,complete (checkedY h) h]
    simp
  have w : (R4Validity.enc p.2).columns.length = width p := rfl
  simp only [toWeak,h.good.tier.2,w,complete (checkedB h) h]
  simp

theorem graph (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ ∃ K, Reach K (s,x) := by
  constructor
  · unfold toOrdinary
    cases e : run (tierY s) (s.length-2) (checkY s) with
    | none => simp
    | some p =>
      simp
      rintro rfl rfl;exact ⟨_,sound e⟩
  rintro ⟨_,h⟩;exact (pair h).1

theorem inverse (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  constructor
  · rintro ⟨_,h⟩;exact (pair h).2.1
  unfold toWeak
  cases e : run (tierB x) (R4Validity.enc x).columns.length (checkB x) with
  | none => simp
  | some p =>
    simp
    rintro rfl rfl;exact ⟨_,sound e⟩

end R5Series.Figure

open R5Series.Figure in
def R5Translator.figures : R5Translator.Translation where
  toOrdinary := R5Series.Figure.toOrdinary
  toWeak := R5Series.Figure.toWeak
  inverse := R5Series.Figure.inverse
  sound := by
    intro s x a
    obtain ⟨_,h⟩ := (R5Series.Figure.graph s x).mp a
    exact h.good.rank
