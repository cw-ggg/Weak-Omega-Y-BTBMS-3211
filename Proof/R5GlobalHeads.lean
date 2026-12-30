import R5GlobalRun
import R5TranslatorNine

/-! 支持全体高位种子、全体公开双头路径作为首段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global
open R5Translator (Translation EqualRank)
open R5Series
open R5Series.Figure (Data raw)
open BTBMS (Forest)

variable {p : Data} {s : List ℕ} {x : Forest}

def stamp (K : ℕ) : Data := (Program.weak (.seed K),Program.ordinary (.seed K))

theorem stamp_head (K : ℕ) : Head (stamp K) := ⟨_,_,rfl,seed_room K⟩

def seedTest (s : List ℕ) := decide (s.length = 2)

def seedY (s : List ℕ) : Option Forest := if seedTest s then Program.toOrdinary s else none

def seedB (x : Forest) : Option (List ℕ) := do
  let s ← Program.toWeak x
  if seedTest s then some s else none

theorem seed_graph (s : List ℕ) (x : Forest) : seedY s = some x ↔ ∃ K, (s,x) = stamp K := by
  constructor
  · unfold seedY;split
    · next e =>
        intro h
        have t : s.length = 2 := of_decide_eq_true e
        obtain ⟨a,rfl,rfl⟩ := (Program.graph _ _).mp h
        have l := Program.readY_val a
        unfold Program.readY at l
        simp only [t,↓reduceIte] at l
        refine ⟨(Program.weak a)[1]?.getD 0 - 4,?_⟩
        exact congrArg (fun z => (Program.weak z,Program.ordinary z)) l.symm
    simp
  rintro ⟨K,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact Program.yb (.seed K)

theorem seed_inverse (s : List ℕ) (x : Forest) : seedY s = some x ↔ seedB x = some s := by
  constructor
  · unfold seedY;split
    · next e =>
        intro h
        simp [seedB,(Program.inverse _ _).mp h,e]
    simp
  intro h
  obtain ⟨t,v,u⟩ := Option.bind_eq_some_iff.mp h
  split at u
  · next e =>
      obtain rfl := Option.some.inj u
      rw [seedY,if_pos e,Program.inverse];exact v
  contradiction

def seeds : Support where
  toOrdinary := seedY
  toWeak := seedB
  inverse := seed_inverse
  sound := by
    intro s x h
    obtain ⟨K,e⟩ := (seed_graph _ _).mp h
    exact (show Head (s,x) by rw [e];exact stamp_head _).rank
  room := by
    intro s x h
    obtain ⟨K,e⟩ := (seed_graph _ _).mp h
    rw [e];exact stamp_head _

theorem figure_head {K : ℕ} (e : Figure.Reach K p) : Head p := by
  obtain ⟨s,x,rfl,_⟩ := e.good
  exact ⟨_,_,rfl,room e⟩

def figures : Support where
  toTranslation := R5Translator.figures
  room := by
    intro s x h
    obtain ⟨_,e⟩ := (Figure.graph _ _).mp h
    exact figure_head e

def Support.combine (f g : Support) : Support where
  toTranslation := f.toTranslation.merge g.toTranslation
  room := by
    intro s x h
    exact ((Translation.merge_iff _ _ _ _).mp h).elim f.room g.room

def heads := seeds.combine figures

theorem heads_iff (p : Data) : heads.Pair p ↔ (∃ K, p = stamp K) ∨ (∃ K, Figure.Reach K p) := by
  unfold Support.Pair heads Support.combine
  rw [Translation.merge_iff]
  exact or_congr (seed_graph _ _) (Figure.graph _ _)

end R5Global
