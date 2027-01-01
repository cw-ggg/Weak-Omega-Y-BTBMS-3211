import R5ZCantorSevenDomain
/-! The new interval contains the exact first point excluded by the minimum-letter program. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.Seven
open Weak (Word)
open Roots (raw)
open Ordinal hiding zero
open scoped Ordinal

def start : Word := [1,2,4,5]
def startB : BTBMS.Forest := .node [[],[(0,.empty),(0,.empty)],[(1,.empty)]]

theorem begin_pair : R5Translator.EqualRank start startB := R5Z.Confirmed.row_23.2.2

theorem begin_fixed : Fixed Y start := by
  obtain ⟨s,t,j,k,e⟩ := begin_pair
  have v : R5ZFan.leaf t.val.val := by
    rw [k,R5ZFan.leaf,R5ZFan.Strong,R5Global.Level.RawClean,startB,R4Validity.enc_node]
    simp only [R4Validity.col,R4Validity.cell,List.map_cons,List.map_nil,R4Validity.enc_empty]
    decide +kernel
  have idx : Y.score start = R5TriProbe.R t := by rw [← j,y_score];exact e
  rw [Fixed,idx];exact (R5ZFan.leaf_iff t).mp v

theorem begin_blocks : weak.blocks start = [[4,5]] := by
  change LetterRun.entry [1,2,4,5] = _
  rw [LetterRun.entry,StrongRun.strong,if_pos (.inl (by simp))];rfl

theorem lower_letter {d : Word} (v : R5ZYFirst.Native d) (k : d < [4,5]) : d = [4] := by
  obtain ⟨⟨s,rfl,l⟩,_⟩ := R5ZYFirst.native_iff.mp v
  cases s with
  | nil => rfl
  | cons a s =>
    have h : 4 < a := l _ List.mem_cons_self
    change List.Lex (· < ·) _ _ at k
    cases k with
    | rel p => omega
    | cons p => cases p with
      | rel y => omega
      | cons y => cases y

theorem finite_below {x : Word} (p : Fixed Y x) (k : Y.score x < Y.score start) :
    Y.score x < Small.limit := by
  rw [words.lt _ _ p begin_fixed,begin_blocks] at k
  have cut : ∀ d ∈ weak.blocks x, d = [4] := by
    obtain ⟨ne,v,o,_⟩ := words.valid p
    generalize weak.blocks x = ds at ne v o k ⊢
    cases ds with
    | nil => contradiction
    | cons e es =>
      have b : e < [4,5] := by
        change List.Lex (· < ·) _ _ at k
        cases k with
        | rel h => exact h
        | cons h => cases h
      intro t i
      apply lower_letter (v _ i)
      rcases List.mem_cons.mp i with rfl|m
      · exact b
      exact lt_of_le_of_lt ((List.pairwise_cons.mp o).1 _ m) b
  let i := (weak.blocks x).length - 1
  have n := List.length_pos_iff.mpr (words.valid p).1
  have same : weak.blocks x = weak.blocks (Small.weak i) := by
    have t : weak.blocks (Small.weak i) = List.replicate (i+1) [4] := R5ZRenameY.tag_entry i
    rw [t,show i+1 = (weak.blocks x).length by unfold i;omega]
    exact repeated cut
  have e := (words.back _ p).symm.trans
    ((congrArg YRestore.restoreY same).trans (words.back _ (fixedY i)))
  rw [e,Small.scoreY]
  exact (Small.range (Small.epsilon i)).mp ⟨i,rfl⟩

theorem limit_at : Y.score start = Small.limit := by
  apply le_antisymm
  · apply le_of_not_gt
    intro k
    obtain ⟨s,j,_⟩ := Y.fixed begin_fixed
    rw [← j] at k
    obtain ⟨t,h⟩ := Y.initial s Small.limit (k.le.trans (Y.read s).le)
    have e := (Y.read t).trans h
    have l : Fixed Y (Y.raw t) := by rw [Fixed,e];exact (R5Global.Layers.Eps.limit 1).2.1
    rw [j] at k
    exact e.not_lt (finite_below l (e.trans_lt k))
  apply le_of_not_gt
  intro k
  obtain ⟨i,b⟩ := (Small.range begin_fixed).mpr k
  have e := Y.identify _ _ (fixedY i) ((Small.scoreY i).trans b)
  have z := congrArg (List.take 4) e
  cases i with
  | zero => exact (by decide : ([1,2,4] : Word) ≠ [1,2,4,5]) z
  | succ i => exact (by decide : ([1,2,4,4] : Word) ≠ [1,2,4,5]) z

theorem wider : Small.limit < bound := by
  rw [← limit_at,bound,words.lt _ _ begin_fixed edge_fixed,begin_blocks,edge_blocks]
  decide

theorem added : program.toOrdinary start = some startB ∧ program.toWeak startB = some start ∧
    Small.program.toOrdinary start = none ∧ Small.program.toWeak startB = none := by
  have w := (forward _ _).mpr ⟨begin_pair,by decide⟩
  have no : Small.program.toOrdinary start = none := by
    cases e : Small.program.toOrdinary start with
    | none => rfl
    | some y => exact (limit_at.not_lt ((Small.graph _ _).mp e).2).elim
  refine ⟨w,(program.inverse _ _).mp w,no,?_⟩
  cases e : Small.program.toWeak startB with
  | none => rfl
  | some x =>
    have k := Small.program.sound ((Small.program.inverse _ _).mpr e)
    obtain ⟨s,t,a,b,h⟩ := k
    obtain ⟨u,v,c,d,f⟩ := begin_pair
    obtain rfl := B.inject (a₁:=t) (a₂:=v) (b.trans d.symm)
    obtain rfl := Y.unique (a₁:=s) (a₂:=u) (h.trans f.symm)
    have q : x = start := a.symm.trans c
    rw [q] at e
    have l := (Small.program.inverse _ _).mpr e
    rw [no] at l
    contradiction
end R5Z.Cantor.Queries.Seven
