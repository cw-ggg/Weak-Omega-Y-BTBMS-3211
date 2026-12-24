import R5WKeysSyntax
import R5WKeysTape
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WKeys
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g : Raw.Func}

def smaller (x y : N) := R.left x < R.left y ∨ R.left x = R.left y ∧ R.right x < R.right y

theorem smaller_pr : R5WInternal.Reads (fun A => smaller A) := fun a b =>
  (a.left.lt b.left).or ((a.left.eq b.left).and (a.right.lt b.right))

theorem spool_lt {s t : Tape} (l : showTape s < showTape t) : First StdM (smaller StdM) (spool s) (spool t) := by
  simp only [First,Agree,len_std,get_std,spool_cells]
  change AtList _ _ _
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact l.false.elim
    | cons a t => exact ⟨0,Nat.succ_pos _,fun _ h => (Nat.not_lt_zero _ h).elim,.inl rfl⟩
  | cons a s ih =>
    cases t with
    | nil => cases l
    | cons b t =>
      rw [List.map_cons,List.map_cons,at_cons]
      rcases List.cons_lt_cons_iff.mp l with h|⟨e,h⟩
      · left
        change smaller StdM (StdM.pair a.1 a.2) (StdM.pair b.1 b.2)
        rw [smaller,StdM.left_pair,StdM.left_pair,StdM.right_pair,StdM.right_pair]
        exact Prod.Lex.lt_iff.mp h
      exact .inr ⟨congrArg encode (toLex.injective e),ih h⟩

def Flat (x y : N) :=
  (W (indexOf D.compare.program) x y → First R (smaller R) (expr R x) (expr R y)) ∧
  (R5WBlocks.EarlierCol R D x y → First R (smaller R) (column R x) (column R y))

theorem flat_pr (a : Raw.PR f) (b : Raw.PR g) : Raw.PRPred (fun A z => Flat A D (f A z) (g A z)) := by
  have p : Raw.PR expr := compute_pr _ _
  have q : Raw.PR column := compute_pr _ _
  exact ((call_pr _ D.compare.bounded a b).imp (first_pr smaller_pr (p.comp a) (p.comp b))).and
    ((R5WBlocks.earlier_pr D a b).imp (first_pr smaller_pr (q.comp a) (q.comp b)))

theorem flat_std (x y : ℕ) : Flat StdM D x y := by
  constructor
  · intro l
    rw [expr,compute_std,compute_std]
    exact spool_lt (traversed _ _ ((D.compare.std x y).mp l)).lt
  intro l
  rw [column,compute_std,compute_std]
  exact spool_lt (column_end _ _ ((R5WBlocks.Standard.earlier D _ _).mp l)).lt

open R5WMixed

def recolor (t : ℕ) (w : Token) : Token := (w.1, if w.1 = 2 then w.2 - t + 1 else 0)

theorem norm_traverse (t : ℕ) (x : Expr) : traverse (normE t x) = (traverse x).map (recolor t) := by
  rw [traverse_eq,traverse_eq,columns_norm,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro c hc
  simp only [List.map_cons,List.map_append,List.map_nil,tape,entries_norm,List.flatMap_map,List.map_flatMap]
  congr 2
  apply List.flatMap_congr
  intro e he
  simp only [norm_traverse t e.2];rfl
termination_by ec x
decreasing_by exact (lt_entry _ _ he).trans (lt_column _ _ hc)

theorem norm_tape (t : ℕ) (c : Column) : tape (normC t c) = (tape c).map (recolor t) := by
  rw [tape,tape,entries_norm,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  simp only [List.map_cons,List.map_append,List.map_nil,norm_traverse];rfl

theorem plain_traverse (x : Expr) (w : Token) (e : w ∈ traverse x) : w.1 = 2 ∨ w.2 = 0 := by
  rw [traverse_eq,List.mem_flatMap] at e
  obtain ⟨c,hc,h⟩ := e
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
  rcases h with (rfl|h)|rfl
  · exact .inr rfl
  · obtain ⟨a,ha,v⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at v
    rcases v with rfl|v|rfl
    · exact .inl rfl
    · exact plain_traverse _ _ v
    exact .inr rfl
  exact .inr rfl
termination_by ec x
decreasing_by exact (lt_entry _ _ ha).trans (lt_column _ _ hc)
end
end R5WKeys
