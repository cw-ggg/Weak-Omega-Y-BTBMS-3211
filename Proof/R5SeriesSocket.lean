import R5SeriesSixMatch

/-! 任意更早出口。空列改为指向指定出口的裸头，其余列同时搬移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Socket
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5WReselectReview (Cut below)
open R5PointAnchor
open R5TriProbe (R)
noncomputable section
variable {u v d e k j : ℕ} {x y t : Cut} {a : Expr}


def port (v d : ℕ) (c : Column) := if c = .nil then bare (v+1) else (Exit.mk d).column c

def run (cs : List Column) (v : ℕ) (s : Expr) := cs ++ s.columns.map (port v cs.length)

theorem port_nil (v d : ℕ) : port v d .nil = bare (v+1) := if_pos rfl

theorem nonempty (c : Column) (v d : ℕ) : port v d c ≠ .nil := by
  cases c <;> simp [port,bare,Exit.column]

mutual
  theorem shift_word (h : u ≤ d) (j : ℕ) (s : Expr) :
      raise u j ((Exit.mk d).word s) = (Exit.mk (d+j)).word s := by
    cases s with
    | nil => rfl
    | snoc s c => rw [Exit.word,Exit.word,raise,shift_word h j s,shift_col h j c]
  theorem shift_cells (h : u ≤ d) (j : ℕ) (c : Column) :
      raiseColumn u j ((Exit.mk d).cells c) = (Exit.mk (d+j)).cells c := by
    cases c with
    | nil => rfl
    | snoc c v t =>
      rw [Exit.cells,Exit.cells,raiseColumn,shift_word h j t,shift_cells h j c]
      simp [bump,add_assoc,show ¬ v+d < u by omega]
  theorem shift_col (h : u ≤ d) (j : ℕ) (c : Column) :
      raiseColumn u j ((Exit.mk d).column c) = (Exit.mk (d+j)).column c := by
    cases c with
    | nil => simp [Exit.column,Exit.z,bare,raiseColumn,raise,bump,not_lt_of_ge h]
    | snoc c v t =>
      rw [Exit.column,Exit.column,raiseColumn,shift_word h j t,shift_cells h j c]
      simp [bump,add_assoc,show ¬ v+d < u by omega]
end

theorem bump_succ (u j v : ℕ) : bump (u+1) j (v+1) = bump u j v + 1 := by
  unfold bump;split_ifs <;> omega

theorem raise_port (h : u < d) (c : Column) (j : ℕ) :
    raiseColumn (u+1) j (port v d c) = port (bump u j v) (d+j) c := by
  by_cases q : c = .nil
  · rw [q,port_nil,port_nil,bare,bare,raiseColumn,raise,bump_succ,raiseColumn]
  simp only [port,if_neg q,shift_col h j c]

theorem real_ports (h : v+1 < d) (x : Cut) :
    (code x).columns.map (port v d) = (code x).columns.map
      (Move.mk d (bare (v+1)) (.inr ⟨_,h,rfl⟩)).column := by
  apply List.map_congr_left; intro c m
  cases c with
  | nil => rfl
  | snoc c p e =>
    let m' := Move.mk d (bare (v+1)) (.inr ⟨_,h,rfl⟩)
    have z := Exit.ok_good (generated_ok (gen x)) _ m
    have t : (Exit.mk d).column (c.snoc p e) = (Exit.mk d).cells (c.snoc p e) := rfl
    have s : m'.column (c.snoc p e) = m'.cells (c.snoc p e) := rfl
    change _ = m'.column _
    rw [port,if_neg (by simp),t,s]
    apply column_eq;rw [Exit.ents,Move.ents]
    apply List.map_congr_left
    intro a t
    obtain ⟨_,_,_,o,l⟩ := z a t
    rw [Exit.cell,Move.cell,Exit.inside _ (z a t),Move.inside _ o l,Move.inside _ o l];rfl

theorem exit_ports (s : Expr) (v : ℕ) :
    s.columns.map (port v (v+1)) = ((Exit.mk (v+1)).word s).columns := by
  rw [Exit.cols];apply List.map_congr_left;intro c _;cases c <;> rfl

theorem fs_run (h : v < a.columns.length) (z : Live (code x)) (n : ℕ) :
    Raw.fs (.ofColumns (run a.columns v (code x))) n =
      some (.ofColumns (run a.columns v (code (child x n)))) := by
  have r : Spine (code x) := spine_std x.val.property (live_std z).1 (live_std z).2
  rcases (show v+1 ≤ a.columns.length from h).eq_or_lt with e|e
  · have q (t : Cut) : Expr.ofColumns (run a.columns v (code t)) =
        a.append ((Exit.mk (v+1)).word (code t)) := by
      apply cols_inj;rw [TBMSY.Band.list_columns,run,← e,exit_ports,Expr.columns_append]
    rw [q,q];exact Exit.transport _ r (Exit.ok_good (generated_ok (gen _))) z.ne e.symm (fs x n)
  let f := Move.mk a.columns.length (bare (v+1)) (.inr ⟨_,e,rfl⟩)
  have q (t : Cut) : Expr.ofColumns (run a.columns v (code t)) = a.append (f.word (code t)) := by
    apply cols_inj;rw [TBMSY.Band.list_columns,run,real_ports e,Expr.columns_append,Move.cols]
  rw [q,q];exact f.transport r z.ne rfl (fs x n)

end
end R5Series.Socket
