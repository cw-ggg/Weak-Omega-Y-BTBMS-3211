import R5SeriesTune

/-! 任意多裸头的行复制。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Rows
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Naked pieceAt front public_child code child)
open R5WReselectReview (Cut)
noncomputable section
variable {u v : Family} {m n b j c t x d : ℕ} {cs : List Column} {y : Cut}

def entries (m : ℕ) (u : Family) : List Entry := (List.range m).map (fun i => ((u i).2+1,Expr.nil))
def heads (m : ℕ) (u : Family) := Column.ofEntries (entries m u)

@[simp] theorem ents (m : ℕ) (u : Family) : (heads m u).entries = entries m u :=
  TBMS.Geometry.entries_of_list _

@[simp] theorem len (m : ℕ) (u : Family) : (entries m u).length = m := by simp [entries]

theorem snoc (j : ℕ) (u : Family) : heads (j+1) u = (heads j u).snoc ((u j).2+1) .nil := by
  rw [heads,heads,entries,List.range_succ,List.map_append,Column.ofEntries,List.foldl_append];rfl

theorem ne (l : 0 < m) : heads m u ≠ .nil := by cases m <;> first | omega | simp [snoc]

theorem plain (m : ℕ) (u : Family) : Naked (heads m u) := by
  intro e b
  rw [ents,entries] at b
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp b;rfl

theorem lifted (a d b t : ℕ) (m : ℕ) (u : Family) :
    raiseColumn (b+1) t (heads m u) = heads m (shift a d b t u) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [snoc,snoc,raiseColumn,raise,ih,Socket.bump_succ];rfl

theorem stationary (l : ∀ i, i < m → (v i).2 < b) (t : ℕ) :
    raiseColumn (b+1) t (heads m v) = heads m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [snoc,raiseColumn,raise,ih (fun i h => l i (by omega)),Socket.bump_succ,bump,if_pos (l m (by omega))]

theorem joining (j m : ℕ) (u v : Family) : entries (max j m) (join u v j) =
    entries j u ++ (entries m v).drop j := by
  apply List.ext_getElem
  · simp only [len,List.length_append,List.length_drop];omega
  intro i h k
  rcases lt_or_ge i j with l|l
  · rw [List.getElem_append_left (by simp;omega)]
    simp [entries,join,l]
  rw [List.getElem_append_right (by simp;omega),List.getElem_drop]
  simp [entries,Nat.add_sub_of_le l,join,not_lt_of_ge l]

theorem rise (l : ∀ i, i < m → (v i).2 < b) (j d i : ℕ) (u : Family) :
    front b d i (heads j u) (heads m v) =
    raiseColumn (b+1) (i*d) (heads (max j m) (join u v j)) := by
  apply column_eq
  rw [front,TBMS.Geometry.entries_of_list,raised_entries,raised_entries,ents,ents,ents,len,
    joining,List.map_append,List.map_drop]
  have f := congrArg Column.entries (stationary l (i*d))
  rw [raised_entries,ents] at f
  rw [f]

theorem repeated (w : (code y).columns = cs ++ [heads (j+1) u])
    (p : cs[(u j).2]? = some (heads m v)) (l : ∀ i, i < m → (v i).2 < (u j).2) :
    Grid.repeatable cs (u j).2 (heads (max j m) (join u v j)) y := by
  have q : code y = (Expr.ofColumns cs).snoc ((heads j u).snoc ((u j).2+1) .nil) := by
    apply Scope.cols_inj;rw [w,Expr.columns,TBMSY.Band.list_columns,snoc]
  have h := public_child (p:=(u j).2) (c:=heads m v) q (plain _ _) (plain _ _)
    (by rw [TBMSY.Band.list_columns];exact p)
  simp only [TBMSY.Band.list_columns] at h
  refine Grid.repetition (List.getElem?_eq_some_iff.mp p).1 h ?_ ?_
  · rw [pieceAt,rise l,zero_add,one_mul,zero_mul,fixedCol]
  intro i
  rw [Grid.pieces,pieceAt,List.map_cons,rise l,rise l,Layer.addRaised,Nat.add_mul,one_mul]

theorem truncate (q : (code y).columns = cs ++ [heads n u]) (l : m ≤ n) (b : 0 < m) :
    ∃ z : Cut, (code z).columns = cs ++ [heads m u] ∧ R5TriProbe.R z ≤ R5TriProbe.R y := by
  have e : code y = (Expr.ofColumns cs).snoc (heads n u) := by
    apply Scope.cols_inj;rw [q,Expr.columns,TBMSY.Band.list_columns]
  have f : (heads m u).entries <+: (heads n u).entries := by
    rw [ents,ents,entries,entries]
    apply List.IsPrefix.map
    clear q e
    induction n, l using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => rw [List.range_succ];exact ih.trans (List.prefix_append _ _)
  have r := R5PointAnchor.gen y
  rw [e] at r
  have s := R4Prefix.heads r (ne b) f
  rw [← e] at s
  obtain ⟨z,v,t⟩ := R5PointAnchor.of_path s
  exact ⟨z,by rw [v,Expr.columns,TBMSY.Band.list_columns],t⟩

end
end R5Series.Rows
