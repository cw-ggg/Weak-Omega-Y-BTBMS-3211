import R5ZPasteSeed

/-! 末笔例外可用一次 [1] 再取原子前缀实现。宿主深度不受限制。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R4Prefix (AtomPrefix)
variable {a b x y : Expr} {d c : Column} {r p k : ℕ}

inductive Edit (r : ℕ) : Expr → Expr → Prop where
  | last (b : Expr) (p : ℕ) : Edit r (b.snoc ((bare p).snoc r .nil)) (b.snoc ((bare p).snoc 1 .nil))
  | inside {x y : Expr} (b : Expr) (c : Column) (p : ℕ) : Edit r x y →
      Edit r (b.snoc (c.snoc p x)) (b.snoc (c.snoc p y))

theorem Edit.append (e : Edit r x y) (a : Expr) : Edit r (a.append x) (a.append y) := by
  cases e with
  | last => rw [Expr.append_snoc,Expr.append_snoc];exact .last _ _
  | inside b c p t => rw [Expr.append_snoc,Expr.append_snoc];exact .inside _ _ _ t

theorem Edit.trace (e : Edit r x y) (k : ℕ) : ∃ t p j,
    locate k x = some ⟨r,t,bare p,j,false⟩ ∧
    ∀ ds : List Column, AtomPrefix y (replace 0 0 (((bare p).snoc 1 .nil) :: ds) j x) := by
  induction e generalizing k with
  | last b p =>
    refine ⟨k+b.columns.length+1,p,0,by simp [locate,bare],fun ds => .columns ?_⟩
    rw [replace,fixed0,TBMSY.Band.list_columns,Expr.columns]
    exact ⟨ds,by simp⟩
  | inside b c p _ ih =>
    obtain ⟨t,q,j,h,u⟩ := ih (k+b.columns.length+1)
    refine ⟨t,q,j+1,by rw [locate,h];rfl,fun ds => ?_⟩
    simp only [replace,fixed0,fixedCol,bump,Nat.not_lt_zero,if_false,Nat.add_zero]
    exact .inside (u ds)

theorem Edit.top (e : Edit r x y) {f : Focus}
    (h : locate 0 x = some f) (l : r < x.columns.length) : Raw.fs x 1 = splice 0 x f 1 := by
  cases e with
  | last b p =>
    simp [locate,bare] at h
    subst f;rw [Raw.fs,Raw.run,locate,Nat.zero_add];rfl
  | inside b c p u =>
    obtain ⟨t,q,j,k,_⟩ := u.trace (0+b.columns.length+1)
    rw [locate,k] at h
    obtain rfl := Option.some.inj h
    rw [Expr.columns,List.length_append,List.length_singleton] at l
    rw [Raw.fs,Raw.run,k]
    simp only [Bool.false_eq_true,false_and,if_false,false_or,if_neg (by omega : ¬ 0+b.columns.length+1 < r)]

theorem Edit.path (e : Edit r x y) (g : Generated x) (l : r < x.columns.length)
    (d : x.columns[r-1]? = some duo) : R4Prefix.Path y x := by
  obtain ⟨t,p,j,h,u⟩ := e.trace 0
  obtain ⟨z,v⟩ := R4Validity.all_indices x g 1
  have ne : x ≠ .nil := by intro k;rw [k,Expr.columns,List.length_nil] at l;omega
  have s : Raw.Step z x := ⟨ne,1,v⟩
  refine Relation.ReflTransGen.tail (R4Prefix.Archive.atom (R4Prefix.generated g (.single s)) ?_) s
  rw [e.top h l,splice] at v
  dsimp only at v
  split at v
  · contradiction
  have a : Expr.ofColumns (x.columns.drop r) ≠ .nil := by
    intro k;have k := congrArg Expr.columns k
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_eq_nil_iff] at k;omega
  have k : retain r (t-r) duo.entries (bare p).entries = [(1,.nil)] := by
    simp only [duo,bare,Column.entries,List.nil_append,List.cons_append,retain,raise];rfl
  rw [Nat.sub_zero,d,Option.getD_some,k,if_neg (by simp),loop,prepend,if_neg a] at v
  obtain rfl := Option.some.inj v
  have h0 : (bare p).entries.map (raised r 0) = (bare p).entries := by rw [← raised_entries,fixedCol]
  simp only [Nat.zero_mul,h0]
  exact u _
end R5ZPaste
