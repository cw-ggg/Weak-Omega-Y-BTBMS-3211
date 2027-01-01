import R5ZNestRankPrint
import R5ZEvenBodyNative

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace R5ZNestRank
open TBMSY TBMSY.BTBMS TBMSY.BTParents
open TBMSY.Machine (Covers stops)
open TBMS.Native (Expr Column one Standard)
open R4Validity (enc col)
open R5ZEvenBody (table rows pairs)
open R5Z.HistStart.Bare (bar)
open R5Z.PhysBT (forest)

theorem localized (n : ℕ) : localize 0 (enc (table n)) = some (parents n) := by
  have nil (i : ℕ) : BTBMS.read i .nil = some .nil := by
    rw [BTBMS.read,localize,Option.bind_some];decide +kernel
  have p (i : ℕ) : parseColumn 0 i (col (bar 3 2)) = some (duo 4 4) := by
    have q : col (bar 3 2) = Column.snoc (.snoc .nil 4 .nil) 4 .nil := by
      simp only [bar,col,R4Validity.cell,List.map_replicate,R4Validity.enc_empty];rfl
    rw [q,parse_column_live (by simp [duo])]
    exact cell_step.mpr ⟨by decide,_,.nil,cell_step.mpr
      ⟨by decide,_,.nil,parse_nil.mpr rfl,nil i,rfl⟩,nil i,rfl⟩
  induction n with
  | zero =>
    simp only [table,forest,rows,R5ZEvenBody.child,R5ZEvenBody.kept,pairs,List.replicate_zero,R4Validity.enc_node,List.map_cons,
      List.map_nil,col,bar,List.map_replicate,R4Validity.cell,R4Validity.enc_empty]
    decide +kernel
  | succ n ih =>
    have x : enc (table (n+1)) = (enc (table n)).snoc (col (bar 3 2)) := by
      rw [table,rows,R5ZEvenBody.child,R5ZEvenBody.kept,pairs,List.replicate_succ'];exact R4Validity.enc_snoc ([]::rows n) _
    rw [x,localize_step]
    refine ⟨_,_,ih,p _,?_⟩
    rw [parents,parents,List.replicate_succ'];simp [Expr.ofColumns]

theorem sample_at (n i r : ℕ) (a : 0 < i) (b : i ≤ n+4) (c : 0 < r) (d : r ≤ 4) :
    sample units (parents n) i r = edge 2 i r := by
  rw [sample,parents,Band.list_columns]
  rcases i with _|_|_|_|_|j
  · omega
  all_goals
    rcases r with _|_|_|_|_|t
    all_goals try omega
    all_goals simp (disch := omega) only [Nat.add_sub_cancel,List.getElem?_cons_succ,
      List.getElem?_cons_zero,List.getElem?_replicate,if_pos,if_neg,edge];rfl

theorem sampled (n : ℕ) : readGrid H units (parents n) = grid H 2 n := by
  rw [height]
  have len : (parents n).columns.length = n+4 := by simp [parents,Band.list_columns]
  refine BM.Table.ext len ?_
  intro i a b r c d
  change i ≤ (parents n).columns.length at b
  have hi := b.trans_eq len
  rw [cell (by decide) a hi c,←sample_at _ _ _ a hi c d]
  exact BM.Table.build_p b c d (by rw [sample_at n i r a hi c d,edge];split_ifs <;> omega)

theorem covers (n : ℕ) : Covers units (parents n).columns := by
  intro c m
  rw [parents,Band.list_columns] at m
  rcases List.mem_cons.mp m with rfl|m
  · exact Finset.empty_subset _
  rcases List.mem_cons.mp m with rfl|m
  · exact Finset.Subset.refl _
  rcases List.mem_cons.mp m with rfl|m
  · change stops [one,one] ⊆ stops [one,one,one]
    intro t h
    simp [stops] at h ⊢
    tauto
  rcases List.mem_cons.mp m with rfl|m
  · exact Finset.Subset.refl _
  rw [(List.mem_replicate.mp m).2]
  change stops [one,one] ⊆ stops [one,one,one]
  intro t h
  simp [stops] at h ⊢
  tauto

theorem below (n : ℕ) : table n < R5Low.C := by
  rw [table,forest,R5Low.C,R5Z.Phys.board_lt]
  exact List.Lex.cons (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr
    (.inr ⟨rfl, BTBMS.Forest.empty_lt (by simp [BTBMS.Tree.empty])⟩))))

theorem ordinary_matrix (n : ℕ) : Standard (restored n) ∧
    toT (enc (table n)) = some (.finite (restored n)) ∧ Band.Presents axis (grid H 2 n) (restored n) := by
  obtain ⟨x,e⟩ := Initial.accepted_iff.mpr
    ((R5Low.within _).mpr ⟨R5ZEvenBody.standard n,(below n).le⟩)
  cases x with
  | limit =>
    exact ((below n).ne (R4Validity.enc_injective ((at_limit.mp e).trans R5Low.code.symm))).elim
  | finite x =>
    obtain ⟨p,g,a⟩ := read_iff.mp (at_finite.mp e)
    obtain rfl := Option.some.inj (g.symm.trans (localized n))
    have r := readings a valid (covers n)
    change Grid.Reads _ _ x (readGrid H units (parents n)) at r
    rw [sampled] at r
    have f := Machine.output_ok valid r.ordinary.marked (blank 2 n)
    erw [print_restored enough n] at f
    have eq := Rapid.reading_unique (Shift.generated a.std) (f.legal r.ordinary) r (f.reads r.ordinary)
    subst x
    exact ⟨a.std,e,Band.presented r (blank 2 n)⟩

theorem toT_eq (n : ℕ) : toT (enc (table n)) = some (.finite (restored n)) :=
  (ordinary_matrix n).2.1

theorem decode_eq (n : ℕ) : BTParents.decode (parents n) = some (restored n) := by
  have e := at_finite.mp (toT_eq n)
  rw [BTBMS.read,localized,Option.bind_some] at e
  exact e

end R5ZNestRank
