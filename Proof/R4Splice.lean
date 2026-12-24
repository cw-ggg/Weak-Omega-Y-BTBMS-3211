import R4SpliceReady
import R4SpliceRows
import CoverWindow

/-! §5. One ordinary copy simultaneously discharges all the clauses of `Cut`. -/
set_option autoImplicit false
namespace R4Splice
open TBMS.Native TBMSY.BTBMS.NER LetterHeight LetterBridge
open TBMSY.BTBMS.NER.Raw (raiseColumn)
open WeakE (Segment prior)
open WeakE.Cover (Shape Cut Control MakeCut Hop Reads slide)

variable {D x c i b n : Nat} {X Y : Segment} {base : Expr} {last : Column}
  {Q s : Row} {β : List Letter}

/-- Every index after the old prefix is a seam or a shifted interior index. -/
theorem position (hc : c < x) (lo : x ≤ i) (hi : i < x+n*(x-c)) :
    ∃ b, b < n ∧ (i = x + b*(x-c) ∨ ∃ k, c < k ∧ k < x ∧ i = slide x c (b+1) k) := by
  let b := (i-x)/(x-c)
  let j := (i-x)%(x-c)
  have hl : 0 < x-c := by omega
  have hb : b < n := (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  have hj : j < x-c := Nat.mod_lt _ hl
  have eq : j + b*(x-c) = i-x := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  refine ⟨b,hb,?_⟩
  by_cases z : j = 0
  · exact .inl (by omega)
  refine .inr ⟨c+j,by omega,by omega,?_⟩
  change i = bump c ((b+1)*(x-c)) (c+j)
  rw [bump, if_neg (by omega), Nat.succ_mul]; omega

private theorem raised_shape {col : Column} (shape : Shape X) (hc : c < i)
    (eq : (X.val.columns[i]?).map (raiseColumn (c+1) ((b+1)*(x-c))) = some col) :
    (∃ w, Reads (slide x c (b+1) i) col w) ∧ (0 < slide x c (b+1) i → col ≠ .nil) := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨⟨w,r⟩,ne⟩ := shape i a ha
  refine ⟨⟨_,reads_raise _ _ hc r⟩,?_⟩
  have h := ne (by omega)
  cases a with
  | nil => exact (h rfl).elim
  | snoc a p h => exact fun _ => by simp [raiseColumn]

/-- Exact decomposition of the old prefix at the cut, allowing an empty donor and
an empty body independently. -/
theorem split_base (shape : Shape X) (orig : X.val = base.snoc last)
    (width : base.columns.length = x) (left : c < x) :
    ∃ (past body : List Column) (s : Row), Readable c s ∧
      X.val.columns[c]? = some (physical c s) ∧
      base.columns = past ++ physical c s :: body ∧ past.length = c ∧ body.length+1 = x-c := by
  have hc : c < base.columns.length := by omega
  have eq : X.val.columns[c]? = some base.columns[c] := by
    rw [orig, Expr.columns, List.getElem?_append_left hc, List.getElem?_eq_getElem hc]
  obtain ⟨w,r⟩ := (shape _ _ eq).1
  obtain ⟨s,e,_,hs⟩ := decompose r
  refine ⟨base.columns.take c,base.columns.drop (c+1),s,hs,eq.trans (congrArg some e),?_,
    List.length_take_of_le hc.le,by rw [List.length_drop]; omega⟩
  exact (List.take_append_drop c base.columns).symm.trans (by rw [List.drop_eq_getElem_cons hc,e])

/-- No preparation history or order hypothesis is needed for the ordinary step
itself. The comparison is with the *bare* input of the step. -/
theorem ordinary_cut (shape : Shape X) (orig : X.val = base.snoc last)
    (width : base.columns.length = x) (left : c < x) (hn : 0 < n)
    (rq : Readable x Q) (ends : ∃ P a, Q = P ++ [(c,a)]) (low : Preserves D X x c β Q) :
    ∃ out, Raw.fs (bare base x c Q) n = some out ∧ ExprLt out (bare base x c Q) ∧
      ∀ Y : Segment, Y.val = out → Cut D X Y x c n β := by
  obtain ⟨past,body,s,rs,donor,decomp,pos,gap⟩ := split_base shape orig width left
  have span : c + (x-c) = x := by omega
  let out := Expr.ofColumns (base.columns ++ copies c (x-c) Q (survivors s Q) body 0 n)
  have run : Raw.fs (bare base x c Q) n = some out := by
    have eq := fs_blocks past body decomp pos gap rs.good (q := Q) (by rw [span]; exact rq.good) n
    rw [span] at eq
    exact eq
  refine ⟨out,run,copies_lt rs span hn rfl,?_⟩
  intro Y ey
  rw [← ey] at run
  obtain ⟨size,keep,inside⟩ := fs_geometry past decomp pos gap left
    (rs.read _ (List.prefix_refl _)) (rq.read _ (List.prefix_refl _)) run
  have old (i : Nat) (hi : i < x) : X.val.columns[i]? = base.columns[i]? := by
    rw [orig, Expr.columns, List.getElem?_append_left (by omega)]
  have ne : Q ≠ [] := by obtain ⟨P,a,rfl⟩ := ends; simp
  have atSeam (b : Nat) (hb : b < n) : Y.val.columns[x+b*(x-c)]? =
      some (physical (x+b*(x-c)) (seam c (b*(x-c)) s Q)) := by
    apply seam_get width span gap hb
    rw [ey]; exact TBMSY.Band.list_columns _
  refine ⟨left,size,?_,fun i hi => (keep i hi).trans (old i hi).symm,?_,?_,?_⟩
  · intro i col eq
    rcases lt_or_ge i x with lo | lo
    · rw [keep i lo, ← old i lo] at eq
      exact shape i col eq
    have hi := (List.getElem?_eq_some_iff.mp eq).choose
    rw [size] at hi
    obtain ⟨b,hb,rfl | ⟨k,hk,hx,rfl⟩⟩ := position left lo hi
    · rw [atSeam b hb] at eq
      obtain rfl := Option.some.inj eq
      exact ⟨⟨_,(seam_readable left rs rq ne _).read _ (List.prefix_refl _)⟩,
        fun _ => physical_ne _ (by simp [seam,ne])⟩
    · rw [inside b hb k hk hx, ← old k hx] at eq
      exact raised_shape shape hk eq
  · intro b hb i j q hc hi _ h
    apply hop_slide hc q _ h
    rw [old i hi, inside b hb i hc hi]
  · intro b hb j q _ h
    have r := seam_readable left rs rq ne (b*(x-c))
    rw [hop_iff r (atSeam b hb), hop_iff r (atSeam b hb)]
    exact donor_or_shell rs.good ends ((hop_iff rs donor q).mp h) _
  · intro b hb p q hp bd lt path
    obtain ⟨j,hj,tail⟩ := low p q hp bd lt path
    have moved : Hop Y (x+b*(x-c)) (slide x c b j) (WeakE.Cover.rename (slide x c b) q) := by
      rw [hop_iff (seam_readable left rs rq ne _) (atSeam b hb), code_slide]
      exact shell_qualifies hj s c _
    rcases tail with rfl | tail
    · exact .inl moved
    · obtain ⟨t,a,sub,_⟩ := hj
      have mem : (j,a) ∈ Q := sub.subset (by simp)
      exact .inr ⟨j,rq.parent _ mem,moved,tail⟩

/-- The complete path is nonempty even for a single copy. The ordinary step
provides its final edge and the strict comparison against the bare control. -/
theorem prepared_step (shape : Shape X) (width : X.val.columns.length = x+1)
    (left : c < x) (hn : 0 < n) (ready : Prepared D X x c β) :
    ∃ Y : Segment, Relation.TransGen Raw.Step Y.val X.val ∧ prior Y X ∧ Cut D X Y x c n β := by
  obtain ⟨base,last,Q,orig,rq,ends,low,path,lt⟩ := ready
  rw [orig, Expr.columns, List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at width
  obtain ⟨out,run,drop,cut⟩ := ordinary_cut shape orig width left hn rq ends low
  have step : Raw.Step out (bare base x c Q) := ⟨by simp [bare],n,run⟩
  have reach : Relation.TransGen Raw.Step out X.val := Relation.TransGen.head' step path
  have less : ExprLt out X.val := _root_.trans drop lt
  have below : ExprLt out WeakE.E := by
    rcases X.property.2 with h | h
    · exact _root_.trans less h
    · rw [← h]; exact less
  obtain ⟨k,gen⟩ := X.property.1
  let Y : Segment := ⟨out,⟨k,reach.to_reflTransGen.trans gen⟩,.inl below⟩
  exact ⟨Y,reach,less,cut Y rfl⟩

theorem makeCut (prepare : Prepare D) : MakeCut D := by
  intro X x c n β shape width left hn control
  obtain ⟨Y,_,lt,cut⟩ := prepared_step shape width left hn (prepare X x c β shape width left control)
  exact ⟨Y,lt,cut⟩

/-- The earlier seed and source-edge theorems now take just the §4 preparation. -/
theorem window [IsWellOrder Segment prior] (prepare : ∀ D : Nat, 0 < D → Prepare D) :
    OmegaY.PTO.omegaType ≤ WeakE.rank WeakE.stack ∧
      WeakE.rank WeakE.stack < WeakE.rank WeakE.first ∧
      WeakE.rank WeakE.first < WeakE.rank WeakE.topPoint :=
  WeakE.Cover.window fun D h => makeCut (prepare D h)

#print axioms position
#print axioms split_base
#print axioms ordinary_cut
#print axioms prepared_step
#print axioms makeCut
#print axioms window
end R4Splice
