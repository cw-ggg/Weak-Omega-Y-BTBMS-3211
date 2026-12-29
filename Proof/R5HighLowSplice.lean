import R5HighLowSearch
import R4SpliceSearch

/-! 以 R4Splice 的首份与内部列定理对同时选取的全部请求实现普通步。 -/
set_option autoImplicit false
namespace R5HighLow
open TBMS.Native TBMSY.BTBMS.NER LetterHeight LetterBridge R4Splice
open TBMSY.BTBMS.NER.Raw (raiseColumn)
open WeakE WeakE.Cover

variable {D x c i b n : Nat} {X Y : Segment} {base : Expr} {last : Column}
  {Q s : Row} {β : List Cover.Letter}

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

theorem copy_rows (shape : Shape X) (orig : X.val = base.snoc last)
    (width : base.columns.length = x) (left : c < x) (hn : 0 < n)
    (rq : Readable x Q) (ends : ∃ P a, Q = P ++ [(c,a)]) (low : Keeps D X x c β Q) :
    ∃ out, Raw.fs (bare base x c Q) n = some out ∧ ExprLt out (bare base x c Q) ∧
      ∀ Y : Segment, Y.val = out → Slice D X Y x c n β := by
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
        fun _ => physical_ne _ (by simp [R4Splice.seam,ne])⟩
    · rw [inside b hb k hk hx, ← old k hx] at eq
      exact raised_shape shape hk eq
  · intro b hb i j q hc hi _ h
    rw [Toll,cost_slide]
    apply head_raise _ _ hc _ h
    rw [old i hi]
    exact inside b hb i hc hi
  · intro b hb j q _ h
    have r := seam_readable left rs rq ne (b*(x-c))
    unfold Toll
    rw [head_iff r (atSeam b hb), head_iff r (atSeam b hb)]
    exact donor_or_shell rs.good ends ((head_iff rs donor).mp h) _
  · intro b hb p q hp bd lt path
    obtain ⟨j,_,hj,tail⟩ := low p q ⟨hp,bd,lt,path⟩
    have moved : Toll Y (x+b*(x-c)) (slide x c b j) (shifted (slide x c b) q) := by
      rw [Toll,head_iff (seam_readable left rs rq ne _) (atSeam b hb), cost_slide]
      exact shell_qualifies hj s c _
    rcases tail with rfl | tail
    · exact .inl moved
    · obtain ⟨t,a,sub,_⟩ := hj
      have mem : (j,a) ∈ Q := sub.subset (by simp)
      exact .inr ⟨j,rq.parent _ mem,moved,tail⟩

theorem simulate_cut (D : ℕ) (shape : Shape X) (width : X.val.columns.length = x+1)
    (left : c < x) (hn : 0 < n) (ctrl : Control X x c β) :
    ∃ Y : Segment, prior Y X ∧ Slice D X Y x c n β := by
  obtain ⟨base,Q,f,r⟩ := prepare_rows D Write.writeAt_direct shape width
    (R4Adjacent.search_generated _ shape) ctrl
  obtain ⟨last,orig⟩ := snoc_of_keep width f.size f.keep
  obtain ⟨out,run,drop,cut⟩ := copy_rows shape orig f.size left hn r.read r.last r.low
  have path := r.path
  have lt := bare_lt_of_safe r.safe c
  have step : Raw.Step out (bare base x c Q) := ⟨by simp [bare],n,run⟩
  have reach : Relation.TransGen Raw.Step out X.val := Relation.TransGen.head' step path
  have less : ExprLt out X.val := _root_.trans drop lt
  have below : ExprLt out WeakE.E := by
    rcases X.property.2 with h | h
    · exact _root_.trans less h
    · rw [← h]; exact less
  obtain ⟨k,gen⟩ := X.property.1
  let Y : Segment := ⟨out,⟨k,reach.to_reflTransGen.trans gen⟩,.inl below⟩
  exact ⟨Y,less,cut Y rfl⟩

end R5HighLow
