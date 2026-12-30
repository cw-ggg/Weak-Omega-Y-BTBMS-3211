import R5TranslatorDouble

/-! 各种局部代换与原有统一程序的交集。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Translator.Common
open R5Series R5Series.Figure R5Series.Figure.Nest
open R5PointAnchor (code bare duo)
open Grid (dbl)
variable {K j : ℕ} {p q : Data}

def Prior (q : Data) := (∃ K, Inside K q) ∨ (∃ K, q = Power.cap K) ∨ (∃ K m, q = Power.row K m)

theorem prior_extended (h : Prior p) : extended.toOrdinary p.1 = some p.2 := by
  rw [extended_iff,peaks_iff,rows_iff,combined_iff,R5Translator.graph]
  rcases h with a|⟨k,rfl⟩|⟨k,m,rfl⟩
  · exact .inl a
  · exact .inr (.inl (.inl (.inl (.inl ⟨.five k,rfl,rfl⟩))))
  · exact .inr (.inl (.inl (.inl (.inl ⟨.row k m,rfl,rfl⟩))))

theorem prior_stems (h : Prior p) : Floor.Full p := by
  left
  rcases h with ⟨k,a⟩|⟨k,rfl⟩|⟨k,m,rfl⟩
  · exact ⟨k,Block.of_inside a⟩
  · exact ⟨k,.cap⟩
  · exact ⟨k,.row m⟩

theorem before (f : Floor.Full q) (pre : Outside.Prefix (cols q))
    (e : extended.toOrdinary q.1 = some q.2) : Prior q := by
  left
  rcases (extended_iff _ _).mp e with a|a
  · exact a
  exact of_domain (Outside.covered (Floor.pair f).2.2 pre a)

theorem initial (a : Reach K p) : (cols p)[2]? = some duo := by
  change (R4Validity.enc _).columns[2]? = _
  rw [← List.getElem?_take_of_lt (by decide : 2 < 3),(All.double a.good).base,Ord.Jcols];rfl

theorem insert_prefix (b : Last j p) (r : tierY p.1 = K) (t : Block K true q) :
    Outside.Prefix (cols (plug j p q)) := by
  obtain ⟨k,a⟩ := b.path
  have u := b.wide
  refine ⟨?_,(Outside.early b (by omega)).trans (initial a),?_⟩
  · change 4 < width (plug j p q)
    rw [Floor.wide]
    change 4 < (place false j p q).2.cols.length
    rw [(Axis.site b r).measure t.inner]
    have := t.inner.columns.1;omega
  rcases u.eq_or_lt with rfl|l
  · exact .inl (Nest.first b q).single
  exact .inr ⟨_,(Outside.early b l).trans (a.adjacent le_rfl (by rw [b.len];omega))⟩

theorem append_prefix (a : Reach K p) (w : 3 < width p) (h : cols p <+: cols q)
    (l : width p < width q) : Outside.Prefix (cols q) := by
  refine ⟨show 4 < width q by omega,?_,.inr ⟨_,Floor.third a w h⟩⟩
  obtain ⟨_,e⟩ := h
  rw [← e,List.getElem?_append_left (show 2 < width p by omega)]
  exact initial a

theorem added_prefix (d : Floor.Added q) : Outside.Prefix (cols q) := by
  rcases d with ⟨k,p,a,w,rfl|⟨n,rfl⟩⟩
  · apply append_prefix a w
    · rw [Floor.single_cols];exact List.prefix_append _ _
    rw [width,width,Floor.single_cols,List.length_append,List.length_singleton];omega
  obtain ⟨_,_,_,y⟩ := Floor.duplicate a w n
  apply append_prefix a w
  · rw [y];exact List.prefix_append _ _
  rw [width,width,y,List.length_append,List.length_replicate];omega

theorem onFull (f : Floor.Full q) : extended.toOrdinary q.1 = some q.2 ↔ Prior q := by
  refine ⟨fun e => ?_,prior_extended⟩
  by_cases u : ∃ k, Block k false q
  · obtain ⟨k,s⟩ := u
    cases s with
    | figure a => exact .inl ⟨k,.start a⟩
    | cap => exact .inr (.inl ⟨k,rfl⟩)
    | row m => exact .inr (.inr ⟨k,m,rfl⟩)
    | attach b r t _ => exact before f (insert_prefix b r t) e
  exact before f (added_prefix ((Floor.exactly q).mp ⟨f,u⟩)) e

theorem intersection (q : Data) : stems.toOrdinary q.1 = some q.2 ∧
    extended.toOrdinary q.1 = some q.2 ↔ Prior q := by
  rw [Floor.full_graph]
  exact ⟨fun ⟨f,e⟩ => (onFull f).mp e,fun t => ⟨prior_stems t,prior_extended t⟩⟩

end R5Translator.Common
