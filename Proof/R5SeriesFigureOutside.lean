import R5SeriesFigureFree

/-! 每个零父号母项下都有旧嵌套不能识别的点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Nest
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Series.Ord (Mk Jk)
open Grid (dbl)
variable {K k j i m n : ℕ} {p q : Data}

theorem Inside.min (a : Inside K p) : 3 ≤ p.2.cols.length := by
  cases a with
  | start f =>
    have z := f.good.wide
    rw [width,cols,R4Validity.columns,List.length_map] at z;exact z
  | attach b _ h _ =>
    rw [measure b h.matched];exact b.wide.trans (Nat.le_add_right _ _)

theorem Inside.four (a : Inside K p) (w : p.2.cols.length = 4) :
    (cols p)[3]? = some (dbl 2 (top p 3)) := by
  cases a with
  | start f => exact f.adjacent le_rfl (by rw [width,cols,R4Validity.columns,List.length_map,w];decide)
  | attach b _ h _ =>
    rw [measure b h.matched] at w
    have := h.min;have := b.wide;omega

theorem cap_excluded (a : Inside k q) (h : q.2 = (Power.cap K).2) : False := by
  rw [Power.raw_cap] at h
  have e : cols q = (code (Mk (K+1))).columns := by rw [cols,h];rfl
  rw [Ord.codeM,TBMS.Native.Expr.columns,Ord.Jcols] at e
  have w : q.2.cols.length = 4 := by
    have d := congrArg List.length e
    rw [cols,R4Validity.columns,List.length_map] at d;exact d
  have u := a.four w
  rw [e] at u;cases u

theorem row_excluded (a : Inside k q) (h : q.2 = (Power.row K (m+1)).2) : False := by
  rw [Power.raw_row] at h
  have e : cols q = (code (orow (K+1) (m+1))).columns := by rw [cols,h];rfl
  have v : (cols q)[3]? = some (dbl 0 0) := by
    rw [e,orow,Ord.M_children,Ord.Jcols,List.replicate_succ];rfl
  cases a with
  | start t =>
    have w : 3 < width q := (List.getElem?_eq_some_iff.mp v).1
    have f := v.symm.trans (t.adjacent le_rfl w);cases f
  | @attach j p q b _ _ _ =>
    have w := b.wide
    let t := first b q
    rcases w.eq_or_lt with rfl|w
    · have f := v.symm.trans t.single;cases f
    obtain ⟨_,u⟩ := b.path
    have c := u.adjacent (i:=3) le_rfl (by rw [b.len];omega)
    have d : (p.2.cols.take j).length = j := by rw [List.length_take,(LastSize b).2];omega
    rw [cols,plug,mountB,R4Validity.columns,BTBMS.Tree.cols,List.getElem?_map,
      List.getElem?_append_left (by omega),List.getElem?_take_of_lt w] at v
    rw [cols,R4Validity.columns,List.getElem?_map] at c
    have f := v.symm.trans c;cases f

theorem detach (b : Last j p) (r : tierY p.1 = K) (s : Local K q)
    (a : Inside k (plug j p q)) : ∃ t, Inside k t ∧ t.2 = q.2 := by
  have f := first b q
  generalize u : plug j p q = v at a f
  cases a with
  | start c => exact (f.not_reach c).elim
  | @attach i t a c _ w _ =>
    have d := first c a
    obtain rfl : j = i := (f.not_later d).antisymm (d.not_later f)
    have e : pullB j (plug j p q).2 = q.2 := (Axis.site b r).pull_B s
    rw [u,pull_B c w.matched] at e
    exact ⟨_,w,e⟩

theorem strict_source (b : Last j p) : ¬ Inside k (source j p) := by
  intro h
  obtain ⟨_,a,u⟩ := detach b rfl (Power.cap_matched _).localRank h
  exact cap_excluded a u

theorem strict_step (b : Last j p) (m : ℕ) : ¬ Inside k (next (source j p) (m+1)) := by
  rw [source_step b]
  intro h
  obtain ⟨_,a,u⟩ := detach b rfl (Power.row_matched _ _).localRank h
  exact row_excluded a u

theorem fresh (a : Block K false p) (v : ∀ k, ¬ Inside k p) :
    R5Translator.blocks.toOrdinary p.1 = some p.2 ∧ R5Translator.blocks.toWeak p.2 = some p.1 ∧
    R5Translator.EqualRank p.1 p.2 ∧ R5Translator.nested.toOrdinary p.1 = none ∧
      R5Translator.nested.toWeak p.2 = none := by
  obtain ⟨h,g,d⟩ := Block.pair a
  refine ⟨h,g,d,?_,?_⟩
  · by_contra t
    obtain ⟨x,m⟩ := Option.ne_none_iff_exists'.mp t
    obtain ⟨k,o⟩ := (graph _ _).mp m
    have z : p.2 = x := (d.identify o.rank).mp rfl
    subst x;exact v _ o
  by_contra t
  obtain ⟨s,m⟩ := Option.ne_none_iff_exists'.mp t
  obtain ⟨k,o⟩ := (graph _ _).mp ((inverse _ _).mpr m)
  have z : p.1 = s := (d.identify o.rank).mpr rfl
  subst s;exact v _ o

theorem source_pairs (b : Last j p) (m : ℕ) :
    ∀ q ∈ [source j p,next (source j p) (m+1)],
    R5Translator.blocks.toOrdinary q.1 = some q.2 ∧ R5Translator.blocks.toWeak q.2 = some q.1 ∧
    R5Translator.EqualRank q.1 q.2 ∧ R5Translator.nested.toOrdinary q.1 = none ∧
      R5Translator.nested.toWeak q.2 = none := by
  intro q a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl
  · exact fresh (source_start b) (fun _ => strict_source b)
  exact fresh (interval b _ [] (by simp)).2.1 (fun _ => strict_step b m)

end R5Series.Figure.Nest
