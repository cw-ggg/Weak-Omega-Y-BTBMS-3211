import R5ZCheckCrossBounds

/-! 把两侧开区间界传到统一入口，包括所有有限和、后继及局部指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5ZCheckCross
open R5Series R5Series.Figure R5Translator R5Global.Layers.ELimit.Global
open R5Global.Power (low)
open BTBMS (Forest Column Tree)
variable {s : List ℕ} {x : Forest} {p q : Data} {K k : ℕ}

theorem appendY {a : ℕ} (m : a ≤ 2) (ne : s ≠ []) (h : s < limitY K) :
    s ++ [a] < limitY K := by
  cases h with
  | nil => contradiction
  | rel e => exact .rel e
  | cons h =>
    apply List.Lex.cons
    cases h with
    | nil => exact .rel (by omega)
    | rel e => exact .rel e
    | cons h =>
      apply List.Lex.cons
      cases h with
      | nil =>
        rcases m.eq_or_lt with rfl|e
        · exact .cons .nil
        exact .rel e
      | rel e => exact .rel e
      | cons h =>
        apply List.Lex.cons
        cases h with
        | nil => exact .rel (by omega)
        | rel e => exact .rel e
        | cons h =>
          apply List.Lex.cons
          cases h with
          | nil => exact .rel (by omega)
          | rel e => exact .rel e
          | cons h =>
            apply List.Lex.cons
            cases h with
            | nil => exact .rel (by omega)
            | rel e => exact .rel e
            | cons e => cases e

theorem appendB {cs ds : List Column} {d : Column}
    (m : ∀ u ∈ ds, Tree.cmpCol compare d u = .lt) (h : Tree.cmpCols compare cs ds = .lt) :
    Tree.cmpCols compare (cs ++ [d]) ds = .lt := by
  induction ds generalizing cs with
  | nil => cases cs <;> contradiction
  | cons b bs ih =>
    cases cs with
    | nil => rw [List.nil_append,Tree.cmpCols,m b List.mem_cons_self];rfl
    | cons a as' =>
      rw [List.cons_append,Tree.cmpCols]
      rw [Tree.cmpCols] at h
      cases e : Tree.cmpCol compare a b with
      | lt => rfl
      | gt => rw [e] at h;contradiction
      | eq => rw [e] at h;exact ih (fun c j => m c (List.mem_cons_of_mem _ j)) h

theorem extendB {d : Column} (m : d = [] ∨ d = [(0,.empty)]) (ne : x ≠ .empty) (h : x < edge K) :
    Tree.node (x.cols ++ [d]) < edge K := by
  obtain ⟨c|⟨a,as'⟩⟩ := x
  · exact (ne rfl).elim
  change Tree.cmpCols compare (a :: as') (edge K).cols = .lt at h
  change Tree.cmpCols compare (a :: (as' ++ [d])) (edge K).cols = .lt
  simp only [edge,Program.header,R5TriProbe.L,Tree.cols,List.cons_append,List.nil_append] at h ⊢
  rw [Tree.cmpCols] at h ⊢
  cases e : Tree.cmpCol compare a [] with
  | lt => rfl
  | gt => rw [e] at h;contradiction
  | eq =>
    rw [e] at h
    apply appendB _ h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro u (rfl|rfl) <;> rcases m with rfl|rfl <;> rfl

theorem Bound.more (v : Bound K p) (e : EqualRank p.1 p.2) (l : p.1 ≠ [])
    {a : ℕ} {d : Column} (b : a ≤ 2) (m : d = [] ∨ d = [(0,.empty)]) : Bound K (R5Global.endAt a d p) := by
  intro t
  have w := v ((le_of_not_gt (List.prefix_append p.1 [a]).le).trans_lt t)
  exact ⟨appendY b l w.1,extendB m (mt (e.identify R5Global.empty).mpr l) w.2⟩

theorem Bound.next (v : Bound K p) (e : EqualRank p.1 p.2) : Bound K (R5Global.succ p) := by
  by_cases a : p.1 = []
  · have b := (e.identify R5Global.empty).mp a
    rw [R5Global.succ,a,b];exact fun _ => ⟨.cons .nil,rfl⟩
  exact v.more e a (by decide : 1 ≤ 2) (.inl rfl)

theorem Bound.cap (v : Bound K p) (e : EqualRank p.1 p.2) (a : R5Global.Atom p.1) : Bound K (R5Global.cap p) :=
  v.more e a.1 le_rfl (.inr rfl)

theorem Bound.plus (v : Bound K p) (a : R5Global.Head p) (e : EqualRank q.1 q.2)
    (l : q.1 < p.1 ++ [2]) : Bound K (R5Global.join p q) := by
  intro t
  have b := v ((le_of_not_gt (List.prefix_append p.1 q.1).le).trans_lt t)
  have g := a.join e l
  have w : (R5Global.join p q).1 < (R5Global.cap p).1 := by
    obtain ⟨y,_,r,_⟩ := e
    change p.1 ++ q.1 < p.1 ++ [2]
    rw [← r]
    apply List.Lex.append_left
    rcases y.val.property with u|⟨_,u,_⟩
    · rw [u];exact .nil
    rw [u];exact .rel (by decide)
  have c := appendY (le_refl 2) a.atom.1 b.1
  have d : (R5Global.cap p).2 < edge K := extendB (.inr rfl) (mt (a.rank.identify R5Global.empty).mpr a.atom.1) b.2
  exact ⟨w.trans c,((Gate.lt g (R5Global.cap_rank a)).mp w).trans d⟩

theorem single (h : (R5Global.after R5Global.nil).toOrdinary s = some x) : Bound K (s,x) := by
  obtain ⟨a,t,u⟩ := (R5Global.endY_iff _ _ _ _ _).mp h
  rw [t];exact Bound.next (p:=a) (nilBound u) (R5Global.nil.sound u)

open R5Global.Layers R5Global.Exponents R5Global.Layers.Beyond in
theorem rangeBound (h : ELimit.Global.Range Integration.source p) : Bound K p := by
  induction h with
  | @start p e =>
    rw [start_eq] at e
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · rcases (Translation.merge_iff _ _ _ _).mp u with q|q
      · exact baseBound q
      exact single q
    obtain ⟨k,d⟩ := (R5Global.seed_graph _ _).mp u
    change p = R5Global.stamp k at d
    rw [d];exact programBound (.seed k)
  | cap h a ih => exact ih.cap (ELimit.Global.rank _ h) a
  | put a b l _ _ =>
    obtain ⟨e,w,_⟩ := R5Global.Exponents.sound (ELimit.Global.rank _ a) (ELimit.Global.rank _ b) l
    exact window e w
  | move a l _ =>
    obtain ⟨e,w,_⟩ := Tier.sound (ELimit.Global.rank _ a) l
    exact window e w
  | jump a l _ =>
    obtain ⟨e,w⟩ := Jump.sound (ELimit.Global.rank _ a) l
    exact window e w.1.1
  | form a => obtain ⟨e,w,_⟩ := Higher.raised a.short;exact window e w
  | plus a b l _ _ _ _ =>
    obtain ⟨e,w,_⟩ := Higher.raised (Gate.Zero.sum a b l);exact window e w
  | plug a b l _ _ => obtain ⟨e,w,_⟩ := Higher.raised (Higher.small a b l);exact window e w
  | sum a b l _ _ _ _ => obtain ⟨e,w,_⟩ := lift_up (inner_add a b l);exact window e w.1
  | mul a l _ _ => obtain ⟨e,w,_⟩ := lift_up (times_inner a l);exact window e w.1
  | rise a b l _ _ => obtain ⟨e,w,_⟩ := lift_up (Eps.higher a b l);exact window e w.1
  | join a b l _ _ _ _ => obtain ⟨e,w,_⟩ := lift_up (Eps.raised_inner a b l);exact window e w.1
  | peak a b l _ _ => obtain ⟨e,w,_⟩ := lift_up (ELimit.valid a b l);exact window e w.1

theorem powerBound (h : R5Global.Closure.Power (powers Integration.source) p) : Bound K p := by
  induction h with
  | start e =>
    obtain ⟨_,z⟩ := (R5Global.Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp z with q|q
    · exact rangeBound ((power_graph _).mp q)
    exact single q
  | up h ih =>
    have e := (pair _ (R5Global.Closure.term _ h)).2.2
    exact ih.cap e ((R5Global.Closure.powers _).room ((R5Global.Closure.power_graph _).mpr h)).atom

theorem bound (h : unified.toOrdinary s = some x) : Bound K (s,x) := by
  suffices ∀ p, Domain Integration.source p → Bound K p from this (s,x) ((unified_graph s x).mp h)
  intro p r
  induction r with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact nilBound u
    exact rangeBound ((power_graph _).mp u)
  | up h ih => exact ih.next (pair _ h).2.2
  | add e h l _ => exact (powerBound ((R5Global.Closure.power_graph _).mp e)).plus ((R5Global.Closure.powers _).room e) (pair _ h).2.2 l

/-- 跨过末 10 后到下一种子以前的弱侧空隙。 -/
theorem gapLimit (a : limitY K ≤ s) (b : s < low (K+1)) : unified.toOrdinary s = none := by
  by_contra h
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp h
  exact a.not_gt (bound e b).1

theorem gapY (a : [1,K+4,3] ≤ s) (b : s < low (K+1)) : unified.toOrdinary s = none :=
  gapLimit ((show limitY K < [1,K+4,3] from .cons (.cons (.rel (by decide)))).le.trans a) b

/-- 末组三裸 1 及以后到下一种子以前的普通侧空隙。 -/
theorem gapB (a : edge K ≤ x) (b : x < R5TriProbe.L (K+2)) : unified.toWeak x = none := by
  by_contra h
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp h
  have f := (unified_inverse _ _).mpr e
  have v := (Gate.lt (unified.sound f) (R5Global.Exponents.stamp_rank (K+1))).mpr b
  exact a.not_gt (bound f v).2

end R5ZCheckCross
