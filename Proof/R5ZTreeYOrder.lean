import R5ZTreeYPacket
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZTreeY
open R5Z.Letter hiding Stop
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone
variable {d e h k u v w x y : Word} {ds es : Blocks} {s t : Tree} {n : ℕ}

theorem low_lt (a : Point u) (b : Point v) : lowOut 4 u < lowOut 4 v ↔ u < v := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  obtain ⟨r,m,g,p,f⟩ := Weak.write Weak.strong_ok (Direct.read i).1
  obtain ⟨s,q,l,z,h⟩ := Weak.write Weak.strong_ok (Direct.read j).1
  have e := f.trans (Direct.read i).2
  have d := h.trans (Direct.read j).2
  have t := not_congr (q.compare l m g)
  rw [not_le,not_le,d,e] at t
  obtain ⟨_,r₀⟩ := m.start
  obtain ⟨_,s₀⟩ := q.start
  rw [←Named.words_order]
  change (Weak.thin StrongRun.strong (Direct.cnf (Roots.raw i))).tail.map (· + 3) <
      (Weak.thin StrongRun.strong (Direct.cnf (Roots.raw j))).tail.map (· + 3) ↔ _
  rw [R5Z.Thin.lex_shift,p,z];refine Iff.trans ?_ t.symm
  rw [r₀,s₀];simp

theorem head_lt (a : HeadShape h) (b : HeadShape k) (s : Stop 6 u) (lt : h < k) : h ++ u < k ++ v := by
  obtain ⟨_,rfl,_⟩ := a
  obtain ⟨_,rfl,c⟩ := b
  exact List.Lex.cons (extend_lt s c (List.lex_cons_iff.mp lt))

theorem mono_head (a : Internal d) (b : Internal e) (lt : d ≤ e) : treeHead d ≤ treeHead e := by
  obtain ⟨p,g,y,r⟩ := R5ZTreeY.decompose a
  obtain ⟨q,f,z,m⟩ := R5ZTreeY.decompose b
  by_contra! k
  have t := head_lt (v:=raw (parts d).1 (parts d).2) q.2 p.2 (raw_ok f z).2.1 k
  rw [←m,←r] at t;exact lt.not_gt t

theorem raw_lt (p : Pieces ds) (a : Point v) (b : Double d) (c : Double e)
    (r : d < e) : raw (d :: ds) v < raw (e :: es) u := by
  obtain ⟨_,rfl,_⟩ := b
  obtain ⟨_,rfl,m⟩ := c
  rw [raw_cons,raw_cons,List.map_cons,List.map_cons,List.cons_append,List.cons_append]
  apply List.Lex.cons
  apply extend_lt (raw_ok p a).2.1 _ ((R5Z.Thin.lex_shift _ _ _).mpr (List.lex_cons_iff.mp r))
  intro i h;obtain ⟨y,g,rfl⟩ := List.mem_map.mp h;have := m y g;omega

theorem Graph.unique (a : Graph ds u s) (b : Graph es v s) : ds = es ∧ u = v :=
  Prod.mk.inj ((a.write le_rfl).symm.trans (b.write le_rfl))

theorem Graph.strict (a : Graph ds u s) (b : Graph es v t) (r : Named.Before s t) : raw ds u < raw es v := by
  induction r generalizing ds es u v with
  | low l => cases a with | tail a => cases b with | tail b => exact (low_lt a b).mpr l
  | enter =>
    have m := b.data.1
    cases a with
    | tail a =>
      cases b
      obtain ⟨_,e,_⟩ := m.head
      rw [raw_cons,e,List.map_cons,List.cons_append]
      change lowOut 4 _ < _
      rcases (low_out a 4).2.2 with z|⟨_,z⟩
      · rw [z];exact List.Lex.nil
      rw [z];exact List.Lex.rel (by decide)
  | head l =>
    have m := a.data.1
    have n := b.data.1
    cases a with
    | node g y z =>
      cases b with
      | node h _ _ =>
        exact raw_lt m.tail z.data.2.1 m.head n.head (head_lt g.2 h.2 (raw_ok y.data.1 y.data.2.1).2.1 l)
  | kids _ ih =>
    have m := a.data.1
    have n := b.data.1
    cases a with
    | node _ y z =>
      cases b with
      | node _ p _ =>
        exact raw_lt m.tail z.data.2.1 m.head n.head ((R5Z.Thin.lex_left _ _ _).mpr (ih y p))
  | rest _ ih =>
    cases a with
    | node _ y z =>
      cases b with
      | node _ p q =>
        obtain ⟨rfl,rfl⟩ := y.unique p
        rw [raw_cons,raw_cons,R5Z.Thin.lex_left];exact ih z q

theorem Graph.order (a : Graph ds u s) (b : Graph es v t) : Named.Before s t ↔ raw ds u < raw es v := by
  refine ⟨a.strict b,fun h => ?_⟩
  rcases Named.trichotomy s t with l|rfl|l
  · exact l
  · obtain ⟨rfl,rfl⟩ := a.unique b;exact (lt_irrefl _ h).elim
  exact (h.not_ge (b.strict a l).le).elim

theorem Graph.next (a : Graph ds u s) (b : Graph es v t) (g : RealHead h)
    (r : ∀ e ∈ es, e ≤ h ++ raw ds u) : Named.Next h s t := by
  cases b with
  | tail => trivial
  | @node k ys x p _ _ _ j m _ =>
    have e := r _ List.mem_cons_self
    rcases lt_trichotomy k h with l|rfl|l
    · exact .inl l
    · refine .inr ⟨rfl,?_⟩
      rcases Named.trichotomy p s with v|v|v
      · exact .inr v
      · exact .inl v
      exact (e.not_gt ((R5Z.Thin.lex_left _ _ _).mpr (a.strict m v))).elim
    exact (e.not_gt (head_lt g.2 j.2 (raw_ok a.data.1 a.data.2.1).2.1 l)).elim
end R5ZTreeY
