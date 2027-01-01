import R5ZLetterCap

/-! 帽的严格保序。较大源在末数才领先时，须以其前驱的直接像作下界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {A B C D X Y : Table} {s t r v : Expr} {x y a j : ℕ} {h : Addr}

theorem word_prefix (e : Same (code s) (code t) (len s)) (b : len s ≤ len t) : s.val <+: t.val := by
  have f : Dynamics.take t (len s) = s := code_injective (by
    rw [code_take];exact take_eq e.symm (by simpa) (code_n s))
  exact List.prefix_iff_eq_take.mpr (congrArg Subtype.val f.symm)

theorem prefix_strict {u v : List ℕ} (h : u <+: v) (a : u.length < v.length) : List.Lex (· < ·) u v := by
  obtain ⟨w,rfl⟩ := h
  cases w with
  | nil => simp at a
  | cons x xs => simpa using (List.Lex.append_left (· < ·) (List.Lex.nil (a:=x) (l:=xs)) u)

theorem Split.common (p : Split A B a h x) (q : Split C D a h y)
    (f : Same A C (a+1)) : Same B D (a+1+1) := by
  have b := p.same.trans (f.trans q.same.symm)
  apply b.column
  intro k i l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|t
  · exact ⟨fun z => Table.lower q.link ((b.loc (Nat.lt_succ_self _)).mp (loc z)) (p.cap z),
      fun z => Table.lower p.link ((b.loc (Nat.lt_succ_self _)).mpr (loc z)) (q.cap z)⟩
  exact (p.early t).trans ((b (Nat.lt_succ_self _)).trans (q.early t).symm)

theorem common_earlier (p : Split A B a h x) (q : Split C D a h y)
    (f : A.Slide B a 1 x) (g : C.Slide D a 1 y)
    (l : a < j) (b : j ≤ x) (d : j ≤ y) (u : Same A C j) : Same B D (j+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have w := p.common q (u.restrict l)
  exact slide_same ((f.restrict b).source u.symm) (g.restrict d) (by omega) w

theorem Split.upper_at (p : Split A B a h x) (o : A.Ordered) (t : TallAt A a h x)
    (b : j ≤ x) : ∃ X, A.Slide X a 1 (j+1) ∧ Same X B (j+1) ∧ AtMost B X (j+1) := by
  rcases b.eq_or_lt with rfl|l
  · obtain ⟨X,v,e⟩ := p.ceiling o t
    exact ⟨X,v.slide,v.pre,e⟩
  exact ⟨B,(p.division o t).slide.restrict l,.refl _ _,(Agree.refl _ _).dom⟩

theorem Split.lower_at (q : Split C D a h y) (o : C.Ordered) (t : TallAt C a h y)
    (b : j ≤ y) (w : Same A C j) (s : A.Short j C j j) (z : A.Ordered) :
    ∃ F Y, F.Slide Y a 1 (j+1) ∧ Same D Y (j+1) ∧
      ((A.Short j F j j ∧ Y.AtMost D (j+1)) ∨ (A.AtMost F j ∧ Y.Short (j+1) D (j+1) (j+1))) := by
  rcases b.eq_or_lt with rfl|l
  · obtain ⟨_,_,_,_,p,r,m⟩ := q.lower
    exact ⟨p.down,r.down,m,r.down_same.symm,.inr ⟨p.no_between w z s,r.lt_down⟩⟩
  exact ⟨C,D,(q.division o t).slide.restrict l,.refl _ _,.inl ⟨s,(Agree.refl _ _).dom⟩⟩

theorem split_first (p : Split A B a h x) (q : Split C D a h y)
    (o : A.Ordered) (t : TallAt A a h x) (o' : C.Ordered) (t' : TallAt C a h y)
    (l : a < j) (b : j ≤ x) (d : j ≤ y) (u : Same A C j) (s : A.Short j C j j) :
    Same B D (j+1) ∧ B.Short (j+1) D (j+1) (j+1) := by
  have m := common_earlier p q (p.division o t).slide (q.division o' t').slide l b d u
  obtain ⟨X,k,r,w⟩ := p.upper_at o t b
  obtain ⟨F,Y,g,v,f⟩ := q.lower_at o' t' d u s o
  have a := r.trans (m.trans v)
  refine ⟨m,w.trans_earlier ?_⟩
  rcases f with ⟨f,z⟩|⟨e,z⟩
  · exact (Slide.strict_lt k g l a f).trans_dom z
  rcases a.total with y|y
  · exact y.trans_earlier z
  by_cases t : Match Y (j+1) X (j+1) (j+1)
  · exact t.symm.dom.trans_earlier z
  exact ((Slide.reflect_lt g k l a.symm ⟨y,t⟩).2.not_ge e).elim

theorem split_prefix (p : Split (code s) (code t) a h x) (q : Split (code r) (code v) a h y)
    (z : TallAt (code s) a h x) (w : TallAt (code r) a h y)
    (b : x < y) (u : Same (code s) (code r) (x+1)) : Dynamics.Lex t v := by
  have j := p.cut
  have f := p.division (code_order _) z
  have g := q.division (code_order _) w
  have k := common_earlier p q f.slide g.slide j le_rfl b.le (u.restrict (Nat.le_succ _))
  obtain ⟨X,d,s',e⟩ := p.upper_at (code_order _) z le_rfl
  have m := slide_same (d.source u.symm) (g.slide.restrict b) j.le
    ((s'.trans k).restrict (by omega))
  have c := e.trans (m.match_col (Nat.lt_succ_self _) _).dom
  have wt := (code_n _).symm.trans p.width
  have wv := (code_n _).symm.trans q.width
  by_cases t' : Match (code t) (x+1) (code v) (x+1) (x+1)
  · have a := word_prefix (s:=t) (t:=v) (by rw [wt];exact k.column t') (by omega)
    exact prefix_strict a (by unfold len at wt wv;omega)
  exact short_lex (by omega) (by omega) k ⟨c,t'⟩

theorem split_order (p : Split (code s) (code t) a h x) (q : Split (code r) (code v) a h y)
    (z : TallAt (code s) a h x) (w : TallAt (code r) a h y)
    (b : Same (code s) (code r) (a+1)) (lt : Dynamics.Lex s r) : Dynamics.Lex t v := by
  have l := (code_n _).symm.trans p.left
  have f := (code_n _).symm.trans q.left
  rcases first_difference (code s) (code r) (min (x+1) (y+1)) with e|⟨j,u,c,d⟩
  · rcases lt_or_ge x y with k|k
    · rw [min_eq_left (by omega : x+1 ≤ y+1)] at e
      exact split_prefix p q z w k e
    rw [min_eq_right (by omega : y+1 ≤ x+1)] at e
    have m := word_prefix (s:=r) (t:=s) (by rw [f];exact e.symm) (by omega)
    rcases k.eq_or_lt with rfl|k
    · have dr := code_injective (e.eq (by rw [code_n,l]) (by rw [code_n,f]))
      subst r;exact (lex_asymm lt lt).elim
    exact (lex_asymm lt (prefix_strict m (by unfold len at l f;omega))).elim
  rcases d with d|d
  · have j' : a < j := lt_of_not_ge fun m => d.2 (b.match_col (Nat.lt_succ_of_le m) _)
    obtain ⟨k,h'⟩ := split_first p q (code_order _) z (code_order _) w j' (by omega) (by omega) c d
    have tv := (code_n _).symm.trans p.width
    have vv := (code_n _).symm.trans q.width
    exact short_lex (by omega) (by omega) k h'
  exact (lex_asymm lt (short_lex (by omega) (by omega) c.symm d)).elim

theorem cap_order {d e : List ℕ} (u : AllHigh s) (k : AllHigh r) (p : Cap s d) (q : Cap r e)
    (l : Dynamics.Lex s r) : List.Lex (· < ·) d e := by
  obtain ⟨t,x,b,rfl⟩ := p
  obtain ⟨v,y,c,rfl⟩ := q
  have lt := split_order b c (u.tall b.cut (by rw [←code_n,b.left];omega))
    (k.tall c.cut (by rw [←code_n,c.left];omega)) (u.pre.trans k.pre.symm) l
  have a : t.val.take 2 = [1,2] := by simpa [List.take_take] using congrArg (List.take 2) (b.anchor u).first
  have f : v.val.take 2 = [1,2] := by simpa [List.take_take] using congrArg (List.take 2) (c.anchor k).first
  change List.Lex (· < ·) t.val v.val at lt
  rw [←List.take_append_drop 2 t.val,←List.take_append_drop 2 v.val,a,f] at lt
  exact List.lex_cons_iff.mp (List.lex_cons_iff.mp lt)
end R5Z.Letter
