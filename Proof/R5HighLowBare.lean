import R5HighLowRank

/-! 零尺度时所有高为空，直接按行内序号跟随父链。 -/
set_option autoImplicit false
namespace R5HighLow.Bare
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Relation
abbrev Rows := List (List ℕ)
def entry (p : ℕ) : Entry := (p+1,.nil)
def col (r : List ℕ) := Column.ofEntries (r.map entry)
def tree (X : Rows) := Expr.ofColumns (X.map col)
def Good (X : Rows) := Generated (tree X)

theorem columns (X : Rows) : (tree X).columns = X.map col := TBMSY.Band.list_columns _
theorem entries (r : List ℕ) : (col r).entries = r.map entry := R4Lower.entries _
theorem snoc (X : Rows) (r : List ℕ) : tree (X ++ [r]) = (tree X).snoc (col r) := by
  rw [tree,tree,List.map_append,Expr.ofColumns,List.foldl_append]; rfl
theorem push (r : List ℕ) (p : ℕ) : col (r ++ [p]) = (col r).snoc (p+1) .nil := by
  rw [col,col,List.map_append,Column.ofEntries,List.foldl_append]; rfl

variable {X Y : Rows} {i j p u v x c k : ℕ} {r t : List ℕ}

def Jump (X : Rows) (j i p : ℕ) : Prop := ∃ r, X[i]? = some r ∧ r[j]? = some p
abbrev Trail (X : Rows) (j : ℕ) := ReflTransGen (Jump X j)

theorem earlier (g : Good X) (h : Jump X j i p) : p < i := by
  obtain ⟨r,e,f⟩ := h
  have eq : (tree X).columns[i]? = some (col r) := by rw [columns,List.getElem?_map,e]; rfl
  obtain ⟨l,a⟩ := List.getElem?_eq_some_iff.mp eq
  obtain ⟨b,len,he⟩ := Scope.decomp _ l
  have ok := Scope.generated_ok g
  rw [he,a] at ok
  have bd := (Scope.ok_snoc.mp (Scope.ok_app.mp ok).1).2.2 (entry p) (by
    rw [entries]; exact List.mem_map.mpr ⟨p,List.mem_of_getElem? f,rfl⟩)
  have : p+1 < 0 + b.columns.length+1 := bd.2.1
  omega

theorem skip (c d : ℕ) (s q : List ℕ) :
    retain c d (s.map entry) (q.map entry) = (s.drop q.length).map entry := by
  induction s generalizing q with
  | nil => rw [List.map_nil,retain,List.drop_nil,List.map_nil]
  | cons p s ih =>
    cases q with
    | nil => rw [List.map_nil,List.map_cons,retain,List.length_nil,List.drop_zero,List.map_cons]
    | cons y q =>
      rw [List.map_cons,List.map_cons,retain,List.length_cons,List.drop_succ_cons]
      exact ih q

theorem adj (g : Good X) (h : Jump X j i p) (l : Jump X (j+1) i v) : Trail X (j+1) p v := by
  obtain ⟨r,e,f⟩ := h
  obtain ⟨s,d,b⟩ := l
  obtain rfl := Option.some.inj (d.symm.trans e)
  have eq : (tree X).columns[i]? = some (col s) := by rw [columns,List.getElem?_map,d]; rfl
  have hit (a u : ℕ) (ha : s[a]? = some u) : ((col s).entries[a]?).map Prod.fst = some (u+1) := by
    rw [entries,List.getElem?_map,ha]; rfl
  have route := R4Adjacent.generated g i _ eq j p v (hit _ _ f) (hit _ _ b)
  refine ReflTransGen.mono ?_ _ _ route
  rintro a z ⟨_,C,hc,hz⟩
  rw [columns,List.getElem?_map] at hc
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [entries,entries,← List.map_take,skip,List.length_take_of_le
    (List.getElem?_eq_some_iff.mp f).choose,List.getElem?_map,List.getElem?_drop,Nat.add_zero] at hz
  cases he : t[j+1]? with
  | none => rw [he] at hz; contradiction
  | some u =>
    rw [he] at hz
    have e' : u = z := Nat.succ.inj (Option.some.inj hz)
    exact ⟨_,ht,e' ▸ he⟩

theorem trail_le (g : Good X) (h : Trail X j i p) : p ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact (earlier g a).le.trans ih

theorem send {f : ℕ → ℕ} (g : Good X) (h : Trail X j i p) (l : i < x)
    (edge : ∀ {a b}, a < x → Jump X j a b → Trail Y j (f a) (f b)) : Trail Y j (f i) (f p) := by
  induction h with
  | refl => exact .refl
  | tail t a ih => exact ih.trans (edge ((trail_le g t).trans_lt l) a)

theorem lower_jump (g : Good X) (h : Jump X k i p) (le : j ≤ k) : Trail X j i p := by
  induction i using Nat.strong_induction_on generalizing p k with
  | h i ih =>
    induction k,le using Nat.le_induction generalizing p with
    | base => exact .single h
    | succ k l prev =>
      obtain ⟨r,e,b⟩ := h
      have lk : k < r.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp b).choose
      have a : Jump X k i r[k] := ⟨_,e,List.getElem?_eq_getElem lk⟩
      have t := adj g a (show Jump X (k+1) i p from ⟨_,e,b⟩)
      refine (prev a).trans ?_
      clear b
      induction t with
      | refl => exact .refl
      | tail t z it =>
        exact it.trans (ih _ ((trail_le g t).trans_lt (earlier g a)) z (Nat.le_succ_of_le l))

theorem weaken (g : Good X) (h : Trail X k i p) (le : j ≤ k) : Trail X j i p := by
  induction h with
  | refl => exact .refl
  | tail _ a ih => exact ih.trans (lower_jump g a le)

theorem after_first (l : Jump X j i p) (t : Trail X j i c) (lt : c < i) :
    Trail X j p c := by
  rcases t.cases_head with eq | ⟨a,h,q⟩
  · exact (lt.ne eq.symm).elim
  obtain ⟨r,e,hr⟩ := l
  obtain ⟨s,b,hs⟩ := h
  obtain rfl := Option.some.inj (e.symm.trans b)
  obtain rfl := Option.some.inj (hr.symm.trans hs)
  exact q

theorem keep (h : Trail (X ++ [r]) j i p) (g : Good (X ++ [r])) (lt : i < X.length) :
    Trail X j i p := by
  apply send (f:=id) g h lt
  rintro a b l ⟨s,u,v⟩
  rw [List.getElem?_append_left l] at u
  exact .single ⟨_,u,v⟩
end R5HighLow.Bare
