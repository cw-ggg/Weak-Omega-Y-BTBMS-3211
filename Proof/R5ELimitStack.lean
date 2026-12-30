import R5ELimitCross
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Global.Layers.ELimit
open R5Series
open R5Series.Figure (Data raw width)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
variable {a b u : Expr} {c d : Column} {p n j : ℕ} {x y z : Cut} {cs ds ts : List Column}

theorem above (h : Scope.top Scope.start 0 b p) : ∀ d ∈ b.columns.drop p, p ≤ Scope.headP d := by
  induction b using Expr.rec (motive_2:=fun _ => True) with
  | nil => simp [Expr.columns]
  | snoc b c ih _ =>
    rw [Scope.top,Scope.nextA] at h
    rw [Expr.columns]
    rcases le_or_gt p b.columns.length with l|l
    · obtain ⟨v,w⟩ := h.resolve_left (by omega)
      rw [List.drop_append_of_le_length l]
      intro d t
      rcases List.mem_append.mp t with t|t
      · exact ih w _ t
      obtain rfl := List.mem_singleton.mp t;exact v
    rw [List.drop_eq_nil_of_le (by rw [List.length_append,List.length_singleton];omega)];simp
  | _ => intros;trivial

theorem lifted (h : p ≤ Scope.headP d) (v : 0 < p) (l : 0 < n) :
    1 < Scope.headP (raiseColumn p n d) := by
  rw [Scope.headP,raised_entries,Scope.baseOf]
  rw [Scope.headP,Scope.baseOf] at h
  cases e : d.entries with
  | nil => rw [e] at h;exact (Nat.not_lt_of_ge h v).elim
  | cons x xs =>
    rw [e] at h
    change p ≤ x.1 at h
    change 1 < bump p n x.1
    rw [bump,if_neg h.not_gt];omega

theorem atLast (g : Generated ((b.snoc duo).snoc c)) (v : 1 < Scope.headP c) :
    ∃ t, (Column.snoc .nil (b.columns.length+1) t).entries <+: c.entries := by
  obtain ⟨p,t,h⟩ := Ordinary.first (show c ≠ .nil from by intro e;rw [e] at v;contradiction)
  have e : Scope.headP c = p := by obtain ⟨_,e⟩ := h;rw [Scope.headP,Scope.baseOf,← e];rfl
  have w := ((Scope.ok_snoc.mp (Scope.generated_ok g)).2.2 (p,t) (by
    obtain ⟨_,e⟩ := h;rw [← e];simp [Column.entries])).2.2.2.1
  rw [Scope.top,Scope.nextA] at w
  rw [e] at v
  obtain rfl : p = b.columns.length+1 := by simpa using w.resolve_right (fun z => v.not_ge z.1)
  exact ⟨_,h⟩

theorem nextCap {q : Data} (e : q.2 = x.val.val) (a : ((code x).snoc duo).columns ++ [c] <+: (code y).columns)
    (v : 1 < Scope.headP c) : OnB q := by
  have t := R4Prefix.columns (g:=R5PointAnchor.gen y) (y:=((code x).snoc duo).snoc c) a
  have g := R4Prefix.generated (R5PointAnchor.gen y) t
  obtain ⟨_,m⟩ := atLast g v
  obtain ⟨z,b,_⟩ := R5PointAnchor.of_path ((R4Prefix.head_bare g m).trans t)
  refine ⟨z,codeB.mpr ?_⟩
  rw [b,Expr.columns,Expr.columns,List.append_assoc,width,Figure.cols,e];rfl

def Follows (cs : List Column) := ∀ i, cs[i]? = some duo → ∃ c, cs[i+1]? = some c ∧ 1 < Scope.headP c

theorem follows_append (a : Follows cs) (b : Follows ds) : Follows (cs ++ ds) := by
  intro i h
  rcases lt_or_ge i cs.length with l|l
  · rw [List.getElem?_append_left l] at h
    obtain ⟨_,k,m⟩ := a i h
    exact ⟨_,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp k).1];exact k,m⟩
  rw [List.getElem?_append_right l] at h
  obtain ⟨_,k,m⟩ := b _ h
  exact ⟨_,by rw [List.getElem?_append_right (by omega),show i+1-cs.length=i-cs.length+1 by omega];exact k,m⟩

theorem block (h : ∀ d ∈ cs, 1 < Scope.headP d) (a : cs ≠ []) (b : Column) : Follows (b :: cs) := by
  intro i t
  cases i with
  | zero =>
    cases cs with
    | nil => contradiction
    | cons d ds => exact ⟨d,rfl,h d (by simp)⟩
  | succ i =>
    rw [List.getElem?_cons_succ] at t
    exact ((h _ (List.mem_of_getElem? t)).ne rfl).elim

theorem follows_loop {s : List Entry} (l : 0 < p) (v : p < b.columns.length)
    (h : Scope.top Scope.start 0 b p) (d : Column) (j n : ℕ) :
    Follows (loop ⟨p,b.columns.length+1,c,0,false⟩ ((Expr.ofColumns (b.columns.drop p)).snoc d) s j n) := by
  induction n generalizing j with
  | zero => simp [loop,Follows]
  | succ n ih =>
    rw [loop,prepend,if_neg (by simp)]
    simp only [replace,raised_columns,TBMSY.Band.list_columns]
    rw [List.cons_append.symm]
    refine follows_append (block ?_ ?_ _) (ih _)
    · intro d k;obtain ⟨r,m,rfl⟩ := List.mem_map.mp k
      exact lifted (above h _ m) l (Nat.mul_pos (by omega) (by omega))
    simp [v.not_ge]

theorem position (a : (code y).columns = cs ++ ds) (f : Follows ds)
    (m : (code x).columns ++ [duo] <+: (code y).columns) (l : cs.length ≤ (code x).columns.length)
    {q : Data} (e : q.2 = x.val.val) : OnB q := by
  let i := (code x).columns.length
  have d : (code y).columns[i]? = some duo := by
    obtain ⟨r,t⟩ := m
    rw [← t,List.getElem?_append_left (by simp [i])];exact List.getElem?_concat_length
  rw [a,List.getElem?_append_right l] at d
  obtain ⟨c,u,v⟩ := f _ d
  have t : (code y).columns[i+1]? = some c := by
    rw [a,List.getElem?_append_right (by unfold i;omega),show i+1-cs.length=i-cs.length+1 by unfold i;omega];exact u
  apply nextCap (y:=y) e _ v
  obtain ⟨r,g⟩ := m
  rw [← g,List.getElem?_append_right (by simp [i]),List.length_append,List.length_singleton,Nat.sub_self] at t
  cases r with
  | nil => contradiction
  | cons a r =>
    obtain rfl : a = c := Option.some.inj t
    exact ⟨r,by rw [← g,Expr.columns,List.append_assoc,List.append_assoc,List.append_assoc];rfl⟩

end R5Global.Layers.ELimit
