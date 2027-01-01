import R5ZSupportYFive
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
open OneY.Normalization (pull pull_push)

def inverseSlot (g : Option Addr) := g.map (Addr.map (pull 1 1))

structure ReadPrefix (t s : Expr) (n : ℕ) : Prop where
  cut : 2 ≤ n
  width : len s = n
  init : s.val.take 2 = [1,2]
  early : ∀ ⦃j⦄, 1 < j → j < n → Slot (code s) 0 j (some G)
  rows : ∀ ⦃i j o⦄, 1 ≤ i → i < j → j < n → Slot (code t) (i+1) (j+1) o → Slot (code s) i j (inverseSlot o)
  pass : ∀ ⦃j⦄, 1 < j → j < n → num t.val (j+1) ≠ 5 ∧ ∀ i, ¬Mark t (j+1) i

theorem ReadPrefix.unique (b : ReadPrefix t s n) (g : ReadPrefix t r n) : s = r := by
  have z : Same (code s) (code r) 2 := by
    have eq : Dynamics.take s 2 = Dynamics.take r 2 := Subtype.ext (b.init.trans g.init.symm)
    have c := congrArg code eq;rw [code_take,code_take] at c
    exact (take_same _ _).symm.trans (by rw [c];exact take_same _ _)
  suffices h : ∀ j, 2 ≤ j → j ≤ n → Same (code s) (code r) j from
    code_injective ((h n b.cut le_rfl).eq ((code_n _).trans b.width) ((code_n _).trans g.width))
  intro j l
  induction j,l using Nat.le_induction with
  | base => exact fun _ => z
  | succ i y ih =>
    intro h
    have e := ih (by omega)
    apply e.column
    intro a j l
    rcases Nat.eq_zero_or_pos j with rfl|v
    · exact slot_cmp (b.early y h) (g.early y h) e l
    obtain ⟨_,z⟩ := slot_exists (code t) (j+1) (i+1)
    exact slot_cmp (b.rows v l h z) (g.rows v l h z) e l

theorem read_prefix (h : Input t) (z : BaseStrong s) (w : len s = n) (f : n+1 ≤ len t)
    (k : (code s).Slide (code t) 1 1 n) : ReadPrefix t s n := by
  subst n
  have e := z.thin
  have y := e.link
  refine ⟨z.wide,rfl,by obtain ⟨_,a⟩ := e.start;rw [a];rfl,?_,?_,?_⟩
  · intro j l b
    exact ⟨y (by omega) (b.trans_eq (code_n _).symm),fun _ v => (e.cross Nat.one_pos l.le v).1.le⟩
  · intro i j o a l b r
    obtain ⟨q,m⟩ := slot_exists (code s) i j
    rw [slot_unique r (slot_map k b a l m)]
    have eq : inverseSlot (q.map (Addr.map (push 1 1))) = q := by
      cases q
      · rfl
      simp only [inverseSlot,Option.map_some,Addr.map_map,
        show pull 1 1 ∘ push 1 1 = id from funext (pull_push 1 1),Addr.map_id]
    rwa [eq]
  intro j l b
  have u := z.resolve_left (by intro w;unfold len at b;rw [w] at b;simp at b;omega)
  exact ⟨exact_not_five h u (k.restrict b) l b (by omega),clean u (k.restrict b)
    (slot_four h.strong h.first) ((h.strong.pre (by decide : 1 < 2)).mpr (base_peak 0).bit) l⟩

def ReturnAt (t s : Expr) (n : ℕ) (v : Expr) :=
  (len t = n+1 ∧ v = s) ∨
  (n+1 < len t ∧ num t.val (n+1) = 5 ∧ v.val = s.val ++ [4]) ∨
  (n+1 < len t ∧ num t.val (n+1) ≠ 5 ∧ ∃ a p q, Bad t (n+1) (a+1) ∧
    (code t).Child (p+1) (n+1) ∧ (code s).Child q a ∧
    v.val = s.val ++ [num s.val p + 1 + num s.val a - num s.val q])

def AnchorY (d : Word) (v : Expr) := ∃ t s : Expr, ∃ n, t.val = 1 :: 2 :: d ∧
  ReadPrefix t s n ∧ ReturnAt t s n v


theorem ReturnAt.cut (e : ReturnAt t s n r) (v : ReadPrefix t u m) (b : 2 ≤ n)
    (k : m+1 ≤ len t) : m ≤ n := by
  by_contra! z
  obtain ⟨y,f⟩ := v.pass b z
  rcases e with ⟨a,_⟩|⟨_,a,_⟩|⟨_,_,_,_,_,a,_⟩
  · omega
  · exact y a
  exact f _ a.1

theorem ReturnAt.width (e : ReturnAt t s n r) : n+1 ≤ len t := by
  rcases e with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem AnchorY.unique (e : AnchorY d s) (g : AnchorY d r) : s = r := by
  obtain ⟨t,u,n,h,k,v⟩ := e
  obtain ⟨t',u',m,h',k',v'⟩ := g
  obtain rfl := Subtype.ext (h.trans h'.symm)
  obtain rfl := (v'.cut k k'.cut v.width).antisymm (v.cut k' k.cut v'.width)
  obtain rfl := k.unique k'
  rcases v with ⟨z,f⟩|⟨z,y,f⟩|⟨z,y,a,p,q,b,l,j,f⟩
  · exact f.trans ((v'.resolve_right (by rintro (⟨h,_⟩|⟨h,_⟩) <;> omega)).2.symm)
  · obtain ⟨_,_,w⟩ := (v'.resolve_left (fun h => z.ne h.1.symm)).resolve_right (fun h => h.2.1 y)
    exact Subtype.ext (f.trans w.symm)
  obtain ⟨_,_,_,_,_,b',l',j',w⟩ := (v'.resolve_left (fun h => z.ne h.1.symm)).resolve_left (fun h => y h.2.1)
  obtain rfl := Nat.succ.inj (b.unique b')
  obtain rfl := Nat.succ.inj (unique_child l l')
  obtain rfl := unique_child j j'
  exact Subtype.ext (f.trans w.symm)

theorem snip (h : len s = x+1) : s.val = s.val.take x ++ [num s.val x] := by
  rw [val_num (by omega : x < len s),←List.take_succ_eq_append_getElem,←h];exact List.take_length.symm

theorem Window.finish (g : Window s t r x) (h : Input t) : ReturnAt t (Dynamics.take s x) x s := by
  by_cases y : num t.val (x+1) = 5
  · exact .inr (.inl ⟨g.fits,y,(snip g.left).trans (by rw [g.five h y];rfl)⟩)
  obtain ⟨a,P,u,b⟩ := g.gap_exists h (.inl y)
  obtain ⟨p,_,z⟩ := g.source.parent g.cut (by rw [g.left];omega)
  obtain ⟨q,f⟩ := get_child g.source.toThin b.pos (P.left.trans_le (by rw [g.left];omega))
  refine .inr (.inr ⟨g.fits,y,_,_,_,b.bad,b.parent z,f.change (by rw [code_take];exact take_same _ _) P.left,?_⟩)
  change _ = s.val.take _ ++ [num (s.val.take _) _ + 1 + num (s.val.take _) _ - num (s.val.take _) _]
  rw [num_take _ z.path.lt,num_take _ P.left,num_take _ (f.path.lt.trans P.left),←bad_digit g.left g.source P z f]
  exact snip g.left

theorem anchor_min (h : Input t) (w : t.val = 1 :: 2 :: d) (f : Minimum t s) : AnchorY d s := by
  obtain ⟨b,r,k,y⟩ := f.1
  have e := f.pre k y
  have z := k.width
  have a := k.source.wide
  rcases e.tri with c|c|c
  · exact (y.not_gt (show r.val < t.val from short_lex (by omega : len s < len r) b e c)).elim
  · have p := word_prefix (s:=r) (t:=t) (by rw [z];exact e.column c) (by omega)
    have eq : r = t := Subtype.ext ((pre_le p).antisymm y)
    subst r
    exact ⟨_,_,_,w,read_prefix h k.source rfl b k.slide,.inl ⟨z,rfl⟩⟩
  have y : 2 < len s := a.lt_of_ne (by
    intro eq
    exact c.2 (k.start.symm.match_col (by omega : len s < 3) _))
  have m := k.source.resolve_left (by intro u;unfold len at y;rw [u] at y;contradiction)
  obtain ⟨x,l⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len s ≠ 0)
  have s' := k.slide
  rw [l] at e c z s'
  have g : Window s t r x := ⟨m,h.strong,l,z,by omega,s',e,f,c,h.first⟩
  have u : BaseStrong (Dynamics.take s x) := by
    rcases (show 2 ≤ x by omega).eq_or_lt with rfl|u
    · obtain ⟨_,z⟩ := m.start;left;change s.val.take 2 = _;rw [z];rfl
    exact .inr (m.take u (by omega))
  have v : len (Dynamics.take s x) = x := List.length_take.trans (min_eq_left (by change x ≤ len s;omega))
  refine ⟨_,_,_,w,read_prefix h u v (by omega) ?_,g.finish h⟩
  rw [code_take]
  apply ((s'.restrict (Nat.le_succ _)).source (take_same _ _)).target e
  intro i b;unfold push;split <;> omega
end R5Z.Letter.SupportY
