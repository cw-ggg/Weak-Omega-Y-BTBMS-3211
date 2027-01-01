import R5ZRaiseGridYNames
import R5ZTreeSYScan
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
variable {s t : Expr} {g : Zones} {u v w r x y z pre d : Word} {ys xs ds : Blocks}

theorem after_seven (h : Legal false pre g) (f : Above 6 (render g)) (k : 6 ∉ pre)
    (e : render g = z ++ 7 :: r) : ∃ a, Legal false (pre ++ z ++ [7]) a ∧
    render a = r ∧ values a ⊆ values g := by
  induction h generalizing z with
  | nil => change [] = _ at e;simp at e
  | @keep pre g x m o l a ih =>
    rw [render_keep] at e f
    cases z with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rw [List.append_nil];exact ⟨g,a,rfl,List.Subset.refl _⟩
    | cons i z =>
      obtain ⟨rfl,q⟩ := List.cons.inj e
      simpa [values_keep] using ih (fun _ m => f _ (.tail _ m)) (by
        have := f x List.mem_cons_self;simp [k,show 6 ≠ x by omega]) q
  | @hole pre g m ds v a o _ _ ih =>
    rw [render_hole] at f e;rw [above_append] at f
    obtain rfl := a.plain rfl
    obtain ⟨lo,⟨t,w⟩,_⟩ := a.data
    have c : 7 ≤ m := by
      have y : 6 < m+1 := f.1 _ (by rw [w];simp [leading])
      have x : m ≠ 6 := fun v => k (v ▸ List.mem_reverse.mp (List.mem_of_find?_eq_some o))
      omega
    have y : ∃ p, z = emit (.hole m [] v) ++ p ∧ render g = p ++ 7 :: r := by
      rcases List.append_eq_append_iff.mp e with h|⟨p,j,q⟩
      · exact h
      cases p with
      | nil => exact ⟨[],by simp [j],q.symm⟩
      | cons a p =>
        have b : 7 ∈ emit (.hole m [] v) := by rw [j];exact List.mem_append_right _ (by rw [←(List.cons.inj q).1];simp)
        exact ((lo _ b).not_ge c).elim
    obtain ⟨p,rfl,q⟩ := y
    have nk : 6 ∉ pre ++ emit (.hole m [] v) := fun m => (List.mem_append.mp m).elim k
      (fun y => (f.1 _ y).false)
    obtain ⟨b,j,u,l⟩ := ih f.2 nk q
    rw [←List.append_assoc]
    exact ⟨b,j,u,fun _ m => List.mem_cons_of_mem _ (l m)⟩

theorem local_names (q : Projection s t) (p : Twin t) (i : Internal d)
    (e : s.val = fullHead d) (h : t.val = base (7 :: x)) :
    ∃ g, Legal false [1,2,4,7] g ∧ render g = x ∧ values g = names d := by
  obtain ⟨g,z,a,k⟩ := actual i false
  obtain ⟨_,f,l⟩ := i.1
  rw [k] at e f
  rw [←(List.cons.inj f).2] at l
  obtain ⟨b,y,j,m⟩ := project_legal q p (input_raw e ⟨_,rfl,l⟩).strong a e (r:=[4]) rfl List.mem_cons_self l
  rw [h] at y j
  rw [names,z];exact ⟨_,y,j,m⟩

theorem upper_names (a : Stage w u v ys xs) (f : u = z ++ 7 :: (x ++ r)) (k : Above 7 x)
    (st : R5ZZoneYRun.Stop 7 r) (j : Legal false [1,2,4,7] g) (e : render g = x) :
    values g ⊆ names (4 :: u) := by
  subst x
  obtain ⟨_,_,_,h,_,y,d⟩ := reread a.head.1 a.read a.native
  have c : u = render h := List.append_cancel_left (as:=anchor) (a.body.symm.trans d)
  obtain ⟨b,l,m,n⟩ := after_seven y (by rw [←c];exact stage_high a) (by decide) (c.symm.trans f)
  have sh : R5ZTreeSY.Shadow 7 0 [1,2,4,7] ([1,2,4] ++ z ++ [7]) := by
    intro x h m e
    have q : 7 = m := by simpa [owner,List.find?_cons,h] using e
    subst m;simp [owner,List.reverse_append,h]
  obtain ⟨_,_,b'⟩ := R5ZTreeSY.segment j k sh st le_rfl
  simp only [Nat.add_zero,show (render g).map (fun x => x) = render g from List.map_id _] at b'
  have z' := l.scan (n:=(render g).length + r.length) (by rw [m,List.length_append])
  rw [m] at z';rw [z'] at b'
  rw [c,names,at_four,y.scan le_rfl]
  exact fun _ l => n (by rw [b'];exact List.mem_append_left _ l)

theorem block_names (a : Stage w u v ys xs) (m : x ∈ xs) (p : Pair x d) :
    names d ⊆ names (4 :: u) := by
  obtain ⟨l,r,h⟩ := List.append_of_mem m
  have low : R5ZZoneYRun.Stop 7 r.flatten := stop (fun x k => a.seven x (by rw [h];simp [k]))
  obtain ⟨s,e,t⟩ := twin_block a m
  obtain ⟨b,q⟩ := t.project
  obtain ⟨_,rfl,y⟩ := a.seven _ m
  obtain ⟨z,f,k⟩ := q.double t e y
  have j := (raw_pair (a.seven _ m) e t q f k).2.1
  obtain rfl := Option.some.inj (j.symm.trans (grid_spec p.1 p.2).1)
  obtain ⟨g,l',r',n⟩ := local_names q t p.2 f e
  rw [←n];apply upper_names a (z:=v ++ l.flatten) _ y low l' r'
  rw [a.eq,h,List.flatten_append,List.flatten_cons,List.append_assoc];rfl

theorem finite (a : Stage w u v ys xs) (p : Pairs xs ds) :
    ∀ d ∈ ds, ∀ z ∈ supportLeaves d, ∃ i, z = Cantor.Codec.words.tag i := by
  intro d m z k
  obtain ⟨x,l,h⟩ := Cantor.Table.memberRight p m
  obtain ⟨y,r,b⟩ := member_directory.mp k
  exact a.finite _ (member_directory.mpr ⟨y,block_names a l h r,b⟩)
end R5ZRaiseGridY
