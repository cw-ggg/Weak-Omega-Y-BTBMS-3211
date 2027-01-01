import R5ZStableYPacket
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

theorem cut_legal (a : Legal false pre g) (e : render g = v ++ t) (hi : Above 7 v)
    (k : Stop 7 t) : ∃ b, Legal false pre b ∧ render b = v := by
  induction a generalizing v with
  | nil => exact ⟨[],.nil _,(List.append_eq_nil_iff.mp e.symm).1.symm⟩
  | @keep pre g x m o l _ ih =>
    cases v with
    | nil => exact ⟨[],.nil _,rfl⟩
    | cons y v =>
      obtain ⟨rfl,z⟩ := List.cons.inj e
      obtain ⟨b,h,rfl⟩ := ih z (fun _ p => hi _ (.tail _ p)); exact ⟨_,.keep o l h,rfl⟩
  | @hole pre g m ds u p o f _ ih =>
    obtain rfl := p.plain rfl
    cases v with
    | nil => exact ⟨[],.nil _,rfl⟩
    | cons y v =>
      obtain ⟨h,⟨l,c⟩,_⟩ := p.data
      rw [render_hole,c,List.cons_append] at e
      obtain ⟨rfl,z⟩ := List.cons.inj e
      have ym : 7 < m+1 := hi _ List.mem_cons_self
      rw [c] at h
      have q : ∃ r, v = l ++ r ∧ render g = r ++ t := by
        rcases List.append_eq_append_iff.mp z with q|⟨r,d,u⟩
        · exact q
        cases r with
        | nil => exact ⟨[],by simp [d],u.symm⟩
        | cons i r =>
          have y := k i (by rw [u];rfl)
          have := h i (.tail _ (by rw [d];exact List.mem_append_right _ List.mem_cons_self));omega
      obtain ⟨r,rfl,q⟩ := q
      obtain ⟨b,a,rfl⟩ := ih q (fun _ j => hi _ (.tail _ (List.mem_append_right _ j)))
      have st : Stop m (render b) := by
        rw [q] at f;generalize render b = w at f ⊢;cases w with
        | nil => simp [Stop]
        | cons => exact f
      exact ⟨_,.hole p o st a,by rw [render_hole,c];rfl⟩

theorem prefix_legal (a : Stage w u v ys xs) : ∃ g, Legal false anchor g ∧ render g = v := by
  obtain ⟨_,_,_,g,_,y,d⟩ := reread a.head.1 a.read a.native
  have e : render g = u := List.append_cancel_left (as:=anchor) (d.symm.trans a.body)
  exact cut_legal y (e.trans a.eq) a.high.1 (stop a.seven)

theorem hat_names (a : Legal false pre g) (l : Above 7 (render g))
    (h : ∀ i ∈ (render g).head?, ¬ hidden ⟨pre.reverse,j⟩ i) (b : (render g).length ≤ n) :
    values (sweep false n pre (Outer.Y.hat ⟨pre.reverse,j⟩ (render g))) = values g := by
  induction a generalizing n j with
  | nil => cases n <;> rfl
  | @keep pre g x m o k _ ih =>
    rw [render_keep,List.length_cons] at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have d : delta ⟨pre.reverse,j⟩ x = x - m := by
      rw [delta,if_neg (h x rfl)];exact congrArg (x - ·) (owner_eq o)
    change m+1 < x at k
    have e : advance ⟨pre.reverse,j⟩ x = ⟨(pre ++ [x]).reverse,0⟩ := by
      rw [advance,if_neg (h x rfl),d,if_neg (by omega)];simp
    have r := ih (n:=n) (j:=0) (fun _ y => l _ (.tail _ y)) (by simp [Outer.Y.hidden]) (by omega)
    rw [render_keep,values_keep]
    cases z : render g with
    | nil =>
      rw [z] at r
      by_cases p : delta ⟨pre.reverse,j⟩ x = 3
      · rw [R5ZRaisedY.skip_low p,←r];cases n <;> rfl
      rw [Outer.Y.hat_one,if_neg p,sweep_cons,o]
      simp only [limit,Bool.false_eq_true,if_false,if_neg k.not_ge,values_keep];exact r
    | cons y t =>
      rw [Outer.Y.hat_cons,e,sweep_cons,o]
      simp only [limit,Bool.false_eq_true,if_false,if_neg k.not_ge,values_keep];rwa [z] at r
  | @hole pre g m ds v p o s _ ih =>
    obtain rfl := p.plain rfl
    obtain ⟨hi,⟨t,q⟩,_,z⟩ := p.data
    change emit _ = (m+1) :: t at q
    rw [q] at hi z ih
    rw [render_hole,q,List.cons_append] at h l b ⊢
    have l' := l _ List.mem_cons_self
    have d : delta ⟨pre.reverse,j⟩ (m+1) = 1 := by
      rw [delta,if_neg (h _ rfl)]
      change m+1-Outer.Y.owner (m+1) pre.reverse = 1
      rw [owner_eq (x:=m+1) o];omega
    have e : advance ⟨pre.reverse,j⟩ (m+1) = ⟨(pre ++ [m+1]).reverse,m⟩ := by
      rw [advance,if_neg (h _ rfl),d];simp
    have eq : Outer.Y.hat ⟨pre.reverse,j⟩ ((m+1) :: (t ++ render g)) =
        (m+1) :: Outer.Y.hat (advance ⟨pre.reverse,j⟩ (m+1)) (t ++ render g) := by
      cases t ++ render g <;> simp [d]
    rw [List.length_cons,List.length_append] at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have y : Above m t := fun _ b => hi _ (.tail _ b)
    have r := ih (n:=n) (j:=m) (fun _ z => l _ (.tail _ (List.mem_append_right t z)))
      (fun _ z e => (s _ z).not_gt e.2) (by omega)
    have st : Stop m (Outer.Y.hat ⟨(pre ++ (m+1)::t).reverse,m⟩ (render g)) := by
      generalize render g = w at s ⊢
      cases w with
      | nil => simp [Stop]
      | cons x w =>
        have := s x rfl;cases w <;> simp [Stop] <;> first | omega | split <;> omega
    rw [eq,e,hat_tail y (by omega),List.append_assoc,List.singleton_append,sweep_cons,
      show owner pre (m+1) = some m from o]
    simp only [limit,Bool.false_eq_true,if_false,le_refl,if_true,(cut y st).1,(cut y st).2,z,values_hole,r]

def LocalBlock (x d : Word) := ∃ v g, x = 7 :: v ∧ Above 7 v ∧ Legal false [1,2,4,7] g ∧
    render g = v ∧ values g = names d

theorem local_block (a : Stage w u v ys xs) (m : x ∈ xs) (p : Pair x d) : LocalBlock x d := by
  obtain ⟨s,e,t⟩ := twin_block a m
  obtain ⟨b,q⟩ := t.project
  obtain ⟨_,rfl,y⟩ := a.seven _ m
  obtain ⟨z,f,k⟩ := q.double t e y
  have j := (raw_pair (a.seven _ m) e t q f k).2.1
  obtain rfl := Option.some.inj (j.symm.trans (grid_spec p.1 p.2).1)
  obtain ⟨g,l,r,n⟩ := local_names q t p.2 f e
  exact ⟨_,g,rfl,y,l,r,n⟩

theorem parts_names (f : Pairs xs ds) (l : ∀ x ∈ xs, ∀ d, Pair x d → LocalBlock x d)
    (a : owner pre 7 = some 4) (b : xs.flatten.length ≤ n) :
    values (sweep false n pre xs.flatten) = ds.flatMap names := by
  induction f generalizing pre n with
  | nil => cases n <;> rfl
  | @cons x d xs ds p _ ih =>
    obtain ⟨v,g,rfl,h,q,rfl,e⟩ := l _ List.mem_cons_self _ p
    have k : Sevens xs := by
      intro x m
      obtain ⟨d,_,p⟩ := Table.memberLeft (by assumption : Pairs xs ds) m
      obtain ⟨v,_,eq,a,_⟩ := l _ (.tail _ m) _ p
      exact ⟨v,eq,a⟩
    have sh : R5ZTreeSY.Shadow 7 0 [1,2,4,7] (pre ++ [7]) := by
      intro x h m e
      have q : 7 = m := by simpa [owner,List.find?_cons,h] using e
      subst m;simp [owner,List.reverse_append,h]
    rw [List.flatten_cons,List.length_append,List.length_cons] at b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨j,jl,y⟩ := R5ZTreeSY.segment q h sh (stop k) (n:=n) (by omega)
    simp only [Nat.add_zero,show (render g).map (fun i => i) = render g from List.map_id _] at y
    have o : owner (pre ++ [7] ++ render g) 7 = some 4 := by
      rw [bypass h le_rfl];simpa [owner,List.reverse_append] using a
    rw [List.flatten_cons,List.cons_append,sweep_cons,a,List.flatMap_cons]
    rw [e,ih (fun _ m => l _ (.tail _ m)) o jl] at y
    exact y

theorem upper_split (a : Stage w u v ys xs) (p : Pairs xs ds) :
    names (4 :: u) = names (cap v) ++ ds.flatMap names ∧
    visible (4 :: u) = visible (cap v) + weight ds ∧ 0 < visible (cap v) := by
  obtain ⟨g,q,rfl⟩ := prefix_legal a
  have h := a.high.1
  obtain ⟨j,l,y⟩ := R5ZTreeSY.segment q h (R5ZTreeSY.shadow [1,2] (by decide : 4 ≤ 7) 0)
    (stop a.seven) le_rfl
  simp only [Nat.add_zero,show (render g).map (fun i => i) = render g from List.map_id _] at y
  have o : owner ([1,2] ++ [4] ++ render g) 7 = some 4 := by rw [bypass h le_rfl];rfl
  rw [parts_names p (fun _ m _ h => local_block a m h) o l] at y
  have z : names (cap (render g)) = values g := by
    rw [names,cap,at_four,hat_length]
    exact hat_names q h (j:=0) (by simp [Outer.Y.hidden]) le_rfl
  have r : names (4::u) = names (cap (render g)) ++ ds.flatMap names := by
    rw [z,a.eq,names,at_four,List.length_append];exact y
  have f := pairs p
  have i : LettersOK ds := fun _ m => R5ZYFirst.native_iff.mp (f.2.2.2.1 _ m)
  refine ⟨r,?_⟩
  unfold visible
  rw [r,z,mass_append,a.eq,List.length_cons,List.length_append,f.2.2.2.2,
    weight_flat i,cap,List.length_cons,hat_length,split q];omega
end R5ZStableY
