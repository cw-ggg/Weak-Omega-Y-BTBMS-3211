import R5ZRenameYChunk
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRenameY
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun
variable {x m n : ℕ} {a b c d u v w z t pre : Word} {G : Word → Word → Prop}

inductive Walk (G : Word → Word → Prop) : Word → Word → Word → Prop where
  | done (pre : Word) : Walk G pre [] []
  | keep {pre : Word} {x m : ℕ} {u v : Word} (o : owner pre x = some m) (b : m+1 < x)
      (next : Walk G (pre ++ [x]) u v) : Walk G pre (x::u) (x::v)
  | hole {pre : Word} {m : ℕ} {a b u v : Word} (p : Pair G a b) (o : owner pre (m+1) = some m)
      (s : Stop m u) (r : Stop m v) (next : Walk G (pre ++ lowOut m a) u v) :
      Walk G pre (lowOut m a ++ u) (lowOut m b ++ v)

theorem mismatch (h : owner pre x = some n) (l : n+1 < x)
    (o : owner pre (m+1) = some m) : x ≠ m+1 := by
  intro e;rw [e,o] at h;have := Option.some.inj h;omega

theorem Walk.order (k : Increasing Y.score Y.score G) (h : Walk G pre u v) (q : Walk G pre w z) :
    u < w ↔ v < z := by
  induction h generalizing w z with
  | done =>
    cases q with
    | done => rfl
    | keep => exact iff_of_true List.Lex.nil List.Lex.nil
    | @hole _ m _ _ _ _ p =>
      obtain ⟨_,e⟩ := start p.left p.live m
      obtain ⟨_,f⟩ := start p.right p.live' m
      rw [e,f]; exact iff_of_true List.Lex.nil List.Lex.nil
  | @keep pre x _ u v o l _ ih =>
    cases q with
    | done => simp
    | @keep _ y _ _ _ _ _ t =>
      by_cases e : x = y
      · subst y;simpa using ih t
      simp [List.cons_lt_cons_iff,e]
    | @hole _ m _ _ _ _ p g =>
      obtain ⟨_,e⟩ := start p.left p.live m
      obtain ⟨_,f⟩ := start p.right p.live' m
      simp [e,f,List.cons_lt_cons_iff,mismatch o l g]
  | @hole pre m a b u v p o s r _ ih =>
    obtain ⟨_,e⟩ := start p.left p.live m
    obtain ⟨_,f⟩ := start p.right p.live' m
    cases q with
    | done => simp
    | keep g l => simp [e,f,List.cons_lt_cons_iff,(mismatch g l o).symm]
    | @hole _ n c d _ _ j _ i h t =>
      by_cases y : m = n
      · subst n;apply Pair.append k p j s r i h
        intro z;rw [←z] at t;exact ih t
      obtain ⟨_,g⟩ := start j.left j.live n
      obtain ⟨_,l⟩ := start j.right j.live' n
      simp [e,f,g,l,List.cons_lt_cons_iff,y]

theorem Walk.first (h : Walk G pre u v) : u.head? = v.head? := by
  cases h with
  | done => rfl
  | keep => rfl
  | @hole _ m _ _ _ _ p =>
    obtain ⟨_,e⟩ := start p.left p.live m
    obtain ⟨_,f⟩ := start p.right p.live' m
    rw [e,f];rfl

theorem walk_legal {g : Zones} {ys : Blocks} (h : Legal false pre g)
    (f : List.Forall₂ (Pair G) (values g) ys) : Walk G pre (render g) (render (refill g ys)) := by
  induction h generalizing ys with
  | nil => exact .done _
  | keep o l _ ih => exact .keep o l (ih f)
  | @hole pre g m ds v a o s _ ih =>
    obtain rfl := a.plain rfl
    rw [values_hole] at f
    cases f with
    | @cons _ _ _ ys p t =>
      have h := ih t
      have r : R5ZZoneYRun.Stop m (render (refill g ys)) := by unfold R5ZZoneYRun.Stop;rw [←h.first];exact s
      exact .hole p o s r h

variable {f : Word → Option Word}

theorem restrict (k : Increasing Y.score Y.score G) (r : ∀ x y, Used w f x y → G x y) :
    Increasing Y.score Y.score (Used w f) :=
  ⟨fun e => k.fixed (r _ _ e),fun h g => k.lt (r _ _ h) (r _ _ g)⟩

theorem pairs {ys : Blocks} (i : R5ZYZone.Internal w) (k : Increasing Y.score Y.score G)
    (r : ∀ x y, Used w f x y → G x y) (h : (names w).mapM (words.rename f) = some ys) :
    List.Forall₂ (Pair G) (names w) ys := by
  apply List.forall₂_iff_get.mpr
  have a := Table.map_iff.mp h
  refine ⟨a.length_eq,?_⟩
  intro j b c
  have l := List.getElem_mem b
  obtain ⟨p,v,q⟩ := renamed_one i (restrict k r) l ((List.forall₂_iff_get.mp a).2 j b c)
  exact ⟨native_names i _ l,p,positive i _ l,v,q.sub r⟩

theorem fits {ys : Blocks} (i : R5ZYZone.Internal w) (k : Increasing Y.score Y.score (Used w f))
    (h : (names w).mapM (words.rename f) = some ys) : R5ZZoneYRun.Fits (atHead false w) ys := by
  have p := pairs i k (fun _ _ => id) h
  have good (v) (m : v ∈ ys) : Point v ∧ v ≠ [] := by
    obtain ⟨_,_,q⟩ := Table.memberRight p m
    exact ⟨q.right,q.live'⟩
  exact fits_pos p.length_eq (fun _ m => (good _ m).1) (fun _ m => (good _ m).2)

theorem walk (i : R5ZYZone.Internal w) (k : Increasing Y.score Y.score G)
    (r : ∀ x y, Used w f x y → G x y) (e : rename f w = some t) :
    Walk G [1,2] w t := by
  obtain ⟨ys,h,rfl⟩ := Option.map_eq_some_iff.mp e
  have d := pairs i k r h
  obtain ⟨g,a,b,u⟩ := actual i false
  rw [names,a] at d
  change Walk G _ w (dropBase (render (refill (atHead false w) ys)))
  rw [a,u];exact .keep (m:=2) rfl (by decide) (walk_legal b d)

theorem order (i : R5ZYZone.Internal w) (j : R5ZYZone.Internal u)
    (k : Increasing Y.score Y.score (fun a b => Used w f a b ∨ Used u f a b))
    (e : rename f w = some t) (d : rename f u = some v) : w < u ↔ t < v :=
  Walk.order k (walk i k (fun _ _ => Or.inl) e) (walk j k (fun _ _ => Or.inr) d)

end R5ZRenameY
