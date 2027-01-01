import R5ZTipOrderBT
import R5ZRenameYOrder

namespace R5ZTipOrder.Y
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5ZZoneYRun
open R5ZRenameY (start mismatch chunk_append low_order)
open R5ZTipCompress.YSide (frame decode_encode)
variable {a b c d u v w z pre : Word} {m : ℕ} {R : Word → Word → Prop}

theorem ones (n : ℕ) : Point (List.replicate n 1) := by
  obtain ⟨x,h,r⟩ := Weak.one_ok (a:=Sized.nil) Weak.strong_ok CrownThin.crownMap .empty
  have e : [1] = Roots.raw x := h
  have p : (List.range n).Pairwise (fun _ _ => (0 : Ordinal.{0}) ≤ 0) :=
    List.pairwise_lt_range.imp (fun _ => le_rfl)
  obtain ⟨y,g,_⟩ := Roots.write (fun _ => [1]) (fun _ => 0) (fun _ _ => ⟨x,e,r⟩) p
  refine ⟨y,?_⟩
  change Roots.raw y = _
  rw [←g]
  suffices ∀ l : List ℕ, l.flatMap (fun _ => [1]) = List.replicate l.length 1 by simpa using this (List.range n)
  intro l;induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.length_cons,List.replicate_succ,ih];rfl

def Ready (a : Word) := Point a ∧ a ≠ []

def Prepared (a : Word) := ∃ g, atHead false a = front g ∧ Legal false [1,2,4] g ∧ a = 4 :: render g

noncomputable def weak : Side Word := ⟨frame,Prepared,Ready,fun n => List.replicate (n+1) 1⟩

theorem install {xs : Blocks} (i : Prepared a) (l : (names a).length = xs.length) :
    frame.install (frame.body a) xs = some (replace a xs) := by
  obtain ⟨g,h,j,_⟩ := i
  have s : Signed (atHead false a) := by
    rw [h];simpa [front,Signed] using j.signed (by simp [Above])
  have e : ∀ t ds y, Cell.hole t ds y ∈ atHead false a → ds = [] := by
    rw [h];simpa [front] using j.no_kids
  change (values (atHead false a)).length = xs.length at l
  simp only [frame,decode_encode _ s e,refill_values l,if_true];rfl

theorem mount {x : Word} {xs : Blocks} (i : Fits weak x xs.length) (p : All Ready xs) :
    ∃ h, Put weak x xs h := by
  obtain ⟨a,k,rfl,l⟩ := i
  have h : Prepared a := k
  have m := install h (xs:=xs) l
  obtain ⟨g,e,j,_⟩ := h
  have f : R5ZZoneYRun.Fits (atHead false a) xs :=
    fits_pos l (fun _ z => (p _ z).1) (fun _ z => (p _ z).2)
  rw [e] at f
  have v : atHead false (replace a xs) = refill (atHead false a) xs := by
    change atHead false (dropBase (render (refill (atHead false a) xs))) = _
    rw [e];exact j.reread f
  refine ⟨_,m,?_,?_,?_⟩
  · refine ⟨refill g xs,by rw [v,e];rfl,(j.transfer (ys:=xs) f (fun _ _ _ _ => rfl)).1,?_⟩
    change dropBase (render (refill (atHead false a) xs)) = _
    rw [e];rfl
  · exact congrArg R5ZTipCompress.YSide.encode ((congrArg body v).trans (refill_shape _ _).1)
  exact (congrArg values v).trans (refill_values l)

structure Slot (R : Word → Word → Prop) (a b : Word) : Prop where
  left : Point a
  right : Point b
  live : a ≠ []
  live' : b ≠ []
  pair : R a b

def Increasing (R : Word → Word → Prop) := ∀ ⦃u v w z⦄, R u v → R w z → (u < w ↔ v < z)

theorem low (p : Point a) (q : Point b) (m : ℕ) : lowOut m a < lowOut m b ↔ a < b := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  rw [low_order ⟨i,rfl⟩ ⟨j,rfl⟩,(Codec.words_ok.read i).2,(Codec.words_ok.read j).2]
  exact Named.words_order i j

theorem Slot.order (k : Increasing R) (p : Slot R a b) (q : Slot R c d) (m : ℕ) :
    lowOut m a < lowOut m c ↔ lowOut m b < lowOut m d := by
  rw [low p.left q.left,low p.right q.right];exact k p.pair q.pair

/- 将 R5ZRenameY 的分段比较推广到整片保序替换。 -/
theorem Slot.append (k : Increasing R) (p : Slot R a b) (q : Slot R c d)
    (su : Stop m u) (sv : Stop m v) (sw : Stop m w) (sz : Stop m z)
    (next : lowOut m a = lowOut m c → (u < w ↔ v < z)) :
    lowOut m a ++ u < lowOut m c ++ w ↔ lowOut m b ++ v < lowOut m d ++ z := by
  have i := Slot.order k p q m
  have j := Slot.order k q p m
  rcases lt_trichotomy (lowOut m a) (lowOut m c) with l|e|l
  · exact iff_of_true (chunk_append l (low_out q.left _).1 su _) (chunk_append (i.mp l) (low_out q.right _).1 sv _)
  · have r : lowOut m b = lowOut m d := le_antisymm
      (le_of_not_gt (fun f => (j.mpr f).ne e.symm)) (le_of_not_gt (fun f => (i.mpr f).ne e))
    rw [e,r,Thin.lex_left,Thin.lex_left];exact next e
  exact iff_of_false (chunk_append l (low_out p.left _).1 sw _).not_gt
    (chunk_append (j.mp l) (low_out p.right _).1 sz _).not_gt

inductive Walk (R : Word → Word → Prop) : Word → Word → Word → Prop where
  | done (pre : Word) : Walk R pre [] []
  | keep {pre : Word} {x m : ℕ} {u v : Word} (o : owner pre x = some m) (b : m+1 < x)
      (next : Walk R (pre ++ [x]) u v) : Walk R pre (x::u) (x::v)
  | hole {pre : Word} {m : ℕ} {a b u v : Word} (p : Slot R a b) (o : owner pre (m+1) = some m)
      (s : Stop m u) (r : Stop m v) (next : Walk R (pre ++ lowOut m a) u v) :
      Walk R pre (lowOut m a ++ u) (lowOut m b ++ v)

theorem Walk.order (k : Increasing R) (h : Walk R pre u v) (q : Walk R pre w z) :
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
      · subst n;apply Slot.append k p j s r i h
        intro z;rw [←z] at t;exact ih t
      obtain ⟨_,g⟩ := start j.left j.live n
      obtain ⟨_,l⟩ := start j.right j.live' n
      simp [e,f,g,l,List.cons_lt_cons_iff,y]

theorem Walk.first (h : Walk R pre u v) : u.head? = v.head? := by
  cases h with
  | done => rfl
  | keep => rfl
  | @hole _ m _ _ _ _ p =>
    obtain ⟨_,e⟩ := start p.left p.live m
    obtain ⟨_,f⟩ := start p.right p.live' m
    rw [e,f];rfl

theorem walk_legal {g : Zones} {ys : Blocks} (h : Legal false pre g)
    (f : List.Forall₂ (Slot R) (values g) ys) : Walk R pre (render g) (render (refill g ys)) := by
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

theorem ready (h : Prepared a) : All Ready (names a) := by
  obtain ⟨g,e,j,t⟩ := h
  rw [names,e];change All Ready (values g)
  clear e t
  generalize ([1,2,4] : Word) = pre at j
  induction j with
  | nil => simp [All,values]
  | keep _ _ _ ih => exact ih
  | @hole _ _ t ds v q _ _ _ ih =>
    rw [values_hole]
    exact List.forall_mem_cons.mpr ⟨⟨q.point,mt (empty_iff q.point t).mpr (q.live (q.plain rfl))⟩,ih⟩

theorem walk (a₀ : Prepared a) (b₀ : Prepared b) (h : frame.body a = frame.body b)
    (e : List.Forall₂ R (names a) (names b)) : Walk R [1,2] a b := by
  have p := ready a₀
  have q := ready b₀
  have s : List.Forall₂ (Slot R) (names a) (names b) := by
    obtain ⟨l,g⟩ := List.forall₂_iff_get.mp e
    refine List.forall₂_iff_get.mpr ⟨l,?_⟩
    intro i u v
    exact ⟨(p _ (List.getElem_mem u)).1,(q _ (List.getElem_mem v)).1,
      (p _ (List.getElem_mem u)).2,(q _ (List.getElem_mem v)).2,g _ _ _⟩
  have z := install a₀ e.length_eq
  rw [h,install b₀ rfl] at z
  have f : replace b (names b) = b := by
    change dropBase (render (refill (atHead false b) (values (atHead false b)))) = b
    rw [refill_same];obtain ⟨g,r,_,t⟩ := b₀;rw [r];exact t.symm
  have l := (Option.some.inj z).symm.trans f
  rw [← l]
  obtain ⟨g,r,j,t⟩ := a₀
  change Walk R _ _ (dropBase (render (refill (atHead false a) (names b))))
  rw [names,r] at s
  rw [r,t];exact .keep (m:=2) rfl (by decide) (walk_legal j s)

theorem weak_sound : Sound weak := by
  refine ⟨fun n => ⟨ones _,by simp [weak]⟩,replicate_mono 1,mount,?_⟩
  intro R a b x y k i j l m e f u v
  exact Walk.order k (walk i l e u) (walk j m f v)
end R5ZTipOrder.Y
