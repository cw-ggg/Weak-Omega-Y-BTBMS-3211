import R5ZRaiseImageYNames
import R5ZRenameYFull
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Cantor R5Z.Cantor.Codec
variable {u v w x : Word} {ds bs xs ys : Blocks} {g : Zones}

theorem ordinary (h : Upper u) : OnlyLow (atHead true (4 :: u)) ∧
    atHead true (4 :: u) = atHead false (4 :: u) := by
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr h.1.1
  exact (no_children h.1 e h.2.1 (good_of_scan (SupportY.input_raw e h.1.1) e h.2.1 h.2.2)).2

theorem tails (h : Upper u) : trees (4 :: u) = (names (4 :: u)).map Named.tail := by
  have y := (ordinary h).2
  have b : names (4 :: u) = (packets (atHead true (4 :: u))).map Prod.snd := by
    rw [(projections _).2,y];rfl
  rw [trees,b,List.map_map]
  apply List.map_congr_left
  rintro ⟨ds,v⟩ m
  obtain ⟨i,l⟩ := R5ZTreeY.member.mp m
  obtain rfl := (ordinary h).1 _ _ _ l
  exact (Graph.tail (holes h.1 _ _ _ l).1).exec

theorem books (h : Upper u) : (book (4 :: u)).high = [] ∧ (book (4 :: u)).old = supportLeaves (4 :: u) := by
  have c := (R5ZTreeY.directory h.1).1
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    have y := (c.high x).mp m
    rw [tails h,List.flatMap_map] at y
    obtain ⟨_,_,z⟩ := List.mem_flatMap.mp y;exact List.not_mem_nil z
  rw [book,c.old,tails h,List.flatMap_map,show (fun x : Word => Named.values (Named.tail (H:=Word) x)) =
    (fun x => [x]) from rfl];simp [supportLeaves]

theorem clear_plain (a : OnlyLow g) (ys : Blocks) : clear g ys = refill g ys := by
  induction g generalizing ys with
  | nil => rfl
  | cons c g ih =>
    have y := ih (fun _ _ _ m => a _ _ _ (.tail _ m))
    cases c with
    | keep => exact congrArg (List.cons _) (y ys)
    | hole =>
      obtain rfl := a _ _ _ List.mem_cons_self
      cases ys with
      | nil => exact congrArg (List.cons _) (y [])
      | cons _ ys => exact congrArg (List.cons _) (y ys)

theorem lifted_eq (h : Upper u) (ys : Blocks) :
    lifted (4 :: u) ys = install (refill (atHead false (4 :: u)) ys) := by
  rw [lifted,clear_plain (ordinary h).1,(ordinary h).2]

theorem lift_back (h : Upper u) : lifted (4 :: u) (names (4 :: u)) = base u := by
  rw [lifted_eq h,names,refill_same];exact R5ZZoneYRun.restore h.1 false

theorem prices_eq (h : Upper u) (p : prices (4 :: u) = some ys) :
    (names (4 :: u)).mapM (words.rename (words.low (supportLeaves (4 :: u)))) = some ys := by
  obtain ⟨xs,e,r,_⟩ := promotion h.1
  obtain rfl := Option.some.inj (p.symm.trans e)
  obtain ⟨o,a⟩ := paid h.1 p (R5ZRaisedY.positive h.1 r).2
  have b : names (4 :: u) = (packets (atHead true (4 :: u))).map Prod.snd := by
    rw [(projections _).2,(ordinary h).2];rfl
  rw [←(books h).2,b]
  apply Table.map_iff.mpr
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨a.length_eq,?_⟩
  intro j l k
  have y := (List.forall₂_iff_get.mp a).2 j l k
  have m := List.get_mem (l:=packets (atHead true (4::u))) ⟨j,l⟩
  generalize (packets (atHead true (4 :: u))).get ⟨j,l⟩ = packet at m y ⊢
  obtain ⟨d,v⟩ := packet
  obtain ⟨t,e⟩ := R5ZTreeY.member.mp m
  obtain rfl := (ordinary h).1 t d v e
  have nz := R5ZZoneYRun.positive h.1 v (by rw [b];exact List.mem_map.mpr ⟨_,m,rfl⟩)
  have q := ((y.ordinary o (.inl (books h).1)).2 rfl nz).across
  obtain ⟨x,f⟩ := y.point
  rw [←f] at q ⊢;exact words_ok.apply_rename q

theorem charged_compression (h : Upper u) (p : prices (4 :: u) = some ys) :
    compress (4 :: u) = some (dropBase (lifted (4 :: u) ys)) := by
  rw [compress,R5ZZoneYRun.rename,prices_eq h p,Option.map_some,lifted_eq h];rfl

def Dense (xs : Blocks) := ∃ n, xs = (List.range n).map words.tag

theorem dense_low (a : Table.Valid Y.score xs) (h : Dense xs) (m : x ∈ xs) :
    words.low xs x = some x := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨j,l,rfl⟩ := List.mem_map.mp m
  rw [low,(Table.lookup a.order).mpr (by rw [List.getElem?_map,List.getElem?_range (List.mem_range.mp l)];rfl :
    ((List.range n).map words.tag)[j]? = some (words.tag j))];rfl

theorem identity_form {t : Form Word} {f : Word → Option Word} (h : ∀ x ∈ leaves t, f x = some x) :
    Across (fun x y => f x = some y) t t := by
  induction t with
  | zero => exact .empty
  | atom => exact .entry (h _ List.mem_cons_self)
  | more _ _ ih jh =>
    exact .join (ih (fun _ m => h _ (List.mem_append_left _ m)))
      (jh (fun _ m => h _ (List.mem_append_right _ m)))

theorem dense_prices (h : Upper u) (d : Dense (supportLeaves (4 :: u))) :
    prices (4 :: u) = some (names (4 :: u)) := by
  obtain ⟨ys,p,_⟩ := promotion h.1
  have z := prices_eq h p
  have l {x} (m : x ∈ supportLeaves (4::u)) := dense_low (word_ready.valid (native_names h.1)) d m
  have q : ∀ v ∈ names (4 :: u), words.rename (words.low (supportLeaves (4 :: u))) v = some v := by
    intro v m
    obtain ⟨x,rfl⟩ := native_names h.1 v m
    exact words_ok.apply_rename (identity_form (fun _ b => l (member_directory.mpr ⟨_,m,b⟩)))
  have y := Table.map_same (g:=fun x => (pure (id x) : Option Word)) q
  rw [y,List.mapM_pure,List.map_id] at z
  exact p.trans z.symm

theorem prices_iff (h : Upper u) :
    prices (4 :: u) = some (names (4 :: u)) ↔ Dense (supportLeaves (4 :: u)) := by
  refine ⟨fun p => ?_,dense_prices h⟩
  obtain ⟨ys,q,_,_,_,_,e,_⟩ := promotion h.1
  obtain rfl := Option.some.inj (p.symm.trans q)
  exact ⟨_,e⟩
end R5ZRaiseImageY
