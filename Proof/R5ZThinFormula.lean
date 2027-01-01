import R5ZThinPiece

/-! (3) 中的和逐块读出，按指数非增写回。没有 ε 叶时允许空表。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table Ordinal
open OmegaY.Expansion Dynamics
open Letter (Relative)
open R5ZCheck.Outer (chunks)
open scoped Ordinal
variable {s t : Expr} {ps : List Expr} {xs : List Piece}

def pack (xs : List Piece) := 1 :: xs.flatMap Piece.raw

def Sorted (xs : List Piece) := xs.Pairwise (fun x y => y.index ≤ x.index)

noncomputable def total (xs : List Piece) := (xs.map fun x => ω ^ x.index).sum

theorem bodies_eq (xs : List Piece) : bodies (xs.map Piece.word) = xs.flatMap Piece.raw := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.word.val.tail ++ bodies (xs.map Piece.word) = _
    rw [ih,x.spelling,List.tail_cons,List.flatMap_cons]

theorem of_pack (w : t.val = pack xs) : Blocks t (xs.map Piece.word) := by
  refine ⟨?_,by rw [bodies_eq];exact w⟩
  intro x h;obtain ⟨y,_,rfl⟩ := List.mem_map.mp h;exact y.block

theorem unpack (w : t.val = pack xs) : chunks 2 t.val = xs.map Piece.raw := by
  rw [(of_pack w).chunks_eq,List.map_map]
  apply List.map_congr_left;intro x _;rw [Function.comp_apply,x.spelling];rfl

theorem pack_injective : Function.Injective pack := by
  intro xs ys h
  obtain ⟨t,g,_⟩ := Blocks.make (ps:=xs.map Piece.word) (by
    intro x r;obtain ⟨y,_,rfl⟩ := List.mem_map.mp r;exact y.block)
  have m : t.val = pack xs := by rw [g.word,bodies_eq];rfl
  exact List.map_injective_iff.mpr (show Function.Injective Piece.raw from fun _ _ e => Piece.unique _ e)
    ((unpack m).symm.trans (unpack (m.trans h)))

theorem pack_iff (w : t.val = pack xs) : Relative t ↔ Sorted xs := by
  have y : ∀ x ∈ xs.map Piece.word, Relative x := by
    intro x k;obtain ⟨a,_,rfl⟩ := List.mem_map.mp k;exact a.legal
  rw [(of_pack w).ordered,and_iff_right y,List.pairwise_map]
  simp only [Piece.value,opow_le_opow_iff_right one_lt_omega0,Sorted]

theorem formula (w : t.val = pack xs) : expo t = total xs ∧ rank t = ω ^ total xs := by
  have v := of_pack w
  have e : expo t = total xs := by
    rw [v.expo_eq,List.map_map,total]
    exact congrArg List.sum (List.map_congr_left (fun x _ => x.value))
  exact ⟨e,by rw [v.shape.power,e]⟩

theorem pack_total (xs : List Piece) : ∃ t : Expr, Shape t ∧ t.val = pack xs := by
  obtain ⟨t,v,k⟩ := Blocks.make (ps:=xs.map Piece.word) (by
    intro x m;obtain ⟨y,_,rfl⟩ := List.mem_map.mp m;exact y.block)
  exact ⟨t,k,by rw [v.word,bodies_eq];rfl⟩

theorem parts_exists (a : ∀ s ∈ ps, Block s ∧ Relative s) : ∃ xs : List Piece, ps = xs.map Piece.word := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons s ps ih =>
    obtain ⟨v,k⟩ := a s List.mem_cons_self
    obtain ⟨x,rfl⟩ := Piece.of_block v k
    obtain ⟨xs,rfl⟩ := ih (fun y m => a y (List.mem_cons_of_mem _ m))
    exact ⟨x::xs,rfl⟩

theorem read (v : Shape t) (k : Relative t) : ∃! xs : List Piece, t.val = pack xs ∧ Sorted xs := by
  obtain ⟨ps,h⟩ := blocks_exists v
  obtain ⟨xs,rfl⟩ := parts_exists (ps:=ps) (fun y m => ⟨h.each y m,(h.relative.mp k).1 y m⟩)
  have e : t.val = pack xs := by rw [h.word,bodies_eq];rfl
  exact ⟨xs,⟨e,(pack_iff e).mp k⟩,fun _ m => pack_injective (m.1.symm.trans e)⟩

theorem write (h : Sorted xs) : ∃! t : Expr, t.val = pack xs ∧ Shape t ∧ Relative t ∧ rank t = ω ^ total xs := by
  obtain ⟨t,g,w⟩ := pack_total xs
  exact ⟨t,⟨w,g,(pack_iff w).mpr h,(formula w).2⟩,fun _ m => Subtype.ext (m.1.trans w.symm)⟩

theorem piece_length {x : Piece} (w : t.val = pack xs) (m : x ∈ xs) :
    len x.head ≤ len t ∧ len x.rest < len t := by
  have a : x.raw.length ≤ (xs.flatMap Piece.raw).length := by
    clear w
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append]
      rcases List.mem_cons.mp m with rfl|r
      · exact Nat.le_add_right _ _
      exact (ih r).trans (Nat.le_add_left _ _)
  have b : len x.word ≤ len t := by
    rw [len,len,x.spelling,w,pack,List.length_cons,List.length_cons];omega
  exact ⟨x.width.1.trans b,x.width.2.trans_le b⟩
end R5Z.Thin
