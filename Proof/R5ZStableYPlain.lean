import R5ZStableYEvents
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

theorem clear_kept (g : Zones) (ys : Blocks) : kept (clear g ys) = kept g := by
  induction g generalizing ys with
  | nil => rfl
  | cons c g ih => cases c with
    | keep => exact congrArg Nat.succ (ih ys)
    | hole => cases ys with
      | nil => exact ih []
      | cons y ys => exact ih ys

theorem charged_size (a : Stage w u v ys xs) :
    visible w = visible (4 :: u) + extra (atHead true w) := by
  obtain ⟨g,h,f,_,e⟩ := expense a.head
  have k := a.body;rw [lifted,h] at k
  have r : render (clear g ys) = u := List.append_cancel_left (as:=anchor) k
  obtain ⟨l,z⟩ := R5ZRaisedY.positive a.head.1 a.read
  rw [h] at l
  have b := fits_pos (g:=g) l a.native z
  have y := (transfer f b (u:=anchor) (fun _ _ _ _ => rfl) z).1
  rw [←r,visible_eq y,clear_kept,e]

theorem only_empty (a : OnlyLow g) : extra g = 0 ∧
    (packets g).map (fun p => forest p.1 p.2) = (values g).map Named.tail := by
  induction g with
  | nil => exact ⟨rfl,rfl⟩
  | cons c g ih =>
    obtain ⟨b,k⟩ := ih (fun _ _ _ m => a _ _ _ (.tail _ m))
    cases c with
    | keep => exact ⟨b,k⟩
    | hole m ds v =>
      obtain rfl := a _ _ _ List.mem_cons_self
      exact ⟨by change 0 + extra g = 0;omega,congrArg (List.cons (Named.tail v : Tree)) k⟩

theorem empty_only (a : Sound g) (e : extra g = 0) : OnlyLow g := by
  intro m ds v k
  by_contra n
  have := (weight_pos (a _ _ _ k) n).trans_le (extra_bound (R5ZTreeY.member.mpr ⟨_,k⟩));omega

theorem stable_empty (a : RealHead w) (p : stable w = true) : extra (atHead true w) = 0 := by
  obtain ⟨g,h,l,rfl⟩ := actual a.1 true
  obtain ⟨_,b,_⟩ := stable_iff.mp p
  rw [h];exact (only_empty (g:=g) (no_kids l (fun _ m => (by decide : 6 < 7).trans (b.1 _ m))
    (j:=0) (by simp [Outer.Y.hidden]) b.2)).1

theorem legal_low (a : Legal true pre g) (l : OnlyLow g) : Legal false pre g := by
  induction a with
  | nil => exact .nil _
  | keep o k _ ih => exact .keep o (lt_trans (Nat.lt_succ_self _) k) (ih (fun _ _ _ j => l _ _ _ (.tail _ j)))
  | hole p o s _ ih => exact .hole ⟨p.pieces,fun _ => l _ _ _ List.mem_cons_self,p.point,p.live⟩ o s (ih (fun _ _ _ j => l _ _ _ (.tail _ j)))

theorem plain_book (i : Internal w) (a : extra (atHead true w) = 0) :
    (book w).high = [] ∧ (book w).old = supportLeaves w := by
  have q := empty_only (sound i) a
  have t : trees w = (values (atHead true w)).map Named.tail := (only_empty q).2
  obtain ⟨g,h,l,rfl⟩ := actual i true
  have f := legal_low l (fun _ _ _ m => q _ _ _ (by rw [h];exact .tail _ (.tail _ (.tail _ m))))
  have b : atHead false (4::render g) = atHead true (4::render g) := by rw [h,at_four,f.scan le_rfl]
  obtain ⟨_,k,o,_⟩ := (directory i).1
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m;have z := (k x).mp m;rw [t] at z
    obtain ⟨y,m,z⟩ := List.mem_flatMap.mp z
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;contradiction
  refine o.trans ?_
  rw [t,supportLeaves,names,b]
  congr 1
  generalize values _ = ys
  induction ys with
  | nil => rfl
  | cons x ys ih => exact congrArg (List.cons x) ih

theorem plain_rename (a : Stage w u v ys xs) (q : extra (atHead true w) = 0) :
    compress w = some (4 :: u) ∧ rename (Codec.words.low (book w).old) w = some (4 :: u) := by
  obtain ⟨r,k,_⟩ := a.head.2
  obtain ⟨o,p⟩ := trace_stage a k
  obtain ⟨h,e⟩ := plain_book a.head.1 q
  have y : R5ZRenameY.Walk (fun x z => Codec.words.low (book w).old x = some z) [1,2] w (4 :: u) := by
    generalize eq : (book w).old = old
    rw [k,←eq];exact .keep (m:=2) rfl (by decide) (p.plain o h)
  obtain ⟨z,b,_⟩ := compressed a.head.1
  unfold compress at b ⊢
  rw [e] at y ⊢
  have l := low_order o;rw [e] at l
  have j := R5ZRenameY.walk a.head.1 l (fun _ _ g => g.2) b
  have v : z = 4 :: u := le_antisymm (le_of_not_gt fun c => lt_irrefl _ ((y.order l j).mpr c))
    (le_of_not_gt fun c => lt_irrefl _ ((j.order l y).mpr c))
  exact ⟨v ▸ b,v ▸ b⟩
end R5ZStableY
