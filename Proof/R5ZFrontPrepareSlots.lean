import R5ZFrontPrepareGate
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}

def BareRows (R : Stack) := ∀ b ∈ R, b.length ≤ 2 ∧ ∀ e ∈ b, e.2 = Tree.empty

def Shallow (R : Stack) := ∀ b ∈ R, ∀ e ∈ b, BareRows e.2.cols

theorem flat_bare (h : FlatFee z F) : BareRows F.cols := by
  obtain ⟨n,S,s,rfl⟩ := h
  intro c m
  rcases List.mem_append.mp m with l|l
  · rw [(List.mem_replicate.mp l).2]
    refine ⟨le_rfl,?_⟩
    intro e v
    exact (Prod.mk.inj (List.mem_replicate.mp v).2).2
  rcases s with rfl|rfl
  · contradiction
  rw [List.mem_singleton.mp l]
  refine ⟨show 1 ≤ 2 by decide,?_⟩
  intro e v
  exact (Prod.mk.inj (List.mem_replicate.mp v).2).2

theorem shallow_write {u : ℕ} {path : List ℕ} (w : R5ZSelfPacketBT.Writes z u path ts R) : Shallow R := by
  induction w with
  | nil => simp [Shallow]
  | node _ pay stack _ _ _ hi lo rest =>
    intro b m e k
    rcases List.mem_cons.mp m with rfl|m
    · rcases List.mem_append.mp ((R5ZFrontBTReturn.stacked stack).1 k) with q|q
      · simp [R5ZSelfPacketBT.seed] at q
        rcases q with rfl|rfl <;> simp [BareRows,Tree.empty,Tree.cols]
      obtain ⟨l,s⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp pay)
      obtain ⟨i,g,rfl⟩ := List.mem_iff_getElem.mp q
      exact flat_bare (R5ZFrontBTReturn.pack_flat (s i (by omega) g))
    rcases List.mem_append.mp m with m|m
    · exact (List.mem_append.mp m).elim (fun v => hi _ v _ k) (fun v => lo _ v _ k)
    exact rest _ m _ k

theorem shallow (w : R5ZSelfPacketBT.writeBT n ts = some J) : Shallow J.cols := by
  obtain ⟨⟨_,rfl,h⟩,_⟩ := R5ZSelfPacketBT.writeBT_spec.mp w
  intro b m
  rcases List.mem_cons.mp m with rfl|m
  · simp
  exact shallow_write h _ m

theorem bare_move (h : BareRows (shift x z F).cols) : BareRows F.cols := by
  intro b m
  rw [PhysBT.shift_cols] at h
  have a := h _ (List.mem_map_of_mem m)
  rw [move,mapCol_eq_map] at a
  refine ⟨by simpa using a.1,?_⟩
  intro e k
  exact shift_inj x z (a.2 _ (List.mem_map_of_mem k))

theorem shallow_shift : Shallow (shift x z F).cols ↔ Shallow F.cols := by
  rw [PhysBT.shift_cols]
  constructor
  · intro h b m e k
    have a := h _ (List.mem_map_of_mem m)
    rw [move,mapCol_eq_map] at a
    exact bare_move (x:=x) (z:=z) (a _ (List.mem_map_of_mem k))
  intro h b m e k
  obtain ⟨b,l,rfl⟩ := List.mem_map.mp m
  rw [move,mapCol_eq_map] at k
  obtain ⟨e,v,rfl⟩ := List.mem_map.mp k
  change BareRows (shift x z e.2).cols
  rw [PhysBT.shift_cols]
  intro a r
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp r
  rw [move,mapCol_eq_map]
  refine ⟨by simpa using (h _ l _ v _ i).1,?_⟩
  intro f t
  obtain ⟨f,j,rfl⟩ := List.mem_map.mp t
  change shift x z f.2 = _
  rw [(h _ l _ v _ i).2 _ j];rfl

theorem shallow_unwrap (u : Unwrap x b v U T) (h : Shallow U) : Shallow T := by
  unfold Unwrap at u
  split at u
  · rename_i hit
    dsimp only at u
    split at u
    · rwa [u]
    obtain ⟨P,W,j,y,rfl⟩ := u
    obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp hit
    intro c m
    rcases List.mem_append.mp m with m|m
    · have p : Shallow (shift x 1 (forest P)).cols := by
        rw [j];intro a k
        exact h _ (List.mem_cons_of_mem _ ((read_high _ _ _ _).1.subset k))
      exact shallow_shift.mp p _ m
    refine shallow_shift.mpr ?_ c m
    split at y
    · rw [List.tail_cons] at y
      apply (shallow_shift (x:=x+1) (z:=(top (x+1) one R).length+1)).mp
      intro a k
      apply h
      exact List.mem_cons_of_mem _ (by rw [y];exact List.mem_append.mpr (.inr k))
    rw [y];exact h
  rwa [u.2]

theorem bare_can (h : BareRows R) (n : ℕ) (A : Stack) : CanLow n A R ∧ LowPost A R R := by
  induction R generalizing A with
  | nil => exact ⟨.nil,.nil⟩
  | cons b R ih =>
    have bare := (h b List.mem_cons_self).2
    have pair := ih (fun c m => h c (List.mem_cons_of_mem _ m)) (A ++ [b])
    have off : ¬ ∃ v, Flag A b v := by
      rintro ⟨v,f⟩
      have t := f.pos
      cases b with
      | nil => exact List.not_lt_nil _ t
      | cons a b =>
        obtain ⟨p,H⟩ := a
        obtain rfl : H = Tree.empty := bare _ List.mem_cons_self
        exact lt_irrefl [Tree.empty] t
    have slot : LiftSlots (A ++ [b]) b b := by
      refine ⟨rfl,?_⟩
      intro i p H K y z
      obtain rfl := (Prod.mk.inj (Option.some.inj (y.symm.trans z))).2
      obtain rfl : H = Tree.empty := bare _ (List.mem_of_getElem? y)
      exact .nil
    have eq (c : Column) (s : LiftSlots (A ++ [b]) b c) : c = b := by
      apply slot_eq s.1 slot.1
      intro i p H K V a d l
      exact low_post_unique (s.2 _ _ _ _ a d) (slot.2 _ _ _ _ a l)
    refine ⟨.cons ?_ (fun c s => by rw [eq c s];exact pair.1) ?_,
      .cons rfl slot.2 pair.2 (.inl ⟨off,rfl⟩)⟩
    · intro e m;rw [bare _ m];exact .nil
    intro c s;rw [eq c s]
    refine ⟨?_,fun _ _ v f => (off ⟨v,f⟩).elim⟩
    rintro p H l rfl ne
    exact (ne (bare _ List.mem_cons_self)).elim
end R5ZFrontPrepare
