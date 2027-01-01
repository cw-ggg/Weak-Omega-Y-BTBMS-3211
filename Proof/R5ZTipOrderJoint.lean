import R5ZTipOrderPack

namespace R5ZTipOrder
open R5ZTipStruct (Tip Packet collect)
open R5ZTipCompress
open R5Z.Cantor (Codec Names Named)
variable {X : Type} [LinearOrder X] [SizeOf X] {S : Side X} {pool : List (Tip X)}
  {C : Codec X} {N : Names X} {n m : ℕ} {zero b c x y : X} {w v : List (Packet X)}
  {hs : List ℕ}

theorem actual_same (k : Native S C N zero) (d : All (Valid S).tip pool)
    (o : hs.Pairwise (· < ·)) {p q : Packet X} (i : Covered pool p) (j : Covered pool q)
    (a : Actual S C N pool m hs p x) (u : Actual S C N pool m hs q y) :
    Same (packets S) (· < ·) p q x y := by
  obtain ⟨_,f,g⟩ := a
  obtain ⟨_,l,r⟩ := u
  have h := shape_same k.sound d f l i j
  exact ⟨h.1.trans (link_order k.ready k.raw o g r),h.2.trans (link_eq k.ready k.raw o g r)⟩

theorem painted_same (k : Native S C N zero) (d : All (Valid S).tip pool)
    (o : hs.Pairwise (· < ·)) (a : Painted S C N pool m hs b w x)
    (j : Painted S C N pool m hs c v y) :
    Same (fun u z : X × List (Packet X) => Even S (packets S) u.1 z.1 u.2 z.2)
      (· < ·) (b,w) (c,v) x y := by
  classical
  let l := w ++ v
  let R := Actual S C N pool m hs
  have e : List.Forall₂ R l (S.F.values x ++ S.F.values y) := by
    unfold l
    have r := a.actual
    clear a
    generalize S.F.values x = vs at r ⊢
    induction r with
    | nil => exact j.actual
    | cons h _ ih => exact .cons h ih
  have t : All S.pos (S.F.values x ++ S.F.values y) := List.forall_mem_append.mpr ⟨a.live,j.live⟩
  have u : All (Covered pool) l := List.forall_mem_append.mpr
    ⟨fun _ i _ g => a.cover (List.mem_flatMap.mpr ⟨_,i,g⟩),
     fun _ i _ g => j.cover (List.mem_flatMap.mpr ⟨_,i,g⟩)⟩
  have h : ∀ p, ∃ z, p ∈ l → S.pos z ∧ R p z := by
    intro p
    by_cases i : p ∈ l
    · obtain ⟨z,f,g⟩ := R5Z.Cantor.Table.memberLeft e i;exact ⟨z,fun _ => ⟨t _ f,g⟩⟩
    exact ⟨x,fun r => (i r).elim⟩
  choose f g using h
  have same (p) (i : p ∈ l) (q) (r : q ∈ l) :=
    actual_same k d o (u _ i) (u _ r) (g p i).2 (g q r).2
  have law : Line (fun z => z ∈ l) (packets S) := by
    constructor
    · intro p i;rw [(same p i p i).1];exact lt_irrefl _
    · intro p q i r;rw [(same p i q r).1,(same p i q r).2,(same q r p i).1];exact lt_trichotomy _ _
    intro p q z i r s;rw [(same p i q r).1,(same q r z s).1,(same p i z s).1];exact lt_trans
  have eq (z : List (Packet X)) (s : z ⊆ l) (ys) (r : List.Forall₂ R z ys) : z.map f = ys := by
    induction r with
    | nil => rfl
    | @cons p y _ _ h _ ih =>
      have i := s (List.mem_cons_self)
      exact congrArg₂ List.cons ((actual_same k d o (u _ i) (u _ i) (g _ i).2 h).2.mp rfl)
        (ih (fun _ m => s (.tail _ m)))
  have wx := eq w (List.subset_append_left _ _) _ a.actual
  have vy := eq v (List.subset_append_right _ _) _ j.actual
  exact k.sound.even law (fun _ i => i) (f:=f) ⟨fun _ i => (g _ i).1,fun _ i _ r => (same _ i _ r).1⟩
    ⟨by rw [wx];exact a.back,a.valid,a.frame,wx.symm⟩
    ⟨by rw [vy];exact j.back,j.valid,j.frame,vy.symm⟩
end R5ZTipOrder
