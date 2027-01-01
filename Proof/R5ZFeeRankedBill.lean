import R5ZFeeRankedExit
/-! 沿落点的同一真名表展开两个末高结余。旧前额中的每一件亦从原根名表取号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q d j m x : ℕ} {H h : Addr} {σ τ : ℕ → ℕ}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
  {R : Receipts (Packet γ β ν)} {stop : ℕ → ℕ} {b : Letter (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C
local notation "charges" => sheet plus z

theorem TipTables.before_names (k : TipTables A plus z) (p : Prices A plus z) (s : Anchors A) (o : A.Ordered)
    (v : A publicRow 2 q) (u : b ∈ before charges A q H) : LetterNames A charges useName q b := by
  obtain ⟨l,w,rfl⟩ := List.mem_map.mp u
  obtain ⟨a,e,rfl⟩ := List.mem_map.mp w
  have y := (at_front.mp e).1.1
  have k0 := k.local_names p.legal
  by_cases t : secondRow < a.1
  · exact k0.nominal (s.supplied o v (Table.root y) t).2
  have l : a.1.q < 2 := by
    rcases s.low o y (le_of_not_gt t) with eq|eq <;> rw [eq] <;> decide
  have w := s.bare_price o charges q l
  rw [chargedRow,Sheet.nominal]
  split
  · rw [w];exact k0.pure _ _
  exact k0.pure _ _

theorem TipTables.decode_limit (k : TipTables A plus z) (p : Prices A plus z) (s : Anchors A) (o : A.Ordered)
    (v : A publicRow 2 q) (c : LetterNames A charges useName q b)
    (r : ∀ ⦃i⦄, i ∈ pathOf A q → τ ((pathOf A q).idxOf i) = i) (H : Addr) :
    ((aboveLimit charges A q H b).map (letter (rankPacket (pathOf A q).idxOf))).map
      (letter (rankPacket τ)) = aboveLimit charges A q H b := by
  rw [List.map_map];apply map_self
  intro a y
  have t : LetterNames A charges useName q a := by
    rcases credit_mem y with l|l
    · exact k.before_names p s o v (List.mem_of_mem_drop (reduced_mem l))
    obtain rfl := List.mem_singleton.mp l;exact c
  have e := packet_back (σ:=(pathOf A q).idxOf) (τ:=τ) (K:=(ofLex a).2) (fun i b => r (t b).1)
  simp only [Function.comp_apply,letter,ofLex_toLex,e];rfl

theorem TipTables.decode_owed (k : TipTables A plus z) (p : Prices A plus z) (s : Anchors A) (o : A.Ordered)
    (c : Admissible A charges C) (v : A publicRow 2 q) (l : LastPaid A q m H) (t : 0 < H.deg)
    (r : ∀ ⦃i⦄, i ∈ pathOf A q → τ ((pathOf A q).idxOf i) = i) :
    (rendered A q ((booked).owed q m H)).map (rankSlot τ) = (booked).owed q m H := by
  have y := twin_siblings o (accepts p.names) (p.twins o)
  have n := (k.local_names p.legal).owed s o y c v l t
  exact rendered_back ((owed_named s o y c v l t).wider (Table.lt l.paid.1))
    (fun a w _ f => (n a w f).1) r
end
end R5Z.Fee.Pieces
