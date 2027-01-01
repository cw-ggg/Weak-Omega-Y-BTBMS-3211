import R5ZChainBridge
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

theorem reuse (o : A.Ordered) (l : i ≤ x)
    (u : ∀ j, i ≤ j → j < x → ∃ h, A h j (j+1)) :
    Ready A (x+1) (col A i) := by
  have s := A.fits i
  refine ⟨⟨fun ⦃_ _⦄ p => ⟨loc p, (Table.lt p).trans_le (by omega)⟩,s.branch,s.lower,s.finite,s.localOrder⟩,?_⟩
  intro j b
  rcases lt_trichotomy j i with y|rfl|y
  · exact o y
  · exact Dom.refl _ _
  obtain ⟨h,t⟩ := u (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at t
  intro r g _ p _
  have := Table.lt p
  exact ⟨j-1,h,by omega,by omega,t,fun a => (by have := Table.lt a;omega)⟩

abbrev cover (d n : ℕ) := code (bridgeNode d n).val

theorem cover_prefix (d n : ℕ) : Same (cover d n) (tilesAt d n) (8+n*3) := by
  rw [← board,← width d n,cover]
  apply code_front (tail:=[endVal d n+2,d+5]) (tail':=[])
  · rw [bridge_eq,bridgeWord,formula]
  rw [List.append_nil]

theorem cover_adjacent (d n i : ℕ) (l : 5 ≤ i) (b : i < 8+n*3) : ∃ h, cover d n h i (i+1) := by
  rcases Nat.eq_or_lt_of_le b with e|e
  · have p := bridge_eq d n;unfold bridgeWord at p
    have y : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
    apply rising_edge (by omega) (by rw [len,p,List.length_append,y];simp;omega) _ _
      (show endVal d n < endVal d n+2 by omega)
    · rw [p,List.getElem?_append_left (by omega),show i = 7+n*3 by omega,end_sequence]
    rw [p,show i+1 = (sequence d n).length by omega,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  exact ⟨_,(cover_prefix d n e).mpr (adjacent d n i l (by rw [tilesAt,R5Series.term_n,border];exact e))⟩

theorem cover_len (d n : ℕ) : len (bridgeNode d n).val = 8+n*3+2 := by
  rw [len,bridge_eq,bridgeWord,List.length_append,← formula];exact congrArg (·+2) (width d n)

theorem cover_last (d n : ℕ) : col (cover d n) (8+n*3+1) = col (cover d n) 5 := by
  obtain ⟨W,w⟩ := supply (cover d n) (8+n*3+2)
  have y : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
  apply digit (v:=d+5) (by omega) (by rw [cover_len];omega) _ w (by omega)
    (reuse (code_order _) (by omega) (cover_adjacent d n))
  · apply actual_fee (by decide) (by rw [cover_len];omega) _ w (by omega)
    rw [bridge_eq,bridgeWord,List.getElem?_append_left (by omega),← formula]
    have h := congrArg (fun s : List ℕ => s[5]?) (header d n)
    rw [show ((branch d n).val.val.take 8)[5]? = _ from List.getElem?_take_of_lt (by decide : 5 < 8)] at h
    simpa [sequence,triple,List.range_succ] using h
  rw [bridge_eq,bridgeWord,← y,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl

theorem copy_peak (d n : ℕ) : (cover d n).Peak (8+n*3+1) (hi d) 4 := by
  have e : Same (cover d n) (T d) 8 := ((cover_prefix d n).restrict (by omega)).trans
    (R5Series.term_pre _ _)
  have s : (T d).Peak 5 (hi d) 4 := ⟨(fifth d).edge,fun b =>
    ⟨(fifth d).bound b,fun _ => Nat.le_of_lt_succ (Table.lt b)⟩⟩
  have g := (cover_last d n).trans (e.colEq (by decide : 5 < 8))
  constructor
  · change col (cover d n) _ _ _;rw [g];exact s.bit
  intro h i b;change col (cover d n) _ _ _ at b;rw [g] at b;exact s.high b
end
end R5ZChain
