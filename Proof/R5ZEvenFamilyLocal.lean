import R5ZEvenFamilyGrid
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Failure R5Z.Outer
open R5Z.Fee.Pieces.Forest.Relative.Cert (record symbol bit recFlag)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
variable {s : Expr} {n q d i j : ℕ}

def tag (i : ℕ) := if i = 2 then Outer.entry 1 secondRow else
  if i = 3 then Outer.entry 2 publicRow else Outer.entry 3 secondRow

theorem symbol_at (lo : 2 ≤ i) (hi : i < n+4) : symbol (grid n) i = [tag i] := by
  have e : grid n i = colAt (min i 4) := (if_pos hi).trans (capped i)
  unfold symbol recFlag;rw [e]
  rcases (show i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl|rfl|h
  · rfl
  · rfl
  rw [min_eq_right h,tag,if_neg (by omega),if_neg (by omega)];rfl

theorem recorded (b : (code s).bit = bit (grid n)) (lo : 2 ≤ i) (hi : i < n+4) :
    records (code s) i = [tag i] := by
  rw [record b _ (by rw [symbol_at lo hi];simp),symbol_at lo hi]

theorem raised_tag (a : 1 ≤ q) (l : q < i) (h : 0 < d) : tag (i+d) ≤ moved q d (tag i) := by
  rcases (show i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl|rfl|v
  · have eq : q = 1 := by omega
    subst q
    rcases (show d = 1 ∨ d = 2 ∨ 2 < d by omega) with rfl|rfl|u
    · exact le_rfl
    · decide +kernel
    rw [tag,if_neg (by omega),if_neg (by omega)]
    exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl (show 3 < OneY.Normalization.push 1 d 1 by
      rw [OneY.Normalization.push,if_neg (by decide)];omega)))
  · rw [tag,if_neg (by omega),if_neg (by omega)]
    have e : moved q d (tag 3) = moved 2 d (tag 3) := by
      simp [moved,tag,Outer.entry,publicRow,Addr.map,OneY.Normalization.push,show ¬2 < q by omega]
    rw [e]
    by_cases u : d = 1
    · subst d;decide +kernel
    exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl (show 3 < OneY.Normalization.push 2 d 2 by
      rw [OneY.Normalization.push,if_neg (by decide)];omega)))
  rw [tag,if_neg (by omega),if_neg (by omega),tag,if_neg (by omega),if_neg (by omega)]
  have k : 3 ≤ OneY.Normalization.push q d 3 := by unfold OneY.Normalization.push;split <;> omega
  rcases k.eq_or_lt with e|e
  · exact le_of_eq (ofLex.injective (Prod.ext e (by
      change secondRow = Addr.map (OneY.Normalization.push q d) secondRow
      have z : 1 < q := by unfold OneY.Normalization.push at e;split at e <;> omega
      simp [secondRow,Addr.map,OneY.Normalization.push,z])))
  exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl e))

theorem tails (b : (code s).bit = bit (grid n)) (a : 1 ≤ q) (h : 0 < d)
    {m k : ℕ} (l : q < i) (e : j = i+d) (u : k < m) (v : j+k ≤ n+4) :
    (List.range' j k).map (records (code s)) <
      ((List.range' i m).map (records (code s))).map (List.map (moved q d)) := by
  induction k generalizing i j m with
  | zero =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [List.range'_zero,List.range'_succ,List.map_nil,List.map_cons,List.map_cons];exact List.nil_lt_cons _ _
  | succ k ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [List.range'_succ,List.range'_succ,List.map_cons,List.map_cons,List.map_cons,List.cons_lt_cons_iff,
      recorded b (i:=j) (by omega) (by omega),recorded b (i:=i) (by omega) (by omega),List.map_singleton]
    rcases (raised_tag a l h).eq_or_lt with g|g
    · exact .inr ⟨by rw [e,g],ih (by omega) (by omega) (by omega) (by omega)⟩
    exact .inl (List.cons_lt_cons_iff.mpr (.inl (by rw [e];exact g)))

theorem relative (e : s.val = original n) (b : (code s).bit = bit (grid n)) : Letter.Relative s := by
  intro q d j a h
  obtain ⟨r,t⟩ := over_root h
  apply (Outer.anchor (code_order _) r h.width t).mpr _ j h
  have l : (code s).n = n+4 := by rw [code_n,len,e,length]
  rw [forecast,after,after,l];rw [l] at t
  have := h.width
  apply tails b a h.width <;> omega
end R5ZEvenFamily
