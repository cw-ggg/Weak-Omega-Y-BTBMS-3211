import R5ZHZYMountainShort
/-! 双层压缩的两个山图初值。 -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace R5ZHZYMountain.Small
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO OneY.PairPTO.Native

def five : ZeroY.Expr := ⟨[1,3,5],by simp [ZeroY.Legal]⟩
def seven : ZeroY.Expr := ⟨[1,3,7],by simp [ZeroY.Legal]⟩

theorem bad : Bad seven ⟨1,0,0⟩ := by decide +kernel

variable {v p i r n : ℕ}

theorem initial {s : ZeroY.Expr} (a : s = five ∨ s = seven) (w : v < length s)
    (z : Edge s i r v p) : i ≤ 1 ∧ (i = 1 → r = 0 ∧ p = 0) := by
  have l := ((graph s i).row r).parent_left z
  have u : length s = 3 := by rcases a with rfl|rfl <;> rfl
  have h : v = 1 ∨ v = 2 := by omega
  have ih : i ≤ 1 := by
    by_contra! hi
    have top : (layers (base s) 2).row.value v = 1 := by
      rcases h with rfl|rfl <;> rcases a with rfl|rfl <;> decide +kernel
    have le := layers_value_antitone (base s) (show 2 ≤ i from hi) v
    have g := (layers (base s) i).positive v
    have nop := (layers (base s) i).row.parent_none_of_one
      (show (layers (base s) i).row.value v = 1 by omega)
    have zero := ((graph s i).parent_none_iff 0 v).mp nop
    have := (graph s i).parent_source z
    omega
  refine ⟨ih,?_⟩
  intro eq;subst i
  have mx : (graph s 1).height v = 1 := by
    rcases h with rfl|rfl <;> rcases a with rfl|rfl <;> decide +kernel
  have live := (graph s 1).parent_source z
  obtain rfl : r = 0 := by omega
  have f : Edge s 1 0 v 0 := by
    rcases h with rfl|rfl <;> rcases a with rfl|rfl <;> decide +kernel
  exact ⟨rfl,Option.some.inj (z.symm.trans f)⟩

theorem five_short : Short five := by
  intro i r v p w e
  obtain ⟨lev,top⟩ := initial (.inl rfl) w e
  have l := ((graph five i).row r).parent_left e
  refine ⟨lev,fun h => ?_⟩
  obtain ⟨rfl,rfl⟩ := top h
  change v < 3 at w
  rcases (show v = 1 ∨ v = 2 by omega) with rfl|rfl <;> decide +kernel

theorem five_diagram :
    (∀ j : Fin 2, (graph five 0).height (j.val+1) = 1 ∧ (graph five 1).height (j.val+1) = 1 ∧
      Edge five 0 0 (j.val+1) j.val ∧ Edge five 1 0 (j.val+1) 0 ∧
      compact five 0 0 (j.val+1) j.val = [d 0] ∧ compact five 1 0 (j.val+1) 0 = [d 0,e]) := by
  intro j
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with a|a <;> rw [a] <;> decide +kernel

abbrev branch (n : ℕ) := expand seven n

theorem size (n : ℕ) : length (branch n) = 2+n*2 := bad.width n

theorem heights (w : v < length (branch n)) : (graph (branch n) 0).height v = v ∧
    (graph (branch n) 1).height v = v%2 := by
  let b := v/2
  let j := v%2
  let z : RootAddress := ⟨1,0,0⟩
  have eq : shifted seven z b j = v := by
    change j + b*2 = v
    unfold j b;omega
  have jx : j < last seven := Nat.mod_lt _ (by decide : 0 < 2)
  have m := same_score (i:=0) bad le_rfl jx (eq.symm ▸ w : shifted seven z b j < length (branch n))
  have u := same_score (i:=1) bad le_rfl jx (eq.symm ▸ w : shifted seven z b j < length (branch n))
  have lo : lifted seven z 0 b j j = j+1 + b*2 := by
    have br : Score.branch (T seven 0) 0 1 0 j ∧ T seven 0 0 0 ≤ T seven 0 j j := by
      rcases (show j = 0 ∨ j = 1 by unfold j;omega) with e'|e' <;> rw [e'] <;> decide +kernel
    have diag : T seven 0 j j = j+1 := by
      rcases (show j = 0 ∨ j = 1 by unfold j;omega) with e'|e' <;> rw [e'] <;> decide +kernel
    change Blocks.raised (T seven 0) 0 2 1 0 b j j = _
    rw [Blocks.raised,if_pos br,diag,show T seven 0 2 2 - T seven 0 0 0 = 2 by decide +kernel]
  have hi : lifted seven z 1 b j j = j+1 := by
    rw [lifted,Blocks.raised_above _ (show z.layer ≤ 1 by decide)]
    rcases (show j = 0 ∨ j = 1 by unfold j;omega) with e'|e' <;> rw [e'] <;> decide +kernel
  change T (branch n) 0 (shifted seven z b j) (shifted seven z b j) = lifted seven z 0 b j j at m
  change T (branch n) 1 (shifted seven z b j) (shifted seven z b j) = lifted seven z 1 b j j at u
  rw [eq,lo] at m
  rw [eq,hi] at u
  change score (graph (branch n) 0) v v = _ at m
  change score (graph (branch n) 1) v v = _ at u
  rw [score_diag] at m u
  unfold j b at m
  unfold j at u
  omega

theorem parents (w : v < length (branch n)) (a : Edge (branch n) i r v p) :
    i ≤ 1 ∧ v = p+1 ∧ (i = 1 → r = 0 ∧ p%2 = 0) := by
  obtain ⟨y,b,u,q,src,old,_,mv,mp,_⟩ := trace bad w a
  have l := ((graph seven i).row u).parent_left old
  change y < 2 ∧ b ≤ n ∨ y = 2 ∧ b < n ∧ (i < 1 ∨ i = 1 ∧ u < 0) at src
  change v = y + b*2 at mv
  change p = q + b*2 at mp
  have lev := (initial (.inr rfl) (show y < 3 by omega) old).1
  have yq : y = q+1 := by
    by_cases h : y = 2
    · subst y
      have z : i = 0 := by omega
      subst i
      have uu := (graph seven 0).parent_source old
      rw [show (graph seven 0).height 2 = 2 by decide +kernel] at uu
      have eq : Edge seven 0 u 2 1 := by
        rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> decide +kernel
      rw [Option.some.inj (old.symm.trans eq)]
    omega
  refine ⟨lev,by omega,?_⟩
  intro eq; subst i
  have lt := (graph _ 1).parent_source a
  rw [(heights w).2] at lt
  omega
theorem seven_short (n : ℕ) : Short (branch n) := by
  intro i r v p w a
  obtain ⟨lev,eq,top⟩ := parents w a
  have l : p < length (branch n) := by omega
  refine ⟨lev,fun hi => ⟨(top hi).1,?_,?_⟩⟩
  · change score (graph (branch n) 1) p p = 1
    rw [score_diag,(heights l).2,(top hi).2]
  change score (graph (branch n) 0) v v = score (graph (branch n) 0) p p + 1
  rw [score_diag,score_diag,(heights w).1,(heights l).1,eq]

theorem seven_price (a : Edge (branch n) i r v p) :
    compact (branch n) i r v p ≤ [d p,e] := by
  rw [compact]
  split
  · next h =>
    subst i
    have bound := key_le (m:=1) (i:=0) (r:=r) (u:=0) (root_le a) (by omega) (by omega)
    exact bound.trans (show [d p] ≤ [d p,e] from (List.cons_lt_cons_self.mpr (List.nil_lt_cons ..)).le)
  exact le_rfl
end R5ZHZYMountain.Small
