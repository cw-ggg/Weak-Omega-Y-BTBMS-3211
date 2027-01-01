import R5ZChainLeafSegment

/-! 首组以后的实际局部秩恰为前支全秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization Scale Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Series
open OmegaY.PTO (child rho)
open Ordinal
open scoped Ordinal
noncomputable section
abbrev row (n i : ℕ) := child (left n) i

theorem tail (n i : ℕ) : ∃ w, (row n i).val.val = RankBridge.head 0 ++ w ∧ ∀ x ∈ w, 4 < x := by
  obtain ⟨w,f,h⟩ := RankBridge.branch_tail 0 n
  cases i with
  | zero => exact ⟨w,(Blocks.zero n).trans f,h⟩
  | succ i =>
    refine ⟨w ++ ((row n i).val.val.drop 4).map (·+(20+19*n)),?_,?_⟩
    · rw [row,Blocks.recurrence,f,List.append_assoc]
    rw [List.forall_mem_append];refine ⟨h,?_⟩
    intro x a;obtain ⟨y,_,rfl⟩ := List.mem_map.mp a;omega

theorem cut (n i : ℕ) : Attached (Blocks.B n i) 0 4 ∧
    wt 4 (Blocks.B n i) = rho (row n i) ∧ R5Global.Layers.Eps.Limit (rho (row n i)) := by
  obtain ⟨w,e,h⟩ := tail n i
  obtain ⟨l,s,g,u,_,r⟩ := RankBridge.closed e h
  have b : R5Global.Atom (R5Z.Roots.raw (row n i)) := by
    have q : 1 ∉ w := fun a => (by decide : ¬4 < 1) (h 1 a)
    simp [R5Z.Roots.raw,e,RankBridge.head,R5Global.Atom,q];decide
  have m : ∀ z : 4 < len (row n i).val, (row n i).val.val[4] = 2 := by
    intro z;have k : (row n i).val.val[4]? = some 2 := by rw [e];rfl
    rw [List.getElem?_eq_getElem z] at k;exact Option.some.inj k
  obtain ⟨v,k,t,_,z⟩ := R5Z.Roots.excise b (by decide : 0 < 4)
    (by rw [len,e,List.length_append];simp [RankBridge.head];omega) m
  have eq : v = s := by apply Subtype.ext;rw [k,g,R5Z.Roots.raw,e];rfl
  subst v
  rw [← Blocks.board_eq]
  refine ⟨R5Z.Roots.attached b (by decide) m,?_,l⟩
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ wt 4 (code (row n i).val) = ω ^ rho (row n i)
  rw [← z,← t.power,← r,l.2.1]

theorem clean (n i : ℕ) : Cross (Blocks.B n i) 4 1 := by
  intro h j k u v y
  exact ⟨(((cut n i).1 (Nat.zero_le _) u v (bound y)).mp y).1,Nat.one_pos⟩

theorem closed (n i : ℕ) : Closed (Blocks.B n i) (7+n*3) := by
  constructor
  · intro h j k u v y
    rcases lt_or_ge j 4 with z|z
    · exact clean n i z (by omega) y
    cases i with
    | zero => have w := bound y;rw [Blocks.shape] at w;omega
    | succ i => exact ⟨low_only n i z (by omega) (by omega) y,Nat.one_pos⟩
  intro j u v
  induction j,u using Nat.le_induction with
  | base => exact Blocks.near n i _ (by omega) v
  | succ j b ih => exact Table.trans (ih (by omega)) (Blocks.near n i _ (by omega) v) le_rfl

theorem value (n i : ℕ) : mass (Blocks.B n (i+1)) (7+n*3) = rho (row n i) := by
  have c : Cross (R5Series.board (left n)) 4 1 := by
    intro h j k u v y
    have w : k < 8+n*3+1 := (bound y).trans_eq (size _ _ _)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ w) with rfl|t
    · rcases (lvl n 0 (by decide)).all y with f|⟨f,_⟩
      · exact ⟨f,Nat.one_pos⟩
      omega
    exact clean n 0 u v ((term_pre (Blocks.pk n) 0 t).mpr y)
  rw [mass,show 7+n*3+1 = 8+n*3 by omega,← (cut n i).2.1]
  apply shift_rank _ _ c
  intro g j a y
  obtain ⟨e,r⟩ := ((Blocks.pk n).right_iff a).mp y
  rcases (lvl n 0 (by decide)).all e with f|⟨_,m,rfl,l⟩
  · exact ⟨f,by decide⟩
  obtain rfl := Nat.eq_zero_of_le_zero l;exact (lt_irrefl _ r).elim
end
end R5ZChain.HZY.Segment
