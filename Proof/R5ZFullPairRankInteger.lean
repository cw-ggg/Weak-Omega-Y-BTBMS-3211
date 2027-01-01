import R5ZFullPairRankHeight
/-! 单一最高层只在末列出现。降一后每个输出都可嵌入同一整数种子的某个真支。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZFullPairRank.Height
open OneY.Normalization OneY.Normalization.Table OneY.Numeric
open ZeroY (Expr)
variable {A B X : Table} {n : ℕ}

theorem bounded (l : ∀ ⦃k q i j⦄, A k q i j → k < n) : A.rho < rank (Expr.seed (n+1)) := by
  obtain ⟨z,h,hk,hy⟩ := diagonal_root n
  let s := expand (Expr.seed (n+1)) A.n
  have w : length s = 1+A.n := by
    unfold s
    rw [h.width]
    change 1+A.n*(1-z.column) = 1+A.n
    rw [hy,Nat.sub_zero,Nat.mul_one]
  have t : ∀ {j}, j < A.n → j < length s := by intro j a;omega
  have e : Into A (code s) := by
    refine ⟨id,fun a => t a,fun e _ => e,?_⟩
    intro k q i j a b
    have up := (l b).trans_le hk
    have u := (diagonal_link h hy up (lt b)).mono (le b)
    have v := diagonal_link h hy up (Nat.lt_of_le_of_lt (le b) (lt b))
    exact (Bad.output_iff h (t a)).mpr (u.exact_row v)
  apply e.le.trans_lt
  rw [code_rank]
  exact OneY.Normalization.step_lt (step_iff_nonempty.mpr ⟨by simp [Expr.seed],A.n,rfl⟩)

theorem peak (b : A (n+1) n n (n+1)) (l : ∀ ⦃k q i j⦄, A k q i j → k ≤ q+1) :
    Peak A (n+1) (n+1) n n := by
  refine ⟨b,?_⟩
  intro k q i v
  have := lt v
  have := le v
  have := l v
  omega

theorem reduced (p : Peak A (n+1) (n+1) n n) (l : ∀ ⦃k q i j⦄, A k q i j → k ≤ q+1)
    {k q i j : ℕ} (v : p.down k q i j) : k < n+1 := by
  have w : j < n+1+1 := bound v
  have t := lt v
  have h := le v
  rcases (Nat.le_of_lt_succ w).eq_or_lt with rfl|r
  · rcases lt_or_ge i n with a|a
    · have := l ((p.left_iff a).mp v);omega
    obtain ⟨v',m⟩ := (p.right_iff a).mp v
    have := l v';omega
  have := l ((p.down_same r).mp v);omega

theorem all_children (w : A.n = n+2) (b : A (n+1) n n (n+1))
    (l : ∀ ⦃k q i j⦄, A k q i j → k ≤ q+1) (h : Goes X A) :
    ∀ ⦃k q i j⦄, X k q i j → k < n+1 := by
  let p := peak b l
  obtain ⟨m,C,t,z,s⟩ := p.at_end w h
  intro k q i j v
  have u := (bound v).trans_eq z
  have g := (s u).mp v
  rcases lt_or_ge j (n+1) with r|r
  · exact reduced p l ((t.start (Nat.lt_succ_of_lt r)).mp g)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le r
  simp only [border,Nat.add_sub_cancel_left,Nat.mul_one] at u
  have y := t.block a (by omega)
  simp only [Nat.add_sub_cancel_left,Nat.mul_one] at y
  have eq : (Stretch.shift n a).up (n+1) = n+1+a := push_right _ (Nat.le_succ _)
  rw [←eq] at g
  exact reduced p l (y.under g (Nat.lt_succ_self _) (Stretch.shift_thin (Nat.lt_succ_self n) a (lt g)))

theorem dominant {q i j k : ℕ} (b : A k q i j) (h : n ≤ k) : rank (Expr.seed (n+1)) ≤ A.rho := by
  have e : A n q q j := by
    rcases h.eq_or_lt with rfl|u
    · exact Table.root b
    exact Table.layer (Table.root b) u
  have l := lt e
  have w := bound e
  let S := code (Expr.seed (n+1))
  have z : S.n = 2 := rfl
  have p : Bad (Expr.seed (n+1)) ⟨n,0,0⟩ := OneY.PairPTO.Native.seed_root _
  have g : Into S A := by
    refine ⟨(fun m => if m = 0 then q else j),?_,?_,?_⟩
    · intro m _;split <;> omega
    · intro m r u t;rw [show m = 0 by omega,show r = 1 by omega];exact l
    intro a c m r t v
    have := le v
    have := lt v
    rw [show m = 0 by omega,show c = 0 by omega,show r = 1 by omega] at v ⊢
    have ub : a ≤ n := (p.peak.high v).1
    rcases ub.eq_or_lt with rfl|u
    · exact e
    exact Table.layer e u
  exact (code_rank _).symm.trans_le g.le

theorem below : A.rho < rank (Expr.seed (n+1)) ↔ ∀ ⦃k q i j⦄, A k q i j → k < n :=
  ⟨fun r _ _ _ _ b => lt_of_not_ge fun h => (dominant b h).not_gt r,bounded⟩

theorem integer (w : A.n = n+2) (b : A (n+1) n n (n+1))
    (l : ∀ ⦃k q i j⦄, A k q i j → k ≤ q+1) : A.rho = rank (Expr.seed (n+2)) := by
  exact le_antisymm (le_of_children fun _ h => bounded (all_children w b l h)) (dominant b le_rfl)

open R5ZYLiftPosition (weak)
open OmegaY.Normalization.Bridge (small_standard low_rank)

theorem calibration (n : ℕ) : OmegaY.PTO.rho (weak (n+1)) = rank (Expr.seed (n+2)) := by
  obtain ⟨w,b,l⟩ := actual n
  have e := integer w b l
  rw [code_rank] at e
  have s := (small_standard _ (weak (n+1)).property).mpr
    (OmegaY.Expansion.Dynamics.next_lex (s:=(OmegaY.PTO.root 2).val) (by decide) _)
  exact (((low_rank _ s).trans (OmegaY.Normalization.generated_rank _)).symm).trans e
end R5ZFullPairRank.Height
