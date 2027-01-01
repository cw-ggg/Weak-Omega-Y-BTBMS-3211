import R5ZFeeStarReduce
import R5ZFeeStarWindow
/-! 逐行计价判据。用真实次数和开价界证明组内消除，不预设同父总账的等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d : ℕ} {h P G : Addr} {a b : Row}
variable {α : Type} [LinearOrder α] [OrderBot α] {T : Ledger α} {N : ℕ → α}

/-- 价的第一坐标为连续双宿主数。开界取这个次数和该名的单宿主。 -/
def OpenBand (N : ℕ → α) (T : Ledger α) (z k : ℕ) (G : Addr) (i : ℕ) (m : Row) : Prop :=
  (G.deg = 0 → ∀ c ∈ T (G,i), c ≤ lowFee k (N G.q)) ∧
  ∃ v ∈ T m, lowFee k (N z) ≤ v

/-- 直接门的无子主点，或未满私价多一枚单宿主。后者仅用所涉两个实际
    私价的同表字典序。`read` 不负责将独立低片送到另一侧。 -/
def Current (read : α → List ℕ) (B : Table) (q d t : ℕ) (N : ℕ → α) (T : Ledger α)
    (P G : Addr) (i : ℕ) (m : Row) : Prop :=
  (∃ k, t ≤ k ∧ OpenBand N T (q+d) k G i m) ∨
  (Direct B q (q+d) ∧ (∀ c ∈ T (P.tip q 0,i), c ≤ pureFee t) ∧
    ∃ u v, ⊥ < u ∧ v ∈ T m ∧ lowFee t u ≤ v) ∨
  ((∀ ⦃g j⦄, q ≤ j → B g j (q+d) → g ≤ P.tip q 0) ∧
    ∃ k u v w, read v = read u ++ [0] ∧ T (P.tip q 0,i) = [lowFee k u] ∧ w ∈ T m ∧ lowFee k v ≤ w)

/-- 额外行的定价条件。正次行在后面尚有低位而读整次。晚延长里新发的
    低价用到的连续双宿主数小于被延长的正次。 -/
structure Rates (A B : Table) (q d x : ℕ) (h : Addr) (T : Ledger α)
    (N : ℕ → α) (read : α → List ℕ) : Prop where
  names : StrictMono N
  positive : ∀ j, ⊥ < N j
  order : Monotone read
  full : ∀ a ∈ rows B (x+d), old A x q d a ≠ true → 0 < a.1.deg → T a = [pureFee a.1.deg]
  extension : ∀ ⦃a b P G⦄, GroupAt A B x q d a b P G → a.1 < G → a.1.deg = 0 →
    ∀ c ∈ T a, (ofLex c).1 < G.deg
  past : ∀ ⦃a b P G⦄, GroupAt A B x q d a b P G → P ≠ .sky → P ≤ h →
    ∀ ⦃i g⦄, Direct B (q+d) (i+d) → Inside B (i+d) (x+d) → B g (q+d) (i+d) →
      P < g → OpenBand N T (q+d) (P.deg-1) G a.2 (move q d b)
  active : ∀ ⦃a b P G t⦄, GroupAt A B x q d a b P G → h = P.tip q t →
    Current read B q d t N T P G a.2 (move q d b)

theorem GroupAt.new_root (r : GroupAt A B x q d a b P G) : old A x q d (G,a.2) ≠ true := by
  intro e
  obtain ⟨y,v,k⟩ := mem_old.mp e
  have eq : G = y.1.map (push q d) := (congrArg Prod.fst k).symm
  have u := r.cap
  rw [eq] at u
  exact r.bound.ne (eq.trans (congrArg (Addr.map (push q d))
    (u.unique (.same (pushMono q d) (Table.valid (mem_rows.mp v).1))).symm))

theorem snoc_more (L : List ℕ) : L < L ++ [0] := by
  induction L with
  | nil => exact List.Lex.nil
  | cons a L ih => exact List.Lex.cons ih

variable {read : α → List ℕ}
namespace Rates
variable (p : Rates A B q d x h T N read) (r : GroupAt A B x q d a b P G)
include p r

theorem whole (u : 0 < G.deg) : T (G,a.2) = [pureFee G.deg] :=
  p.full _ r.actual r.new_root u

theorem open_lt {k : ℕ} (l : G.deg ≤ k) (z : OpenBand N T (q+d) k G a.2 (move q d b)) :
    ∀ c ∈ T (G,a.2), ∃ v ∈ T (move q d b), c < v := by
  obtain ⟨u,v,m,e⟩ := z
  intro c t
  refine ⟨v,m,lt_of_lt_of_le ?_ e⟩
  rcases (Nat.zero_le G.deg).eq_or_lt with w|w
  · exact (u w.symm _ t).trans_lt (Prod.Lex.right _ (p.names (Table.lt r.gap)))
  rw [p.whole r w] at t
  obtain rfl := List.mem_singleton.mp t
  exact Prod.Lex.lt_iff.mpr (l.eq_or_lt.elim (fun eq => .inr ⟨eq,p.positive _⟩) Or.inl)

theorem principal (w : Window A B q d h) (l : x ≤ q+d) :
    ∀ c ∈ T (G,a.2), ∃ v ∈ T (move q d b), c < v := by
  rcases w.divide r with ⟨n,z⟩|⟨t,e⟩
  · obtain ⟨i,g,m,j,y,k⟩ := w.supply r l
    have f := r.loc
    rw [r.low] at f
    have up : P < g := (map_left (d:=d) f.valid.1 f.valid.2.1).symm.trans_lt
      (((shiftMono q d).monotone z).trans_lt k)
    exact p.open_lt r (Nat.le_sub_one_of_lt (r.bounds.degree n)) (p.past r n z m j y up)
  have bnd := w.current r e
  rcases p.active r e with ⟨k,m,u⟩|⟨direct,z,u,v,y,m,k⟩|⟨ceil,n,u,v,f,k,z,m,j⟩
  · exact p.open_lt r (bnd.trans m) u
  · intro c h'
    have le : c ≤ pureFee t := by
      rcases (Nat.zero_le G.deg).eq_or_lt with a|a
      · have eq := r.direct direct
        rw [← a] at eq
        rw [eq] at h'
        exact z _ h'
      rw [p.whole r a] at h'
      obtain rfl := List.mem_singleton.mp h'
      exact Prod.Lex.le_iff.mpr (bnd.eq_or_lt.elim (fun eq => .inr ⟨eq,le_rfl⟩) Or.inl)
    exact ⟨_,m,lt_of_le_of_lt le (lt_of_lt_of_le
      (show pureFee t < lowFee t u from Prod.Lex.right t y) k)⟩
  · have eq := le_antisymm (ceil r.start r.gap) r.bounds.lower
    have lt : u < v := lt_of_not_ge fun y => (snoc_more (read u)).not_ge (k ▸ p.order y)
    rw [eq,z]
    intro c t
    obtain rfl := List.mem_singleton.mp t
    exact ⟨f,m,lt_of_lt_of_le (show lowFee n u < lowFee n v from Prod.Lex.right n lt) j⟩

/-- 先用 G 的整次处理它在 z 以后的延长，再用低位像吸收整个 G 组。 -/
theorem smaller (w : Window A B q d h) (l : x ≤ q+d) (e : old A x q d a ≠ true) :
    ∀ c ∈ T a, ∃ v ∈ T (move q d b), c < v := by
  intro c u
  rcases r.kind with z|⟨z,y,_⟩
  · apply p.principal r w l
    rwa [show (G,a.2) = a from Prod.ext z.symm rfl]
  have k : (ofLex c).1 < G.deg := by
    rcases (Nat.zero_le a.1.deg).eq_or_lt with v|v
    · exact p.extension r z v.symm c u
    rw [p.full _ r.dest e v] at u
    obtain rfl := List.mem_singleton.mp u
    exact y
  obtain ⟨v,t,s⟩ := p.principal r w l (pureFee G.deg)
    (by rw [p.whole r (Nat.zero_lt_of_lt y)];exact List.mem_cons_self)
  exact ⟨_,t,lt_trans (show c < pureFee G.deg from Prod.Lex.lt_iff.mpr (.inl k)) s⟩
end Rates
end R5Z.Failure.FeeStar
