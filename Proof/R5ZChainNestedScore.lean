import R5ZChainNestedInsert

/-! 从左向右扫描实际内行。见证使第一分量加一、第二分量归零，普通内行只增加第二分量。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
open R5ZChain.HZY.Cap (label)
open scoped Classical
noncomputable section
abbrev Pair := Lex (ℕ × ℕ)

def digits (p : Pair) : Digits where
  val := List.replicate (ofLex p).1 (label 1) ++ List.replicate ((ofLex p).2+1) (label 0)
  ne := by simp
  desc := by
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),
      List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
    intro a u b v
    rw [(List.mem_replicate.mp u).2,(List.mem_replicate.mp v).2]
    exact (label_lt.mpr (by decide)).le
  alphabet := by
    intro z b;rcases List.mem_append.mp b with b|b
    · exact .inr (List.mem_replicate.mp b).2
    exact .inl (List.mem_replicate.mp b).2

theorem digits_lt : StrictMono (fun p => (digits p).val) := by
  have z {a b : ℕ} (l : a < b) : List.replicate a (label 0) < List.replicate b (label 0) := by
    induction a generalizing b with
    | zero => cases b with
      | zero => omega
      | succ b => rw [List.replicate_succ];exact List.nil_lt_cons _ _
    | succ a ih =>
      cases b with
      | zero => omega
      | succ b =>
        rw [List.replicate_succ,List.replicate_succ,List.cons_lt_cons_self]
        exact ih (by omega)
  intro p q l
  simp only [digits]
  rw [Prod.Lex.lt_iff] at l
  generalize (ofLex p).1 = a, (ofLex q).1 = b at *
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact z (by omega)
    | succ b =>
      rw [List.replicate_succ (n:=b),List.replicate_zero,List.nil_append,List.cons_append,List.replicate_succ]
      exact List.cons_lt_cons_iff.mpr (.inl (label_lt.mpr (by decide)))
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [List.replicate_succ (n:=a),List.replicate_succ (n:=b),List.cons_append,List.cons_append,List.cons_lt_cons_self]
      exact ih b (by omega)

def bump (A : Table) (r j t : ℕ) (p : Pair) : Pair :=
  if Row A r j t then
    if Mark A r j t then toLex ((ofLex p).1+1,0) else toLex ((ofLex p).1,(ofLex p).2+1)
  else p

def scan (A : Table) (r j : ℕ) : ℕ → Pair :=
  Nat.rec (motive:=fun _ => Pair) (toLex (0,0)) (fun t p => bump A r j t p)

theorem scan_succ : scan A r j (t+1) = bump A r j t (scan A r j t) := rfl

def price (A : Table) : Count := fun g _ j => digits (scan A (rootOf g) j (g.q+1))

theorem scan_mono : Monotone (scan A r j) := by
  apply monotone_nat_of_le_succ;intro i
  rw [scan_succ,bump];split_ifs
  · exact Prod.Lex.le_iff.mpr (.inl (Nat.lt_succ_self _))
  · exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,Nat.le_succ _⟩)
  exact le_rfl

theorem scan_lt (b : Row A r j t) (l : i < t) : scan A r j (i+1) < scan A r j (t+1) := by
  apply lt_of_le_of_lt (scan_mono l)
  rw [scan_succ,bump,if_pos b];split
  · exact Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_self _))
  exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Nat.lt_succ_self _⟩)
end
end R5ZChainNested
