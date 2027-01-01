import R5ZFrontPaySourceRun
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

open Grant

theorem back_trim (v : 2 < q) (l : q ≤ i) {a b : ℕ} (y : b ≤ a)
    (s : records A (i+1) = Grant.emit i (.back a))
    (t : records A (i+1+d) = Grant.emit (i+d) (.back b)) : Trim A q d (i+1) := by
  have head : moved q d (entry i publicRow) = entry (i+d) publicRow := by
    simp [moved,entry,publicRow,Addr.map,push,v,l.not_gt]
  cases b with
  | zero =>
    apply prefix_trim
    rw [s,t];cases a <;> simp [Grant.emit,head]
  | succ b =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le y
    rw [show b+1+a=b+a+1 by omega] at s
    rw [Grant.emit] at s t
    intro j g p
    have k : entry j g ∈ records A (i+1+d) := (has _).mpr p
    rw [t] at k
    simp only [List.mem_cons,List.not_mem_nil,or_false,entry,toLex.injective.eq_iff,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨i,publicRow,(has (entry i publicRow)).mp (by rw [s];simp),
        (push_right l).symm,le_of_eq (congrArg (fun r => (ofLex r).2) head.symm),?_⟩
      intro k t e h
      exact (h.not_ge (Nat.lt_succ_iff.mp (Table.lt e.bit))).elim
    refine ⟨2,Table.bare 2 (b+a+1),(has (entry 2 (Table.bare 2 (b+a+1)))).mp (by rw [s];simp),
      by simp [push,v],?_,?_⟩
    · simp only [Table.bare,Addr.map,push,if_pos v]
      exact (bare_mono 2).monotone (by omega)
    intro k z e h
    have u : entry k z ∈ records A (i+1) := (has _).mpr e
    rw [s] at u
    simp [entry,h.ne'] at u
    obtain ⟨rfl,rfl⟩ := u
    have w := ((has (entry (k+d) publicRow)).mp (by rw [t];simp)).bit
    simpa [col,entry,publicRow,Addr.map,push,l.not_gt,v] using w

variable {f : ℕ → Grant}

theorem Step.span (h : Step A f) (a : 2 ≤ i) (l : i < j) (b : j+1 < A.n) :
    Falls (f i) (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (show i ≤ j by omega).eq_or_lt with rfl|v
    · exact h a b
    exact Grant.trans (ih v (by omega)) (h (by omega) b)

/-- At the first anchor the public address itself moves. An own zero can
    follow a public grant there only at the anchor's own slot. -/
def Allowed (q i : ℕ) : Grant → Grant → Prop
  | .own n, .own m => m ≤ n
  | .own _, .back _ => True
  | .back _, .own m => q = 2 ∧ i = 2 ∧ m = 0
  | .back n, .back m => q = 2 ∨ m ≤ n

/-- Only matched prefixes within one returned interval are inspected. -/
def Checks (A : Table) (f : ℕ → Grant) := ∀ ⦃q d g i⦄, Live A q d g → q ≤ i → i < q+d →
  A.BelowCol (q+d) (i+1+d) → A.Slide A q d (i+1) → Allowed q i (f i) (f (i+d))

theorem Step.checks (t : Step A f) : Checks A f := by
  intro q d g i u l _ k _
  have := u.last.earlier
  have := Table.bound k.choose_spec
  have y := t.span (u.base.trans l) (by omega : i < i+d) (by omega)
  generalize f i = b at y ⊢
  generalize f (i+d) = c at y ⊢
  cases b <;> cases c <;> simp only [Allowed,Falls] at * <;> tauto

namespace Run
variable (r : Run A f) (s : Anchors A) (o : A.Ordered) (t : Step A f)
include r s o t

theorem back_late (live : Live A q d g) (l : q ≤ i) (b : i < q+d) {n : ℕ}
    (y : f i = .back n) : 2 < q := by
  rcases live.base.eq_or_lt with e|e
  · subst q
    have v := Table.bound live.copy
    have u := t.span (by omega : 2 ≤ i) b v
    have eq := r.rows (by omega : 2 ≤ 2+d) v
    rw [y] at u
    cases k : f (2+d) with
    | own _ => rw [k] at u;exact (False.elim u)
    | back m =>
      rw [k] at eq
      have p := (has (entry (2+d) publicRow)).mp (by rw [eq];cases m <;> exact .head _)
      have w := live.top.high (r.pub s o live.last.earlier (by omega))
      have z := ((shiftMono 2 d).monotone w).trans (p.top live.copy)
      have a : publicRow.map (push 2 d) = Table.bare (2+d) 0 := by simp [publicRow,Table.bare,Addr.map]
      rw [a] at z
      exact ((Addr.tip_left .sky live.last.earlier 0 0).not_ge z).elim
  exact e

omit r s o t in
theorem lower (l : q ≤ i) (p : A h i (i+1)) (m : SlotMax A (i+1+d) (i+d) g)
    (z : g < h.map (push q d)) : Lower A q d (i+1) := by
  refine ⟨_,_,p,fun j b y => Prod.Lex.lt_iff.mpr ?_⟩
  change j < push q d i ∨ j = push q d i ∧ b < h.map (push q d)
  rw [push_right l]
  have := Table.lt y
  exact (show j ≤ i+d by omega).lt_or_eq.imp_right (fun e => ⟨e,(m.high (e ▸ y)).trans_lt z⟩)

omit t in
theorem checked_funds (ch : Checks A f) (u : Live A q d g) : LocalRows A q d := by
  intro x l b k a c
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have z := u.base
  have p := u.last.earlier
  have v := Table.bound k.choose_spec
  have src := r.rows (by omega : 2 ≤ i) (by omega)
  have dst := r.rows (by omega : 2 ≤ i+d) (by omega)
  rw [show i+d+1=i+1+d by omega] at dst
  have y := ch u (by omega : q ≤ i) (by omega) k a
  cases e : f i with
  | own n =>
    have h : A (Table.bare i n) i (i+1) := ((has (entry i (Table.bare i n))).mp
      (by rw [src,e];exact .head _)).bit
    have shift : (Table.bare i n).map (push q d) = Table.bare (i+d) n := by
      simp [Table.bare,Addr.map,push,show ¬i < q by omega]
    left
    cases w : f (i+d) with
    | back m =>
      have j := (has (entry (i+d) publicRow)).mp (by rw [dst,w];cases m <;> exact .head _)
      exact lower (by omega) h (g:=publicRow) ⟨j.bit,fun ⦃_⦄ a => j.top a⟩
        (by rw [shift];exact Addr.tip_left .sky (by omega) _ _)
    | own m =>
      rw [e,w,Allowed] at y
      rcases y.eq_or_lt with rfl|y
      · exact (c (by rw [dst,w,src,e];simp [Grant.emit,moved,entry,Table.bare,Addr.map,push,
          show ¬i < q by omega])).elim
      have j := (has (entry (i+d) (Table.bare (i+d) m))).mp (by rw [dst,w];exact .head _)
      exact lower (by omega) h (g:=Table.bare (i+d) m) ⟨j.bit,fun ⦃_⦄ a => j.top a⟩
        (by rw [shift];exact bare_mono _ y)
  | back n =>
    rw [e] at src
    have h := (has (entry i publicRow)).mp (by rw [src];cases n <;> exact .head _)
    cases w : f (i+d) with
    | own m =>
      rw [e,w,Allowed] at y
      obtain ⟨rfl,rfl,rfl⟩ := y
      have eq : moved 2 d (entry 2 publicRow) = entry (2+d) (Table.bare (2+d) 0) := by
        simp [moved,entry,publicRow,Table.bare,Addr.map,push]
      have trim : Trim A 2 d (2+1) := by
        apply prefix_trim
        rw [src,dst,w];cases n <;> simp [Grant.emit,eq]
      exact .inr ⟨original,.inl (r.pub s o (by omega) v),r.paid s o a trim (by omega) v _⟩
    | back m =>
      rw [e,w,Allowed] at y
      rw [w] at dst
      rcases z.eq_or_lt with rfl|j
      · have l := (has (entry (i+d) publicRow)).mp (by rw [dst];cases m <;> exact .head _)
        left
        apply lower (i:=i) (by omega) h.bit (g:=publicRow) ⟨l.bit,fun ⦃_⦄ u => l.top u⟩
        change publicRow < publicRow.map (push 2 d)
        rw [show publicRow.map (push 2 d) = Table.bare (2+d) 0 by simp [publicRow,Table.bare,Addr.map]]
        exact Addr.tip_left .sky (by omega) _ _
      exact .inr ⟨original,.inl (r.pub s o (by omega) v),
        r.paid s o a (back_trim j (by omega) (y.resolve_left j.ne') src dst) (by omega) v _⟩

theorem funds (u : Live A q d g) : LocalRows A q d := r.checked_funds s o t.checks u

omit t in
theorem checked_payments {w : Expr} (ch : Checks A f) (e : A = code w) : Payments w := by
  subst A
  exact ⟨(r.siblings o).1,(r.siblings o).2,fun ⦃_ _ _⦄ l _ _ => r.checked_funds s o ch l,
    fun ⦃_ _ _⦄ l _ _ => .inl (r.checked_funds s o ch l)⟩

theorem payments {w : Expr} (e : A = code w) : Payments w := r.checked_payments s o t.checks e

end Run
end R5ZFrontPaySource
