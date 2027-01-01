import R5ZFrontYReturnAnchor

/-! First changed weak packet, read on the same padded table as the candidate. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Fee R5Z.Outer R5ZZoneYRun
open R5Z.Cantor R5ZFrontGate R5ZRaiseGridY
open R5Z.Letter (Blocks)
open OneY.Normalization (push push_right)
variable {H f u y tail : Letter.Word} {s t : Expr} {x d i k m n : ℕ} {ds : Blocks}

theorem lowest {A : OmegaY.Normalization.Scale.Table} (p : A.Peak x ground i) :
    records A x = [entry i ground] := by
  have b ⦃h j⦄ (t : A h j x) : h = ground ∧ j ≤ i := by
    have e := le_antisymm (p.high t).1 (ground_le (Table.valid t))
    exact ⟨e,(p.high t).2 e⟩
  have a : entry i ground ∈ records A x := (has _).mpr ⟨p.bit,fun ⦃_⦄ h => (b h).1.le,
    fun ⦃_ _⦄ l h => (l.not_ge (b h).2).elim⟩
  have eq (w) (r : w ∈ records A x) : w = entry i ground := by
    have y := (has w).mp r
    have u := b y.bit
    have l := u.2.eq_or_lt.resolve_right fun l => (y.later l p.bit).ne u.1.symm
    exact congrArg toLex (Prod.ext l u.1)
  obtain ⟨z,zs,c⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem a)
  have h := Outer.sorted A x
  rw [c] at h eq ⊢
  cases zs with
  | nil => rw [eq z List.mem_cons_self]
  | cons w ws =>
    have e := (eq z List.mem_cons_self).trans (eq w (.tail _ List.mem_cons_self)).symm
    exact (((List.pairwise_cons.mp h).1 w List.mem_cons_self).ne' e).elim

/-- The ordinary value is fetched from the actual directory of the candidate.
    The new packet has at least one child before its tail. -/
theorem paid_packet (l : 4 ≤ m) (a : RealHead f) (o : supportLeaves f ⊆ old n)
    (q : supportLeaves H ⊆ old n) (p : Paid (table n f) (ds,u) y)
    (c : R5ZZoneYRun.Valid true m ds u) (k : ds ≠ [])
    (e : t.val.drop x = lowOut m y ++ tail) (r : R5ZZoneYRun.Stop m tail)
    (h : t.val.take (x+1) = s.val.take (x+1) → ∃ z w, z ∈ names H ∧ Point z ∧ z ≠ [] ∧
      s.val.drop x = lowOut m z ++ w ∧ R5ZZoneYRun.Stop m w) : Packet s t x := by
  intro a0
  obtain ⟨z,w,b,j,g,d,t0⟩ := h a0
  have v : leaves (Codec.words.read z).term ⊆ old n := fun _ i => q (member_directory.mpr ⟨_,b,i⟩)
  have z0 := plain_price (f:=f) j g v
  refine ⟨m,?_,?_⟩
  · obtain ⟨_,b⟩ := R5ZRenameY.start p.point p.2.1 m
    rw [e,b];rfl
  rw [Outer.Y.packet,Outer.Y.packet,e,d,(cut (low_out p.point _).1 r).1,(cut (low_out j _).1 t0).1]
  apply (Paid.compare (padded a o).dst l z0 p).mp
  change lowOut m z < _
  obtain ⟨_,e0⟩ := R5ZRenameY.start j g m
  obtain ⟨_,e1⟩ := c.data.2.1
  rw [e0,e1,leading,if_neg k];exact List.Lex.rel (by omega)

/-- Construct the charged branch directly from the two actual columns.
    The second-row witness may be supplied at position one. -/
theorem Layout.of_peak (w : Written s H) (r : Rehang s t d k) (a : 2 ≤ i)
    (p : (code t).Peak (3+k) ground i)
    (g : (code s) ground (i+d) (3+k+d))
    (l : ∀ ⦃j h⦄, (code s) h j (3+k+d) → j ≤ i+d ∧ (2+d ≤ j → h ≤ ground))
    (v : (code s) secondRow 1 (3+k+d)) (b : Packet s t (3+k)) : Layout s t d := by
  refine .charged k i (p.bound.trans_eq (code_n _)) ((Table.bound g).trans_eq (code_n _)) r (lowest p) ?_ b
  rw [push_right _ a]
  exact early_tail (by omega) g l (w.second (by omega) v)

end R5ZFrontYReturn
