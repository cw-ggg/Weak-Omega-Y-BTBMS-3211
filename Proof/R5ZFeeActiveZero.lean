import R5ZFeeActiveTwins
/-! 全域首败含从 0 出发的返回。故在首败以前不能出现正次行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

theorem pre_zero (o : A.Ordered) (s : Anchors A) (f : First A q d j)
    (l : x < j+d) (r : A h i x) : h.deg = 0 := by
  induction x using Nat.strong_induction_on generalizing i h with
  | h x ih =>
    have z := Table.root r
    have y := at_next o z
    have h0 := Table.lt z
    have v : h ≤ Addr.sky.tip h.q 0 := by
      rcases Nat.eq_zero_or_pos h.q with e|e
      · rw [e] at y ⊢;exact s.first.high y
      have a : A.Return 0 (0+h.q) := fun ⦃_ _⦄ k => (Nat.not_lt_zero _ k).elim
      obtain ⟨g,b,w⟩ := max_on (s:={g | A g h.q (h.q+1)})
        ((A.finite _).subset (fun _ t => ⟨_,t⟩)) ⟨_,y⟩
      have p : SlotMax A (0+h.q+1) (0+h.q) g := by
        rw [Nat.zero_add];exact ⟨b,fun ⦃_⦄ t => w _ t⟩
      have k := (first_head o a e (fun u => by have := f.time u;omega) s.first p).1
      rw [ground,Addr.map_tip,push_at,Nat.zero_add] at k
      exact (w _ y).trans k
    cases h with
    | sky => exact (Table.pos r rfl).elim
    | tip H t n =>
      cases H with
      | sky =>
        by_contra a
        exact (Addr.tip_right _ _ (Nat.pos_of_ne_zero a)).not_ge v
      | tip P u b =>
        have k := ((Table.loc z).prefix.resolve_left (by simp))
        have p := (Addr.permits_iff (Table.pos k)).mp (Table.valid z).2.2
        have eq : (P.tip u b).deg = 0 := by
          have k0 := Table.root k
          exact ih _ h0 (h0.trans l) k0
        omega

def Empty (A : Table) (X : ℕ) := ∀ ⦃f m h⦄, Issuer A f m h → X ≤ f

theorem pre_empty (o : A.Ordered) (s : Anchors A) (f : First A q d j) : Empty A (j+d) :=
  fun ⦃_ _ _⦄ h => le_of_not_gt fun t => h.positive.ne (pre_zero o s f t h.last.paid.1).symm

theorem Empty.prefix (e : Empty A X) (w : A.Same B n) (t : n ≤ X) : Empty B n :=
  fun ⦃_ _ _⦄ p => le_of_not_gt fun l => (t.trans (e (issuer_before w.symm l p))).not_gt l

theorem Empty.no_site (e : Empty A X) (o : A.Ordered) (b : A.n ≤ X+1) : ¬ Site A m u v := by
  rintro ⟨_,_,c⟩
  have y := e c.source
  have a := c.first o
  have t := c.range o
  have := t.nonempty.trans_le t.bound; omega

theorem Empty.clear (e : Empty A X) (o : A.Ordered) (b : A.n ≤ X+1) : Returns A ∧ Inactive A := by
  exact ⟨⟨fun ⦃_ _ _ _ _ _ _⦄ p => (e.no_site o b p.site).elim,
    fun ⦃_ _ _ _ _ _⦄ p => (e.no_site o b p).elim⟩,
    fun ⦃_ _ _ _⦄ p => (e.no_site o b p).elim⟩

theorem empty_short (o : A.Ordered) (s : Anchors A) (f : First A q d j) (b : A.n ≤ j+d+2) :
    Forest.Short A q d j := by
  have atX : ∀ ⦃x m h⦄, LastPaid A x m h → 0 < h.deg → j+d ≤ x :=
    fun ⦃_ _ _⦄ p l => le_of_not_gt fun a => l.ne (pre_zero o s f a p.paid.1).symm
  constructor
  · intro r m H g p h _ _ _ _ _ t
    have := atX p h;have := t.bound_end;omega
  · intro r m H g L p h _ _ _ _ _ _ _ _ t
    have := atX p h;have := t.bound_end;have := t.width;omega
  · intro r m H g L p h _ _ _ _ _ _ _ _ _ _ _ t
    have := atX p h;have := t.bound_end;have := t.width;have := t.start;omega
  intro x m L h p _ _ _ _ _ _ _ t
  have := (pre_empty o s f) p;have := t.bound_end;have := t.width;have := t.start;omega

theorem empty_checks (o : A.Ordered) (s : Anchors A) (f : First A q d j) (b : A.n ≤ j+d+2) :
    Returns A ∧ Inactive A ∧ Forest.Short A q d j := by
  have e := pre_empty o s f
  have hi : ∀ ⦃m u v⦄, Site A m u v → j+d < u ∧ v ≤ A.n := by
    rintro _ _ _ ⟨_,_,c⟩;exact ⟨(e c.source).trans_lt (c.first o),(c.range o).bound⟩
  refine ⟨⟨?_,?_⟩,?_,empty_short o s f b⟩
  · intro a m h x y u v p t l
    have := hi p.site;have := hi t.site;have := (t.range o).nonempty;omega
  · intro m u v x i j p dx l dy w k
    have := hi p;have := w.nonempty;have := dy.1.left;omega
  intro m u v i p _ t l; have := hi p;have := t.1.left;omega
end
end R5Z.Fee.Pieces.Forest.Active
