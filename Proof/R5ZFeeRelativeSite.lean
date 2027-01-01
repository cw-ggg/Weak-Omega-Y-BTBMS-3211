import R5ZFeeRelativeStar
/-! 当前表只登记公用主点。相对许可足以控制本表内的每次同胞比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

theorem registered (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) :
    A publicRow 2 f ↔ publicAt A m := by
  have b := p.last.paid.1
  have l := (s.positive o b p.positive).1
  exact ⟨fun z => public_in_path (s.supplied o z b l).2,fun z => s.active o z b l⟩

theorem later_root (s : Anchors A) (o : A.Ordered) (p : Site A m u v) : 2 < u := by
  obtain ⟨_,_,c⟩ := p
  exact (s.positive o c.source.last.paid.1 c.source.positive).2.trans_lt
    (c.source.direct.1.left.trans (c.first o))

theorem returns (s : Anchors A) (o : A.Ordered) (k : Local A 2) : Returns A where
  outside := fun ⦃_ _ _ _ _ _ _⦄ a _ _ _ _ => k (later_root s o a.site).le
  inside := fun ⦃_ _ _ _ _ _⦄ a b _ _ _ _ _ _ _ => k ((later_root s o a).trans b.1.left).le

theorem first_returns (s : Anchors A) (o : A.Ordered) (p : FirstFrom A 2 q d j)
    (k : CheckAt A (Pending q d j)) : Returns A where
  outside := fun ⦃_ _ _ _ _ _ _⦄ a b l _ y h => k.copies a b l y
    (p.pending (later_root s o a.site).le h) h
  inside := fun ⦃_ _ _ _ _ _⦄ a b l c t z e _ y h => k.siblings a b l c t z e y
    (p.pending ((later_root s o a).trans b.1.left).le h) h

theorem marked (s : Anchors A) (o : A.Ordered) (c : Returns A) (p : Site A m u v)
    (z : publicAt A m) : Marked A m u v := by
  have t := c.place s o p
  exact ⟨t,fun ⦃_⦄ d l => t.mark l d s o z⟩

def Scoped (A : Table) (σ : Atlas) :=
  ∀ ⦃m u v i⦄, Site A m u v → publicAt A m → Direct A u i → i < v →
    let t := σ.fill A m u v i
    Kids A u false i v (rows A i v) ∧
    match absName A m v i with
    | none => t.tail = weak A u i v ∧ moveWord 2 (u-2) t.tail = rows A i v
    | some n => ∃ j ≤ v, RootRange A (records A i) i j ∧
        ∃ z H D, Kids A i true (i+1) z H ∧ Kids A i false z j D ∧
          t.core = rename (σ.coding u i (n/2)) (records A i :: H) ∧
          t.low = rename (σ.coding u i (n/2)) D

theorem scope_ok (a : Anchored σ) (o : A.Ordered) (s : Anchors A) (c : Returns A) :
    Scoped A σ := by
  intro m u v i h z r l
  have p := marked s o c h z
  refine ⟨p.low o r l,?_⟩
  cases k : absName A m v i with
  | none =>
    have n : rel A m v i = none := by
      unfold absName at k
      rw [← expand_body,Option.map_eq_none_iff] at k
      exact k
    have t : (σ.fill A m u v i).tail = weak A u i v := by rw [Atlas.fill,fill];simp only [n];rfl
    have y := (p.thin o r l k).thick s o le_rfl (p.base.trans p.before.le) 0
    rw [Nat.add_zero,run_zero] at y
    exact ⟨t,by rw [t];exact y⟩
  | some n =>
    obtain ⟨j,b,w⟩ := find_root o p.block r.1.left l
    obtain ⟨z,H,D,h0,d0,r0⟩ := (p.stem r w b k).inner o a
    exact ⟨j,b,w,z,H,D,h0,d0,congrArg (fun y => (ofLex y).1) r0,congrArg (fun y => (ofLex y).2) r0⟩

theorem tails (s : Anchors A) (o : A.Ordered) (σ : Atlas) (a : Marked A m u v)
    (b : Marked A m x y) (l : 2 ≤ q) (e : q ≤ x) (z : u = x+d) :
    Tails A (σ.parts A) (here m u v) (shiftSide m x y q d) := by
  refine ⟨fun ⦃_⦄ _ k _ => weak_pos A _ k,?_⟩
  intro i j i0 i1 j0 j1 _ r t cmp
  have h := (a.thin o i0 i1 r).thick s o le_rfl (a.base.trans a.before.le) 0
  have g := (b.thin o j0 j1 t).thick s o l e d
  change run A 2 0 i v ≤ run A q d j y at cmp
  change Keeps (run A 2 0 i v) (run A q d j y) (weak A u i v) (weak A x j y)
  rw [← h,← g,Nat.add_zero,z] at cmp ⊢
  have k : StrictMono (moveWord 2 (x+d-2)) := map_strict (map_strict (moved_strict _ _))
  exact (k.le_iff_le.mp cmp).lt_or_eq.imp_right (fun h => ⟨h,congrArg _ h⟩)
end
end R5Z.Fee.Pieces.Forest.Relative
