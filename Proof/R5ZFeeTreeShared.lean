import R5ZFeeTreeNext
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}

structure Entry (A : Table) (q : ℕ) : Prop where
  root : Anchors A
  ord : A.Ordered
  next : ∃ g, A g q (q+1) ∧ ground < g

def Signal (A : Table) (q : ℕ) := ∀ ⦃x d⦄, 2 ≤ x → x+d ≤ q →
    col A x = col A (x+d) → ¬ A.Over x d (x+1)

theorem Entry.place (r : Entry A q) (c : Signal A q) (a : Site A m u v) (y : u ≤ q) : Place A m u v := by
  obtain ⟨f,h,p⟩ := a
  apply Forest.place r.root r.ord p.source p.strict (p.range r.ord)
  intro z l j t b
  obtain rfl : j = f+2 := by have := b.start;omega
  have root := p.source.direct.1.left
  have old := (r.root.positive r.ord p.source.last.paid.1 p.source.positive).2
  refine c (by omega : 2 ≤ f+1) (by omega : f+1+(u-(f+1)) ≤ q) ?_ b
  rw [Nat.add_sub_of_le l.le]
  apply record_same
  have w := (p.range r.ord).starts
  have h0 := (test_two (by have := (p.range r.ord).bound;omega : f+2 < A.n) m h).mp p.strict
  have e := ((mirror_iff p.source).mp w).choose_spec.1
  have k := record_before r.ord l (fun ⦃_ _⦄ y => Nat.lt_succ_iff.mpr (e.direct.2 ⟨_,y⟩))
  exact (h0.resolve_left (fun n => n.not_ge (w.symm.trans_le k))).1.trans w.symm

theorem Entry.cut (r : Entry A q) (c : Signal A q) (p : Issuer A f m h) (t : after A f < limit f m h)
    (l : f ≤ q) (b : A secondRow m q) : rawStop A f m h ≤ q := by
  obtain ⟨_,y,high⟩ := r.next
  have n := l.lt_of_ne (by rintro rfl;exact test_end y high m h t)
  by_contra! u
  obtain ⟨i,j,z,u0,u1⟩ := (raw_ranges r.ord t).inside n u
  have site := r.place c ⟨f,h,p,t,z⟩ u0
  rcases u0.eq_or_lt with rfl|u0
  · exact high.not_ge (site.weak (Nat.lt_succ_self _) ((site.block.span _).mp ⟨_,y⟩).2
      site.before.le le_rfl y)
  exact first_lt.not_ge (site.weak u0 u1 le_rfl site.before.le b)

variable (r : Entry A q) (s : Entry B q) (e : A.Same B (q+1))
include r s e
theorem test (l : f ≤ q) (m : ℕ) (h : Addr) :
    (after B f < limit f m h ↔ after A f < limit f m h) ∧ (Isolated B f m h ↔ Isolated A f m h) := by
  obtain ⟨_,a,b⟩ := r.next
  obtain ⟨_,c,d⟩ := s.next
  constructor
  · rcases (show q = f ∨ q = f+1 ∨ f+2 ≤ q by omega) with rfl|rfl|z
    · exact iff_of_false (test_end c d _ _) (test_end a b _ _)
    · rw [test_prev c d,test_prev a b,records_before e (Nat.lt_succ_self _)]
    have a' := Table.bound a
    have b' := Table.bound c
    rw [test_two (by omega : f+2 < B.n),test_two (by omega : f+2 < A.n),
      records_before e (by omega : f+1 < q+1),records_before e (by omega : f+2 < q+1)]
  rcases lt_or_ge (f+2) q with z|z
  · exact ⟨isolated_before e.symm (by omega) m h,isolated_before e (by omega) m h⟩
  exact iff_of_false (not_isolated c d l z _ _) (not_isolated a b l z _ _)

theorem equal_read (p : Stem A u i j k) (l : j ≤ q) (σ : Atlas) : σ.read B i = σ.read A i := by
  obtain ⟨_,_,y⟩ := p.pair
  have w := p.block.nonempty.trans_le l
  obtain ⟨_,a,_⟩ := s.next
  have b := Nat.lt_of_succ_lt (Table.bound a)
  have x := prefix_block (e.restrict (Nat.le_succ _)) r.ord s.ord b
    (records_before e (Nat.lt_succ_self _)).symm.le p.block l
  rw [p.read,Atlas.read,← records_before e (Nat.lt_succ_of_lt w),y,x]
  simp only [entry,ofLex_toLex,Atlas.tree,Atlas.coding,common_rows e (Nat.le_succ_of_le l)]

def SameNames (σ τ : Atlas) (q : ℕ) := ∀ k, k < q → σ.name k = τ.name k

variable (c : Signal A q)
include c
theorem single (a : Site A m u v) (b : Site B m u v) (l : v ≤ q) (z : publicAt A m)
    {σ τ : Atlas} (names : SameNames σ τ q) :
    readBundle B (priceStop B) (τ.fill B) m (u,v) = readBundle A (priceStop A) (σ.fill A) m (u,v) := by
  have u0 := (show u < v from by obtain ⟨_,_,w⟩ := a;exact (w.range r.ord).nonempty).le.trans l
  have pa := r.place c a u0
  have pb : Place B m u v := by
    obtain ⟨f,h,w⟩ := b
    have y := w.range s.ord
    refine ⟨by rw [y.starts];exact y,pa.base,pa.before,?_,?_⟩
    · intro x d k
      exact (e (by omega : x < q+1)).mp (pa.old d k)
    intro x i g d k n t h
    exact pa.weak d k n t ((e (by omega : x < q+1)).mpr h)
  rw [Atlas.fill,Atlas.fill,read_scan pa,read_scan pb]
  apply common_scan e pa (Nat.le_succ_of_le l) (Nat.lt_succ_self _)
  intro i d h
  have p : Marked A m u v := ⟨pa,fun ⦃_⦄ d l => pa.mark l d r.root r.ord z⟩
  cases t : absName A m v i with
  | none =>
    change weak B u i v = weak A u i v
    rw [weak,weak,common_rows e (Nat.le_succ_of_le l)]
  | some n =>
    obtain ⟨j,a,k⟩ := find_root r.ord p.block d.1.left h
    have st := p.stem d k a t
    have f : τ.read B i = σ.read A i := by
      rw [equal_read r s e st (a.trans l) τ,st.read,st.read]
      have e0 := names _ (st.before.trans (d.1.left.trans (h.trans_le l)))
      have e1 : σ.extend (n/2) = τ.extend (n/2) := by funext i;rw [Atlas.extend,Atlas.extend,e0]
      simp only [Atlas.tree,Atlas.coding,e1,e0]
    exact ⟨congrArg (fun t => (ofLex t).1) f,congrArg (fun t => (ofLex t).2) f⟩

theorem shared (p : Issuer A f m h) (t : after A f < limit f m h) (l : f ≤ q)
    (z : publicAt A m) (b : A secondRow m q) {σ τ : Atlas} (names : SameNames σ τ q) :
    readBundles B (priceStop B) (τ.fill B) f m h = readBundles A (priceStop A) (σ.fill A) f m h := by
  have u := r.cut c p t l b
  have b0 := (test r s e l m h).1.mpr t
  have p0 := issuer_before e (Nat.lt_succ_of_le l) p
  have R := raw_ranges r.ord t
  obtain ⟨_,v,_⟩ := s.next
  have eq := (raw_ranges s.ord b0).unique (R.same e s.ord (Table.bound v) (Nat.lt_succ_of_le u))
  rw [readBundles,readBundles,eq.1]
  apply List.map_congr_left
  rintro ⟨i,j⟩ a
  exact single r s e c ⟨f,h,p,t,a⟩ ⟨f,h,p0,b0,by rw [eq.1];exact a⟩ ((R.range a).2.trans u) z names

theorem same_source (p : Issuer A f m h) (l : f ≤ q) (z : publicAt A m) (b : A secondRow m q)
    (σ : Atlas) : (pricePlus B f ↔ pricePlus A f) ∧
      fromPrice B (quoteBody B (σ.fill B)) f = fromPrice A (quoteBody A (σ.fill A)) f := by
  have y := Nat.lt_succ_of_le l
  have p' := issuer_before e y p
  obtain ⟨a,iso⟩ := test r s e l m h
  rw [price_plus p,price_plus p',from_price p,from_price p']
  refine ⟨and_congr (not_congr a) (not_congr iso),?_⟩
  by_cases u : after A f < limit f m h
  · rw [if_pos (a.mpr u),if_pos u,quoteBody,quoteBody,quote_at p',quote_at p,shared r s e c p u l z b (show SameNames σ σ q from fun _ _ => rfl),
      decoded,decoded,unrank_before e ((Table.lt p.last.paid.1).trans y)]
  rw [if_neg (mt a.mp u),if_neg u]

end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
