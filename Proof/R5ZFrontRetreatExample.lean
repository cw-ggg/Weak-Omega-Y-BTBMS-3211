import R5ZFrontRetreatEffective

/-! On a genuine ordered six-column table, isolate the incorrect attachment. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
noncomputable section
variable {A : Table} {x m : ℕ} {H g : Addr}

/-- An early stop, an overfull payment and the last column all preserve the
    first retained coin even when the global return fails. -/
theorem retains (K : ℕ → Invoice) (p : LastPaid A x m H) (z : 0 < H.deg)
    (y : (∃ g, SlotMax A (x+1) x g ∧ g < H.tip x 0 ∧ Continued A (x+1) g) ∨
      (∃ h, H < h ∧ A h x (x+1)) ∨ A.n ≤ x+1) :
    Keeps ((priceBook A K).atRow x H) ((priceBook A K).name x) H.deg m := by
  intro a b D l r _ _ _
  rcases y with ⟨g,t,w,c⟩|⟨h,u,v⟩|y
  · have k : A.BelowCol x (x+1) := ⟨_,t.bit⟩
    have q := (slotMax k).choose_spec
    have e := le_antisymm (t.high q.bit) (q.high t.bit)
    apply (l.not_ge ?_).elim
    rw [priceBook,compute,Fee.step]
    simp only [dif_pos k,e]
    rw [close,if_pos c]
    exact below_bound (priceSheet A K) p.paid.1 ⟨k,fun ⦃_⦄ b => Nat.lt_succ_iff.mp b.left⟩
      (fun ⦃_⦄ y => (t.high y).trans_lt w)
  · exact (r.not_gt ((step_read (empty_ok _ (priceSheet A K)) (compute _ _ _ _ _)).above p z u v)).elim
  have k : ¬ A.BelowCol x (x+1) := fun h => (Table.bound h.choose_spec).not_ge y
  rw [priceBook,compute,Fee.step] at l
  simp only [dif_neg k] at l
  exact (List.not_lt_nil _ l).elim

open Sample
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

variable (s : Anchors A) (o : A.Ordered) (b : A.bit = Cert.bit (Sample.grid false))
  (n : A.n = 6) (f : FirstFrom A 2 3 1 4)
include s o b n f in
theorem all_kept (K : ℕ → Invoice) : Fee.Retained (priceBook A K) A := by
  intro x m H p z
  have r := (s.positive o p.paid.1 z).2.trans_lt (Table.lt p.paid.1)
  apply retains K p z
  by_cases l : A.n ≤ x+1
  · exact .inr (.inr l)
  rcases (show x = 3 ∨ x = 4 by omega) with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := p.unique (Sample.last b)
    exact .inl ⟨_,top b,by decide +kernel,2,highRow,by decide +kernel,by rw [b,Cert.bit];decide +kernel⟩
  obtain ⟨rfl,rfl⟩ := p.unique (Positive.returned o f (Sample.last b) (miss b))
  exact .inr (.inl ⟨Cert.single 4 0,by decide +kernel,by rw [b,Cert.bit];decide +kernel⟩)

include b in
theorem access : OpenAt A (3+1) (4+1-1) := by
  intro i m h a l _
  have r : i = 4 := le_antisymm l (a.elim Eq.le fun v => v.left.le)
  subst i;rw [b,Cert.bit];decide +kernel

include s o b n f in
theorem no_route (y : TreeOrder A) (σ : Atlas) : ¬ Route (priceBook A (Relative.cost σ A)) A 3 4 := by
  intro h
  have v := uncovered s o f (.inr (pub b)) (top b).bit public_lt y (Sample.last b) (by decide)
    (miss b) (all_kept s o b n f _) (opened s o f (.inr (pub b)) (top b).bit public_lt (access b)) h
  have u := (v.uncompressed.strict (Sample.last b) (by decide) (miss b)).1
  obtain ⟨l,r⟩ := difference b o f (quoteBody A (σ.fill A))
  exact Nat.zero_ne_one (congrArg (fun t : Coin => (ofLex (ofLex t).2).1)
    (List.singleton_inj.mp (l.symm.trans (u.trans r))))

/-- At a real positive first failure, even complete retention on the entire
    auxiliary ledger and access through the entire overlap cannot give a route. -/
theorem counterexample : ∃ w : Expr, w.val = [1,2,4,9,19,40] ∧ FirstFrom (code w) 2 3 1 4 ∧
    Sorted (code w) ∧ Review w 3 1 4 publicRow ∧ OpenAt (code w) 4 4 ∧
    (∀ K : ℕ → Invoice, Fee.Retained (priceBook (code w) K) (code w)) ∧
    ∀ σ, Groups σ (code w) 3 (fun _ => 1) (highRows (code w) 3) ∧
      ¬ Route (priceBook (code w) (Relative.cost σ (code w))) (code w) 3 4 := by
  obtain ⟨w,e,b,f,_,z,_,_,r,t,_⟩ := negative
  have s := relative (s:=w) (by rw [e];rfl)
  have n : (code w).n = 6 := by rw [code_n,len,e];rfl
  obtain ⟨i,u⟩ := source3 b
  exact ⟨w,e,f,r,t,access b,all_kept s (code_order _) b n f,fun σ =>
    ⟨issuer_group s (code_order _) i rfl z u σ,no_route s (code_order _) b n f t.1 σ⟩⟩

section Real
variable (c : A.bit = Cert.bit (Sample.grid true)) (l : A.n = 7) (u : FirstFrom A 2 3 2 4)
include s o c l u

theorem retained_full (K : ℕ → Invoice) : Fee.Retained (priceBook A K) A := by
  intro x m H p z
  have r := (s.positive o p.paid.1 z).2.trans_lt (Table.lt p.paid.1)
  apply retains K p z
  by_cases w : A.n ≤ x+1
  · exact .inr (.inr w)
  rcases (show x = 3 ∨ x = 4 ∨ x = 5 by omega) with rfl|rfl|rfl
  · obtain ⟨rfl,rfl⟩ := p.unique (Sample.last c)
    exact .inr (.inl ⟨Cert.single 3 0,by decide +kernel,by rw [c,Cert.bit];decide +kernel⟩)
  · have a : A (Cert.single 3 0) 3 4 := by rw [c,Cert.bit];decide +kernel
    have t : ∀ b ∈ Sample.grid true 4, b.1 ≤ Cert.single 3 0 := by decide +kernel
    have y := le_antisymm (p.high a) (t (H,m) (by have a := p.paid.1;rw [col,c] at a;exact a))
    change Cert.single 3 0 = H at y
    rw [←y] at z;exact (lt_irrefl 0 z).elim
  obtain ⟨rfl,rfl⟩ := p.unique (Positive.returned o u (Sample.last c) (miss c))
  exact .inr (.inl ⟨Cert.single 5 0,by decide +kernel,by rw [c,Cert.bit];decide +kernel⟩)

theorem real_route (ord : TreeOrder A) (σ : Atlas) : Route (priceBook A (Relative.cost σ A)) A 3 5 := by
  let R := priceBook A (Relative.cost σ A)
  have p := Sample.last c
  have t : 0 < highRow.deg := by decide
  have y := Positive.returned o u p (miss c)
  have v := Sample.peak c
  have a := (closed_iff o).mpr ord
  have r := regular s o a
  have sib := twin_siblings o (quote_at_source s o r σ).accepted (Boundary.twins s o r a σ)
  obtain ⟨eq,i,z,k⟩ := after_late v y (by decide) (retained_full s o c l u (Relative.cost σ A)) sib (empty_ok _ _)
  have left : R.owed 3 2 highRow = [mark 2 (pureFee 1)] := high_due p t (empty_ok _ _)
    (h:=Cert.single 3 0) (by decide +kernel) (by rw [c,Cert.bit];decide +kernel)
  have right : R.owed 5 2 highRow = [mark 2 (pureFee 1)] := high_due y t (empty_ok _ _)
    (h:=Cert.single 5 0) (by decide +kernel) (by rw [c,Cert.bit];decide +kernel)
  have q := (Positive.paid (R:=R) o u (top c).bit p t (miss c)
    (public_absorbed o s (by decide) v _ _) left (by simp [mark])).mpr (left.trans right.symm)
  refine ⟨3,publicRow,i,(· = 3),v,z,?_,3,.refl,⟨rfl,?_⟩,?_⟩
  · intro x i a t;exact (a.1.ne' t.1).elim
  · change Physical.Starts i (tailAt R A 3 (3+2)) at k
    rw [q.query] at k;exact k
  change _ ≤ Physical.scan _ [] _
  exact (eq.symm.trans q.query).le
end Real

/-- Real transfer and complete old grouping still do not pay for the column of
    the first strict rise. In particular one cannot omit the local fee check. -/
theorem distinction : ∃ w : Expr, w.val = [1,2,4,9,23,19,41] ∧ FirstFrom (code w) 2 3 2 4 ∧
    Review w 3 2 4 publicRow ∧ OpenAt (code w) 5 5 ∧
    ∀ σ, Fee.Retained (priceBook (code w) (Relative.cost σ (code w))) (code w) ∧
      Route (priceBook (code w) (Relative.cost σ (code w))) (code w) 3 5 ∧
      RankedHigh (fees σ (code w)) (code w) (priceStop (code w)) 3 2 ∧
      BilledAt (fun _ _ => tariff (fun _ => 1)) σ (code w) 3 ∧
      ¬ Supply σ (code w) 3 2 4 := by
  obtain ⟨w,e,c,f,t,z,_,_,r,_⟩ := positive
  have s := relative (s:=w) (by rw [e];rfl)
  have l : (code w).n = 7 := by rw [code_n,len,e];rfl
  obtain ⟨i,_⟩ := source3 c
  have a : OpenAt (code w) 5 5 := by
    intro x m h v u _
    have p : x = 5 := le_antisymm u (v.elim Eq.le fun y => y.left.le)
    subst x;rw [c,Cert.bit];decide +kernel
  refine ⟨w,e,f,r,a,fun σ => ?_⟩
  have o := code_order w
  have k := retained_full s o c l f (Relative.cost σ (code w))
  have b := real_route s o c l f r.1 σ
  obtain ⟨rank,bill⟩ := effective s o i rfl f (.inr z) t.bit public_lt r.1 (miss c) k a b
    (h:=Cert.single 5 0) (by decide +kernel) (by rw [c,Cert.bit];decide +kernel)
  refine ⟨k,b,rank,bill,fun h => clash ⟨publicRow,by rw [c,Cert.bit];decide +kernel⟩
    (public_end s o r.1 ?_) h f.over⟩
  rw [c,Cert.bit];decide +kernel
end
end R5ZFrontRetreat
