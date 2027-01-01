import R5ZFeePrivate
/-! §7.1 同胞原价。只有两份实付入列完全相同且原列是未饱和主点时才查私段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {l g h : Addr}
  {m i k f u : ℕ} {M : Sheet α}

theorem prior_bit (o : A.Ordered) (p : Direct A m f) (t : f < u) (y : A g m u) : A g m f := by
  by_contra z
  obtain ⟨j,b,s,_,w,_⟩ := o t p.1.left y z
  exact s.not_ge (p.2 ⟨b,w⟩)

theorem prior_issue (o : A.Ordered) (p : Direct A l.q f) (t : f < u) (y : Issued A u l g) :
    Issued A f l g := ⟨⟨prior_bit o p t y.1.1,fun ⦃_⦄ e => p.2 ⟨_,e⟩⟩,y.2⟩

theorem prior_main (o : A.Ordered) (p : Direct A l.q f) (t : f < u)
    (y : main A u l = some g) : ∃ h, main A f l = some h ∧ g ≤ h := by
  have v := prior_issue o p t (main_some.mp y).1
  obtain ⟨h,b,a⟩ := issued_max ⟨_,v⟩
  exact ⟨h,main_some.mpr ⟨b,a⟩,a g v⟩

theorem issued_shape (v : Issued A f l g) : ∃ H, l = H.tip l.q 0 ∧
    (g = H ∨ g = H.tip l.q g.deg) := by
  have y := v.2.2
  by_cases e : g.q < l.q
  · rw [low.eq_def,if_pos e] at y
    exact ⟨_,y.symm,.inl rfl⟩
  have r := le_antisymm (Table.le v.1.1) (le_of_not_gt e)
  cases g with
  | sky => exact (Table.pos v.1.1 rfl).elim
  | tip H m n =>
    rw [low.eq_def,if_neg e] at y
    change m = l.q at r
    subst m
    exact ⟨_,y.symm,.inr rfl⟩

theorem issued_rise (v : Issued A f l h) (w : Issued A u l g) (y : g < h) :
    g.deg < h.deg := by
  obtain ⟨H,a,b⟩ := issued_shape v
  obtain ⟨G,c,e⟩ := issued_shape w
  obtain rfl := (Addr.tip.inj (a.symm.trans c)).1
  have z := e.resolve_left fun t => y.not_ge (b.elim
    (fun r => (r.trans t.symm).le) (fun r => r.trans_le (Addr.tip_lt _ _ _ |>.le.trans_eq t.symm)))
  have q := Table.valid w.1.1
  rw [z] at q
  rcases b with rfl|b
  · exact (Addr.permits_iff (Table.pos v.1.1)).mp q.2.2
  by_contra! n
  exact y.not_ge (b.trans_le ((n.eq_or_lt.elim (fun t => (congrArg (Addr.tip _ _) t).le)
    (fun t => (Addr.tip_right _ _ t).le)).trans_eq z.symm))

/-- 旧列末行与新列在同一底父付同一要求时，原生反列序迫使整列相等。 -/
theorem direct_equal (o : A.Ordered) (p : Direct A m f) (r : Direct A m u) (t : f < u)
    (b : LastPaid A f m h) (z : A h m u) : col A f = col A u := by
  have go : ∀ ⦃g i⦄, A g i f → A g i u := by
    intro g i a
    rcases (p.2 ⟨_,a⟩).eq_or_lt with rfl|k
    · exact Table.lower z (Table.loc a) (b.high a)
    exact (Table.branch z k (b.high a)).mpr ((Table.branch b.paid.1 k (b.high a)).mp a)
  apply column_eq
  intro g i
  refine ⟨fun a => go a,fun a => ?_⟩
  by_contra bad
  obtain ⟨j,w,_,_,c,d⟩ := o t ((r.2 ⟨_,a⟩).trans_lt p.1.left) a bad
  exact d (go c)

/-- 仅查两列完全相等的末主点。前者已满或两列不同都不需要私段材料。 -/
def Twins (M : Sheet α) (A : Table) := ∀ ⦃m f u h⦄, Direct A m f → Direct A m u → f < u →
  col A f = col A u → LastPaid A f m h → 0 < h.deg → ¬ M.plus f →
    (M.plus u → M.name m ≤ M.packet f) ∧ (¬ M.plus u → M.packet u ≤ M.packet f)

theorem Sheet.limit (a : M.Accepted A) (p : Direct A l.q f) (b : main A f l = some h) :
    (ofLex (M.issue A f l)).2 ≤ M.name l.q := by
  rw [Sheet.issue,b]
  simp only
  split
  · exact le_rfl
  next n => exact a p b (fun v => n (.inl v)) (fun v => n (.inr v))

theorem twin_siblings (o : A.Ordered) (a : M.Accepted A) (c : Twins M A) : M.Siblings A := by
  intro l f u p r t
  cases y : main A u l with
  | none => rw [Sheet.issue,y];exact pure_min _
  | some g =>
    obtain ⟨h,v,l'⟩ := prior_main o p t y
    have w := (main_some.mp y).1
    have b := (main_some.mp v).1
    have z := Sheet.limit a r y
    rw [Sheet.issue,y] at z
    rw [Sheet.issue,y,Sheet.issue,v]
    simp only at z ⊢
    apply Prod.Lex.le_iff.mpr
    rcases l'.eq_or_lt with rfl|x
    · right;refine ⟨rfl,?_⟩
      by_cases s : Continued A f g ∨ M.plus f
      · rw [if_pos s];exact z
      obtain ⟨no,bare⟩ := not_or.mp s
      have endF : LastPaid A f l.q g := ⟨b.1,fun ⦃i k⦄ e => le_of_not_gt fun d => no ⟨i,k,d,e⟩⟩
      have eq := direct_equal o p r t endF w.1.1
      have nu : ¬ Continued A u g := by
        rintro ⟨i,k,d,e⟩
        exact no ⟨i,k,d,(show col A f k i from eq ▸ (show col A u k i from e))⟩
      have k := c p r t eq endF b.2.1 bare
      rw [if_neg s]
      split
      next e => exact k.1 (e.resolve_left nu)
      next e => exact k.2 (fun t => e (.inr t))
    have d := issued_rise b w x
    have e := w.2.1
    exact .inl (show g.deg - 1 < h.deg - 1 by omega)
end
end R5Z.Fee
