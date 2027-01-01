import R5ZFrontRetreatRows

/-! Physical attachments at a common entry. A selected row need not itself
    be a moved row. It may round up to one, with the same moved payer. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d x m : ℕ} {L : List Row} {σ : Atlas}

/-- An available row in the actual old table. -/
def available (A : Table) (q d x : ℕ) (a : Row) :=
  Loc A a.2 a.1 ∧ ∃ b ∈ FeeStar.rows A x, a.2 = push q d b.2 ∧ Round (push q d) a.1 b.1

theorem available_iff (y : A.Same B (x+d)) (c : CopyAt A B q d x) (a : Row) :
    available A q d x a ↔ a ∈ FeeStar.rows B (x+d) := by
  rw [available,mem_rows,c.extra]
  constructor
  · rintro ⟨l,b,w,e,t⟩
    have k := Table.lt (mem_rows.mp w).1
    have u : a.2 < x+d := by rw [e];unfold push;split <;> omega
    exact ⟨_,_,mem_rows.mp w,e,(y.loc u).mp l,t⟩
  rintro ⟨i,h,k,e,w,t⟩
  have u := Table.lt k.1
  have v : a.2 < x+d := by rw [e];unfold push;split <;> omega
  exact ⟨(y.loc v).mpr w,(h,i),mem_rows.mpr k,e,t⟩

theorem attached (y : A.Same B (x+d)) (c : CopyAt A B q d x)
    (o : L.Pairwise Asc) (v : ∀ a ∈ L, available A q d x a) :
    L.Sublist (FeeStar.rows B (x+d)) := by
  classical
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have eq : L = (FeeStar.rows B (x+d)).filter (fun a => decide (a ∈ L)) := by
    apply o.eq_of_mem_iff ((rows_asc _ _).filter _)
    intro a;rw [List.mem_filter,decide_eq_true_eq,←available_iff y c]
    exact ⟨fun k => ⟨v _ k,k⟩,And.right⟩
  exact eq.symm ▸ (List.filter_sublist (p:=fun a => decide (a ∈ L)) (l:=FeeStar.rows B (x+d)))

/-- Reprice through the old actual table, including at a virtual last column. -/
theorem gross_rows (M : Sheet Invoice) (e : B.Same A x) {ok : Addr → Prop} {X : List ℕ}
    (t : Trace (col B x) x ok X) (o : L.Pairwise Asc)
    (p : ∀ a : Row, a ∈ L ↔ ok a.1 ∧ Pays (col B x) a.1 a.2) :
    Physical.gross A (M.nominal A x) ok X = reduce (markedRows M A x L) := by
  induction t generalizing L with
  | nil h =>
    have v : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun a y => by
      obtain ⟨l,z⟩ := (p a).mp y;exact h (Table.lt z.1) l z.1)
    subst L;rfl
  | @cons ok i h X a _ ih =>
    cases L with
    | nil => exact (List.not_mem_nil ((p (h,i)).mpr ⟨a.allow,(a.first (B.fits _) le_rfl).1⟩)).elim
    | cons b L =>
      obtain ⟨rfl,y⟩ := row_head a o p
      rw [gross_cons (e.fits le_rfl (B.fits x)) a,ih (List.pairwise_cons.mp o).2 y];rfl

theorem pointwise {α : Type} [LinearOrder α] {V W : List α} (u : List.Forall₂ (· ≤ ·) V W) : V ≤ W := by
  induction u with
  | nil => exact le_rfl
  | cons h _ ih => exact consLe.mpr (h.lt_or_eq.imp_right fun e => ⟨e,ih⟩)

local notation "actualBook" => fees σ A

/-- The initial rows can be paid one by one before any reduction. The final
    reply can continue on a separate list of slots, including an earlier payer. -/
def Instalments (σ : Atlas) (A : Table) (x : ℕ) (L : List Row) :=
  ∃ i h P T, LastPaid A x i h ∧ L = P ++ T ∧
    List.Forall₂ (· ≤ ·) (frontSlots (fees σ A).toSheet A x h)
      (markedRows (fees σ A).toSheet A x P) ∧
    List.Forall₂ (· ≤ ·) ((fees σ A).final A x i h)
      (reduce (markedRows (fees σ A).toSheet A x T))

theorem payOne {α : Type} [LinearOrder α] {a b : α} (h : a ≤ b) {W : List α} (z : OY.Desc W) :
    credit [a] W ≤ credit [b] W := by
  cases W with
  | nil => exact consLe.mpr (h.lt_or_eq.imp_right fun e => ⟨e,le_rfl⟩)
  | cons c W =>
    by_cases t : b < c
    · rw [credit,if_pos (h.trans_lt t),credit,if_pos t]
    have e : credit [b] (c::W) = b::c::W := by rw [credit,if_neg t,nil_credit]
    by_cases k : a < c
    · rw [credit,if_pos k];exact suffix_le (credit_suffix _ _) (credit_desc (by simp [OY.Desc]) z)
    rw [e,credit,if_neg k,nil_credit]
    exact consLe.mpr (h.lt_or_eq.imp_right fun v => ⟨v,le_rfl⟩)

theorem payList {α : Type} [LinearOrder α] {P Q U V : List α} (p : List.Forall₂ (· ≤ ·) P Q)
    (h : U ≤ V) (s : OY.Desc V) : credit (reduce P) U ≤ credit (reduce Q) V := by
  induction p with
  | nil => exact h
  | cons l _ ih =>
    rw [reduce,reduce,credit_assoc (by simp [OY.Desc]),credit_assoc (by simp [OY.Desc])]
    exact ((credit_strict _).monotone ih).trans (payOne l (credit_desc (reduce_desc _) s))

theorem paidList (h : Instalments σ A x L) : total actualBook A x ≤
    reduce (markedRows (actualBook).toSheet A x L) := by
  obtain ⟨i,h,P,T,k,rfl,b,e⟩ := h
  rw [all_pay _ k,markedRows,List.map_append,reduce_split]
  exact payList b (pointwise e) (reduce_desc _)

def Supply (σ : Atlas) (A : Table) (q d x : ℕ) : Prop :=
  ∃ L, L.Pairwise Asc ∧ (∀ a ∈ L, available A q d x a) ∧
    (Instalments σ A (x+d) L ∨ List.Forall₂ (· ≤ ·) (total (fees σ A) A (x+d))
      (reduce (markedRows (fees σ A).toSheet A (x+d) L)))

/-- Only the last charge may be discounted or handed to another payer. -/
def EndPrice (σ : Atlas) (A : Table) (x : ℕ) := ∀ ⦃i h⦄, LastPaid A x i h →
  Starts i ((fees σ A).final A x i h) ∧
    (fees σ A).final A x i h ≤ [mark i ((fees σ A).nominal A x i h)]

theorem public_end (s : Anchors A) (o : A.Ordered) (ord : TreeOrder A) (a : A publicRow 2 x) :
    EndPrice σ A x := by
  have ec := (closed_iff o).mpr ord
  have rt := regular s o ec
  have y := twin_siblings o (quote_at_source s o rt σ).accepted (Boundary.twins s o rt ec σ)
  have same : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i t => by rw [Relative.cost,if_pos t]
  intro i h p
  rw [Receipts.final,Sheet.nominal]
  rcases Nat.eq_zero_or_pos h.deg with z|z
  · obtain ⟨e,f⟩ := Relative.same_rows s o same a p.paid.1
    rw [if_pos z,if_pos z]
    refine ⟨⟨_,_,rfl⟩,consLe.mpr ?_⟩
    have t := f.trans_le ((Sheet.settle_le y x h).trans_eq e.symm)
    exact t.lt_or_eq.imp (fun u => Prod.Lex.right _ u) (fun u => ⟨congrArg (mark i) u,le_rfl⟩)
  have v := (step_read (empty_ok _ (priceSheet A (Relative.cost σ A))) (compute _ _ _ _ _)).valid p z y
  have k : (actualBook).owed x i h = (priceBook A (Relative.cost σ A)).owed x i h :=
    Relative.equal_owed s o same a p z
  rw [if_neg z.ne',if_neg z.ne',k]
  exact ⟨Advance.due_ne _ ((priceBook A (Relative.cost σ A)).pos _) v _,
    Advance.due_le _ ((priceBook A (Relative.cost σ A)).pos _) v _⟩

theorem priced (u : EndPrice σ A x) {ok : Addr → Prop} {X : List ℕ}
    (t : Trace (col A x) x ok X) (up : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) :
    Pricing A ((actualBook).nominal A x) ok X ((actualBook).paid A x ok X) := by
  induction X generalizing ok with
  | nil => exact .empty
  | cons i X ih =>
    by_cases e : X = []
    · subst X
      obtain ⟨h,b,_,p⟩ := trace_last t up
      rw [Receipts.paid_last _ b];exact .last b (u p).1 (u p).2
    cases t with
    | cons a t =>
      have b := head_pick (A.fits _) a
      rw [Receipts.paid_step _ b e]
      exact .step b (ih t (fun ⦃_ _⦄ k l => ⟨up k.1 l,k.2.trans_le l⟩))

theorem column (y : B.Same A (x+d)) (c : CopyAt A B q d x)
    (u : EndPrice σ A (x+d)) (v : Supply σ A q d x) :
    Dom (col A (x+d)) (col B (x+d)) (x+d) := by
  obtain ⟨L,o,k,z⟩ := v
  have p := priced u (parents_spec _ _) (fun ⦃_ _⦄ _ _ => trivial)
  have h := price_gate (A.fits (x+d)) (y.fits le_rfl (B.fits _)) (parents_spec _ _) (parents_spec _ _) p
  rw [full_screen,full_screen] at h
  apply h.mp
  rw [gross_rows (actualBook).toSheet y (parents_spec _ _) (rows_asc _ _)
    (fun _ => mem_rows.trans (and_iff_right trivial).symm)]
  exact (z.elim paidList pointwise).trans (sub_pay ((attached y.symm c o k).map _))

/-- Every strict failure inside a moved pair lacks such an assignment. -/
theorem clash (b : A.BelowCol q x) (u : EndPrice σ A (x+d)) (v : Supply σ A q d x)
    (h : A.Over q d x) : False := by
  obtain ⟨B,t,e,r⟩ := h.failed
  have l := h.start
  have c : CopyAt A B q d x := by
    refine ⟨b,(below_shift t l (Nat.lt_succ_self _)).mpr b,?_,?_,?_⟩
    · intro g i;rw [←push_right l.le];exact OY.slide_pays t (Nat.lt_succ_self _) l
    · intro g i;rw [←push_right l.le,OY.slide_round_pays t (Nat.lt_succ_self _) l]
      exact exists_congr fun k => exists_congr fun a => and_congr_right fun _ =>
        and_congr_right fun w => by rw [w]
    intro g i;rw [←push_right l.le];exact OY.slide_records t (Nat.lt_succ_self _) l
  exact r.not_ge (column e c u v)

end
end R5ZFrontRetreat
