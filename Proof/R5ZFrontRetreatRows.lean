import R5ZFrontRetreatExit

/-! Decompose actual above-bare receipts into successive same-payer groups. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
noncomputable section
variable {A : Table} {m x : ℕ} {H : Addr} {σ : Atlas} {L : List Row} {c : ℕ → ℕ}
local notation "realBook" => fees σ A

def highRows (A : Table) (x : ℕ) := (FeeStar.rows A x).filter (overRow secondRow)

def ready (σ : Atlas) (A : Table) (x : ℕ) := ∀ ⦃m H⦄, LastPaid A x m H →
  (H.deg = 0 → (fees σ A).settleLow A x H = (fees σ A).old A x H) ∧
  (0 < H.deg → ∃ h, H < h ∧ A h x (x+1))

theorem last_nominal (k : ready σ A x) (p : LastPaid A x m H) :
    (realBook).final A x m H = [mark m (chargedRow (realBook).toSheet A x H)] := by
  rw [Receipts.final,chargedRow,Sheet.nominal]
  rcases Nat.eq_zero_or_pos H.deg with z|z
  · rw [if_pos z,if_pos z,(k p).1 z]
  obtain ⟨_,h,t⟩ := (k p).2 z
  rw [if_neg z.ne',if_neg z.ne']
  exact Positive.high_due p z (empty_ok _ _) h t

theorem full_rows (k : ready σ A x) {ok : Addr → Prop} {X : List ℕ}
    (t : Trace (col A x) x ok X) (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b)
    (o : L.Pairwise Asc) (p : ∀ a : Row, a ∈ L ↔ ok a.1 ∧ Pays (col A x) a.1 a.2) :
    (realBook).paid A x ok X = reduce (markedRows (realBook).toSheet A x L) := by
  induction t generalizing L with
  | nil e =>
    have v : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun a y => by
      obtain ⟨h,v⟩ := (p a).mp y;exact e (Table.lt v.1) h v.1)
    subst L;rfl
  | @cons ok i h X a z ih =>
    cases L with
    | nil => exact (List.not_mem_nil ((p (h,i)).mpr ⟨a.allow,(a.first (A.fits _) le_rfl).1⟩)).elim
    | cons b L =>
      obtain ⟨rfl,y⟩ := row_head a o p
      have pick0 := head_pick (A.fits _) a
      have ord := (List.pairwise_cons.mp o).2
      by_cases e : X = []
      · subst X
        obtain ⟨g,f,_,v⟩ := trace_last (Trace.cons a z) u
        obtain rfl := Option.some.inj (pick0.symm.trans f)
        have eq := List.map_eq_nil_iff.mp (trace_rows z ord y)
        subst L
        rw [Receipts.paid_last _ pick0,last_nominal k v];rfl
      rw [Receipts.paid_step _ pick0 e,ih (fun ⦃_ _⦄ t v => ⟨u t.1 v,t.2.trans_le v⟩) ord y]
      rfl

theorem read_rows (s : Anchors A) (o : A.Ordered) (a : A publicRow 2 x) (k : ready σ A x) :
    published realBook A (priceStop A) secondRow x = reduce (markedRows (realBook).toSheet A x (highRows A x)) := by
  have eq : published realBook A (priceStop A) secondRow x = aboveBare realBook A x := by
    cases e : principal A x with
    | none => rw [published,e];rfl
    | some p =>
      obtain ⟨m,h⟩ := p
      have y := principal_iff.mp e
      obtain ⟨g,l,v⟩ := (k y.last).2 y.positive
      exact StrongChild.ordinary (R:=realBook) (price_child A) s o (.inr a)
        (s.supplied o (s.enter o a v ((s.positive o y.last.paid.1 y.positive).1.trans l)) v
          ((s.positive o y.last.paid.1 y.positive).1.trans l)).1 _
  rw [eq]
  apply full_rows k (trace_exists (A.fits x) (secondRow < ·) x).choose_spec
    (fun ⦃_ _⦄ h l => h.trans_le l) ((rows_asc _ _).filter _)
  intro a;rw [List.mem_filter,overRow,decide_eq_true_eq,mem_rows,and_comm]

def tariff (c : ℕ → ℕ) : Tariff := ⟨c,fun _ => pureFee,fun _ _ _ h => Prod.Lex.left _ _ h⟩

/-- A completed group has its terminal degree written in full. Earlier charges
    of this payer are absorbed. Only a saturated group can repeat the payer. -/
inductive Groups (σ : Atlas) (A : Table) (x : ℕ) (c : ℕ → ℕ) : List Row → Prop where
  | nil : Groups σ A x c []
  | endRow {P X : List Row} {h : Addr} {i : ℕ}
      (count : P.length = h.deg) (limit : h.deg ≤ c (positionOf A i))
      (base : h.deg = 0 → (fees σ A).old A x h = pureFee 0)
      (previous : ∀ a ∈ P, a.2 = i ∧ chargedRow (fees σ A).toSheet A x a.1 < pureFee h.deg)
      (next : ∀ a ∈ X, a.2 < i ∨ a.2 = i ∧ h.deg = c (positionOf A i) ∧
        chargedRow (fees σ A).toSheet A x a.1 ≤ pureFee h.deg)
      (rest : Groups σ A x c X) : Groups σ A x c ((P ++ [(h,i)]) ++ X)

theorem grouped (p : Groups σ A x c L) (named : ∀ a ∈ L, a.2 ∈ pathOf A x) :
    Pack (tariff c) ((L.map Prod.snd).map (positionOf A))
      (rendered A x (reduce (markedRows (realBook).toSheet A x L))) := by
  induction p with
  | nil => exact .nil
  | @endRow P X h i count limit base previous next _ ih =>
    have ni := named (h,i) (by simp)
    have names := fun a y => named a (List.mem_append_right _ y)
    have val : chargedRow (realBook).toSheet A x h = pureFee h.deg := by
      rw [chargedRow,Sheet.nominal];split
      next e => rw [e,base e]
      rfl
    have pay : reduce (markedRows (realBook).toSheet A x (P ++ [(h,i)])) = [mark i (pureFee h.deg)] := by
      rw [markedRows,List.map_append,List.map_singleton,val]
      apply absorbed
      intro a u
      obtain ⟨b,y,rfl⟩ := List.mem_map.mp u
      rw [(previous b y).1]
      exact ⟨_,List.mem_singleton_self _,Prod.Lex.right _ (previous b y).2⟩
    have hold : ∀ a ∈ reduce (markedRows (realBook).toSheet A x X), a ≤ mark i (pureFee h.deg) := by
      intro a y
      obtain ⟨b,t,rfl⟩ := List.mem_map.mp (reduced_mem y)
      rcases next b t with l|⟨v,_,w⟩
      · exact Prod.Lex.le_iff.mpr (.inl l)
      exact Prod.Lex.le_iff.mpr (.inr ⟨v,w⟩)
    have raw : (P ++ [(h,i)]).map Prod.snd = List.replicate (h.deg+1) i := by
      rw [← count,← show (P ++ [(h,i)]).length = P.length+1 by simp]
      have eq : ∀ a ∈ P ++ [(h,i)], a.2 = i := by
        intro a t;rcases List.mem_append.mp t with t|t
        · exact (previous a t).1
        obtain rfl := List.mem_singleton.mp t;rfl
      generalize P ++ [(h,i)] = L at eq ⊢
      induction L with
      | nil => rfl
      | cons a L k => rw [List.map_cons,List.length_cons,List.replicate_succ,eq _ List.mem_cons_self,k (List.forall_mem_cons.mp eq).2]
    rw [List.map_append,raw,List.map_append,List.map_replicate,markedRows,List.map_append,
      reduce_split,←markedRows,←markedRows,pay,credit_single hold]
    have tag0 : rankSlot (pathOf A x).idxOf (mark i (pureFee h.deg) : Coin) =
        mark (positionOf A i) (pureFee h.deg) := by
      simp only [rankSlot,mark,ofLex_toLex,name_index ni];rfl
    rw [rendered,List.map_cons,tag0]
    refine Pack.pay (F:=tariff c) limit (fun u j v => ?_) (ih names)
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp v
    obtain ⟨a,l,rfl⟩ := List.mem_map.mp t
    have k := (next a l).resolve_right (fun y => u.ne y.2.1)
    exact (unrank_strict A x).lt_iff_lt.mp (by rw [unrank_pos (names a l),unrank_pos ni];exact k)

end
end R5ZFrontRetreat
