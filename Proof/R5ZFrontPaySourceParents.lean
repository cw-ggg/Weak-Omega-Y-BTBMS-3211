import R5ZFrontPaySourceEnd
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

variable {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α} {C : Cash α} {R : Receipts α}
  {D : List (Slot α)} {X : List ℕ} {ok : Addr → Prop}

def EarlierThan (q : ℕ) (D : List (Slot α)) := ∀ t ∈ D, (ofLex t).1 < q

theorem EarlierThan.cut (k : EarlierThan q D) (K : α) : EarlierThan q (cutTail K D) := by
  induction D with
  | nil => exact k
  | cons a D ih =>
    intro t y
    rw [cutTail,List.mem_cons] at y
    rcases y with rfl|y
    · exact k a List.mem_cons_self
    split at y
    · contradiction
    exact ih (fun t y => k t (List.mem_cons_of_mem _ y)) _ y

omit [LinearOrder α] [OrderBot α] in
theorem EarlierThan.one (l : i < q) (a : Letter α) : EarlierThan q [mark i a] := by
  intro t y;obtain rfl := List.mem_singleton.mp y;exact l

theorem paid_before (t : Trace (col A x) x ok X)
    (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (bound : ∀ ⦃i h⦄, ok h → A h i x → i < q)
    (k : ∀ ⦃m H⦄, LastPaid A x m H → 0 < H.deg → EarlierThan (m+1) (R.owed x m H)) :
    EarlierThan q (R.paid A x ok X) := by
  induction X generalizing ok with
  | nil => intro _ y;contradiction
  | cons i X ih =>
    by_cases b : X = []
    · subst X
      obtain ⟨h,p,y,a⟩ := trace_last t u
      rw [Receipts.paid_last _ p,Receipts.final]
      have w := bound y a.paid.1
      split
      · exact EarlierThan.one w _
      next e => exact fun _ z => (k a (Nat.pos_of_ne_zero e) _ z).trans_le w
    cases t with
    | cons a t =>
      rw [Receipts.paid_step _ (head_pick (A.fits _) a) b]
      intro r y
      rcases credit_mem y with y|y
      · exact EarlierThan.one (bound a.allow a.bit) _ _ y
      exact ih t (fun ⦃_ _⦄ y l => ⟨u y.1 l,y.2.trans_le l⟩) (fun ⦃_ _⦄ y => bound y.1) _ y

local notation "B" => book A M C

/-- The actual old payer bounds the name on *every* forwarded coin, even
    if there is no public path and the retained-coin check fails. -/
theorem owed_before (u : M.Siblings A) (cap : Fee.Admissible A M C)
    (p : LastPaid A x m H) (t : 0 < H.deg) : EarlierThan (m+1) ((B).owed x m H) := by
  suffices ∀ n, A.n ≤ x+n → EarlierThan (m+1) ((B).owed x m H) from this A.n (by omega)
  intro n
  induction n generalizing x m H with
  | zero => intro l;exact ((Table.bound p.paid.1).not_ge l).elim
  | succ n ih =>
    intro l
    have one := EarlierThan.one (α:=α) (Nat.lt_succ_self m)
    rw [Receipts.owed,Advance.due,project]
    split
    · exact one _
    next lo =>
      split
      · exact one _
      next hi =>
        cases e : debit ((B).atRow x H).prior ((B).atRow x H).incoming with
        | nil => intro _ y;contradiction
        | cons a X =>
          rw [Projection.middle]
          split
          next test =>
            obtain ⟨rfl,small⟩ := test
            have read := step_read cap (compute A M C x H)
            have bound := credit_debit (lt_of_not_ge lo).le (read.valid p t u).1
            rw [e] at bound
            have rest : EarlierThan (m+1) ((B).atRow x H).later := by
              cases y : ((B).atRow x H).later with
              | nil => intro _ b;contradiction
              | cons b D =>
                obtain ⟨g,j,v,w,c⟩ := read_forward p t read u small bound.symm (le_of_not_gt hi) y
                obtain ⟨edge,z⟩ := w.route p v
                have later : EarlierThan (m+1) (laterCharge B A j (H ≤ ·)) := by
                  have d := Table.lt edge
                  exact paid_before (trace_exists (A.fits j) (H ≤ ·) j).choose_spec
                    (fun ⦃_ _⦄ a b => a.trans b) (fun ⦃_ _⦄ a b => z.high b a)
                    (fun ⦃_ _⦄ p t => ih p t (by omega))
                rcases c with c|c
                · exact c ▸ later
                rw [← c];exact fun _ y => later _ (reduced_mem y)
            intro r y
            rcases List.mem_cons.mp y with rfl|b
            · exact Nat.lt_succ_self _
            exact rest.cut _ _ b
          exact one _

theorem total_before (u : M.Siblings A) (cap : Fee.Admissible A M C) (v : ℕ) :
    EarlierThan v (total B A v) :=
  paid_before (parents_spec A v) (fun ⦃_ _⦄ _ _ => trivial)
    (fun ⦃_ _⦄ _ a => Table.lt a) (fun ⦃_ _⦄ => owed_before u cap)

theorem query_left (u : M.Siblings A) (cap : Fee.Admissible A M C) {a : ℕ → Prop} {W : List (Letter α)}
    (f : (Physical.query (total B A) a W).step x i) : i < x := by
  obtain ⟨c,D,e⟩ := f.2
  have z : tag i c ∈ (Physical.query (total B A) a W).rest x := by rw [e];exact List.mem_cons_self
  exact total_before u cap x _ (scan_mem z)

end R5ZFrontPaySource
