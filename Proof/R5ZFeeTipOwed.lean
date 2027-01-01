import R5ZFeeTipPaid
/-! 普通末高沿实位置递推时，只有前一根的本名截断能把真后列的名次还原到旧次行链内。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.LocalNames
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {x q d i j r f m : ℕ} {A : Table}
    {H h g l : Addr} {M : Sheet α} {C : Cash α} {D : List (Slot α)} {a : Letter α}
    {use : α → ℕ → Prop} {ok : Addr → Prop} {X : List ℕ}
local notation "R" => book A M C
variable (a0 : LocalNames A M use) (s : Anchors A) (o : A.Ordered) (c : M.Siblings A) (cap : Admissible A M C)
include a0 s o c cap

theorem owed (z : A publicRow 2 r) (p : LastPaid A r m H) (t : 0 < H.deg) :
    AllNames A M use r ((R).owed r m H) := by
  suffices ∀ n, A.n ≤ r+n → AllNames A M use r ((R).owed r m H) from this A.n (by omega)
  intro n
  induction n generalizing r m H with
  | zero => intro l;exact ((Table.bound p.paid.1).not_ge l).elim
  | succ n ih =>
    intro l
    rw [Receipts.owed,Advance.due,project]
    split
    · exact (a0.pure _ _).one _
    next lo =>
      split
      · exact (a0.pure _ _).one _
      next hi =>
        cases e : debit ((R).atRow r H).prior ((R).atRow r H).incoming with
        | nil => intro _ y;contradiction
        | cons a X =>
          rw [Projection.middle]
          split
          next test =>
            obtain ⟨rfl,small⟩ := test
            have read := step_read cap (compute A M C r H)
            have bound := credit_debit (lt_of_not_ge lo).le (read.valid p t c).1
            rw [e] at bound
            intro b y
            rcases List.mem_cons.mp y with rfl|y
            · exact a0.first z p t read c small bound.symm (le_of_not_gt hi)
            cases w : ((R).atRow r H).later with
            | nil => rw [w,cutTail] at y;contradiction
            | cons v D =>
              obtain ⟨g,x,k,f,d⟩ := read_forward p t read c small bound.symm (le_of_not_gt hi) w
              obtain ⟨edge,_⟩ := f.route p k
              have u := s.gap o p.paid.1 t
              have now := s.enter o z edge u
              have past := Table.lt edge
              have h := (s.positive o p.paid.1 t).1
              have fromX : AllNames A M use x (laterCharge R A x (H ≤ ·)) :=
                a0.paid now (trace_exists (A.fits x) (H ≤ ·) x).choose_spec (fun ⦃_ _⦄ a b => a.trans b)
                  (fun ⦃_⦄ a => h.trans_le a) (fun ⦃_ _⦄ p t => ih now p t (by omega)) s o
              have due : AllNames A M use x (v::D) :=
                d.elim (fun h => h ▸ fromX) (fun h => h ▸ fromX.reduced)
              rw [w] at y
              exact a0.cut due edge u.le b y
          exact (a0.pure _ _).one _

theorem later (z : A publicRow 2 x) (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b)
    (v : ∀ ⦃a⦄, ok a → secondRow < a) : AllNames A M use x (laterCharge R A x ok) :=
  a0.paid z (trace_exists (A.fits x) ok x).choose_spec u v (fun ⦃_ _⦄ => a0.owed s o c cap z) s o
end
end R5Z.Fee.LocalNames
