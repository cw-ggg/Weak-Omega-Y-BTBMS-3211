import R5ZFeeTipNames
/-! 从原始行与真实的私价发出者推出各非末行、末低位及普通结余首件中的名次来源。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {x q d i j r f m : ℕ} {A : Table}
    {H h g l : Addr} {M : Sheet α} {C : Cash α} {D : List (Slot α)} {a : Letter α}
    {use : α → ℕ → Prop} {ok : Addr → Prop} {X : List ℕ}
local notation "R" => book A M C
namespace LocalNames
variable (a0 : LocalNames A M use) (s : Anchors A) (o : A.Ordered)
include a0

theorem paid (z : A publicRow 2 x) (t : Trace (col A x) x ok X)
    (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (v : ∀ ⦃a⦄, ok a → secondRow < a)
    (k : ∀ ⦃m H⦄, LastPaid A x m H → 0 < H.deg → AllNames A M use x ((R).owed x m H))
    (s : Anchors A) (o : A.Ordered) : AllNames A M use x ((R).paid A x ok X) := by
  induction X generalizing ok with
  | nil => intro _ y;contradiction
  | cons i X ih =>
    by_cases y : X = []
    · subst X
      obtain ⟨h,p,y,a⟩ := trace_last t u
      rw [Receipts.paid_last _ p,Receipts.final]
      split
      · exact (a0.settled (s.supplied o z (Table.root a.paid.1) (v y)).2).one _
      next b => exact k a (Nat.pos_of_ne_zero b)
    cases t with
    | cons a t =>
      rw [Receipts.paid_step _ (head_pick (A.fits _) a) y]
      exact ((a0.nominal (i:=i) (s.supplied o z (Table.root a.bit) (v a.allow)).2).one _).add
        (ih t (fun ⦃_ _⦄ t y => ⟨u t.1 y,t.2.trans_le y⟩) (fun ⦃_⦄ y => v y.1))

theorem first (z : A publicRow 2 r) (p : LastPaid A r m H) (t : 0 < H.deg)
    (v : Reading R A r H) (c : M.Siblings A) (small : ¬ hit (M.name r) a)
    (y : ((R).atRow r H).incoming = credit ((R).atRow r H).prior [a])
    (u : ((R).atRow r H).incoming ≤ credit ((R).atRow r H).prior [pureFee H.deg]) :
    LetterNames A M use r a := by
  have lt : ((R).atRow r H).prior < ((R).atRow r H).incoming := by rw [y];exact credit_pos _ _
  obtain ⟨g,_,b,_,_⟩ := v.child.resolve_left (fun k => lt.not_ge (v.below p c k.1))
  have upper := le_of_not_gt (fun e => u.not_gt (v.above p t e b.bit))
  have band : Band A H r g := by
    rcases upper.lt_or_eq with e|e
    · exact Band.mid b (le_of_not_gt fun w => lt.not_ge (v.below p c (fun ⦃_⦄ q => (b.high q).trans_lt w))) e
    subst g;exact .top b
  have reg := v.register p t c
  have pure (n : ℕ) (k : ((R).atRow r H).incoming = credit ((R).atRow r H).prior [pureFee n]) :
      LetterNames A M use r a := by
    rw [List.singleton_inj.mp ((credit_strict _).injective (y.symm.trans k))];exact a0.pure _ _
  by_cases h : Continued A (r+1) g
  · have l := upper.lt_of_ne (fun e => by subst g;exact end_not (top_end p b) h)
    obtain ⟨X,q⟩ := trace_exists (A.fits (r+1)) (H ≤ ·) (r+1)
    have n : X ≠ [] := fun e => end_not (no_out p b band.reach l (e ▸ q)) h
    exact pure _ (reg.turn band l q n).1
  have pay : LastPaid A (r+1) r g := ⟨direct_paid b.bit,
    fun ⦃_ _⦄ v => le_of_not_gt fun e => h ⟨_,_,e,v⟩⟩
  rcases Nat.eq_zero_or_pos g.deg with w|w
  · exact pure _ (reg.zero band pay w).1
  by_cases plus : M.plus (r+1)
  · obtain ⟨left,right,_⟩ := reg.sat band pay w plus
    rcases right.eq_or_lt with e|e
    · exact pure _ e
    rw [y] at left e
    have l : lowFee (g.deg-1) (M.name r) ≤ a := (consLe.mp ((credit_strict _).le_iff_le.mp left)).elim
      le_of_lt (fun v => v.1.le)
    have h : a < pureFee g.deg := (List.cons_lt_cons_iff.mp ((credit_strict _).lt_iff_lt.mp e)).resolve_right
      (fun z => List.not_lt_nil _ z.2)
    have k : (ofLex a).1 < g.deg := (Prod.Lex.lt_iff.mp h).resolve_right (fun z => z.2.not_ge bot_le)
    exact (small ((Prod.Lex.le_iff.mp l).resolve_left (by change ¬ g.deg-1 < (ofLex a).1;omega)).2).elim
  have c := reg.part band pay w plus
  rw [band.issued R p pay w plus] at c
  have eq := List.singleton_inj.mp ((credit_strict _).injective (y.symm.trans c))
  rw [eq] at small ⊢
  intro i v
  obtain ⟨v,e⟩ := a0.privateTip ⟨(band.source p pay w).2.1,pay,w⟩ (.inr z) plus v
  exact ⟨v.resolve_left (fun u => by subst i;exact small e),e⟩
end LocalNames
end
end R5Z.Fee
