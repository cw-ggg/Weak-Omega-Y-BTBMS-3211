import R5ZFeeNextBill
/-! 首件尚未触名，后续非空时，仅有直接转交和越过未满主点两种真实来源。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x i r m d n : ℕ} {H h g : Addr} {K : Type} [LinearOrder K] [OrderBot K]
  {R : Receipts K} {M : Sheet K} {C : Cash K} {a : Letter K} {b : Slot K} {D : List (Slot K)}

inductive Forward (R : Receipts K) (A : Table) (r : ℕ) (H : Addr) (g : Addr)
    (a : Letter K) (x : ℕ) : Prop where
  | direct (step : x = r+1) (onward : Continued A (r+1) g) (val : a = pureFee g.deg) :
    Forward R A r H g a x
  | low (step : link A r H = some x) (paid : LastPaid A (r+1) r g) (pos : 0 < g.deg)
    (under : Unfilled R r (R.name r)) (val : a = lowFee (g.deg-1) (R.packet (r+1))) :
    Forward R A r H g a x

theorem sat_end (p : 0 < n) (k : ¬ hit (R.name r) a)
    (e : (R.atRow r H).incoming = credit (R.atRow r H).prior [a])
    (l : credit (R.atRow r H).prior [lowFee (n-1) (R.name r)] ≤ (R.atRow r H).incoming)
    (u : (R.atRow r H).incoming ≤ credit (R.atRow r H).prior [pureFee n])
    (done : (R.atRow r H).incoming = credit (R.atRow r H).prior [pureFee n] →
      (R.atRow r H).later = []) : (R.atRow r H).later = [] := by
  rcases u.eq_or_lt with t|t
  · exact done t
  rw [e] at l t
  have v : lowFee (n-1) (R.name r) ≤ a := (consLe.mp ((credit_strict _).le_iff_le.mp l)).elim
    le_of_lt (fun v => v.1.le)
  have w : a < pureFee n := (List.cons_lt_cons_iff.mp ((credit_strict _).lt_iff_lt.mp t)).resolve_right
    (fun z => List.not_lt_nil _ z.2)
  have s : (ofLex a).1 < n := (Prod.Lex.lt_iff.mp w).resolve_right (fun z => z.2.not_ge bot_le)
  exact (k ((Prod.Lex.le_iff.mp v).resolve_left (by change ¬ n-1 < (ofLex a).1;omega)).2).elim

local notation "booked" => book A M C

theorem read_forward (p : LastPaid A r m H) (t : 0 < H.deg)
    (v : Reading booked A r H) (s : M.Siblings A) (k : ¬ hit (M.name r) a)
    (f : ((booked).atRow r H).incoming = credit ((booked).atRow r H).prior [a])
    (u : ((booked).atRow r H).incoming ≤ credit ((booked).atRow r H).prior [pureFee H.deg])
    (y : ((booked).atRow r H).later = b::D) :
    ∃ g x, Band A H r g ∧ Forward booked A r H g a x ∧
      (laterCharge booked A x (H ≤ ·) = b::D ∨ reduce (laterCharge booked A x (H ≤ ·)) = b::D) := by
  have l : ((booked).atRow r H).prior < ((booked).atRow r H).incoming := by rw [f];exact credit_pos _ _
  obtain ⟨g,P,w,r0,h0⟩ := v.child.resolve_left (fun z => l.not_ge (v.below p s z.1))
  have w' : g ≤ H := le_of_not_gt (fun v' => u.not_gt (v.above p t v' w.bit))
  have band : Band A H r g := by
    rcases w'.lt_or_eq with e|e
    · apply Band.mid w _ e
      exact le_of_not_gt fun z => l.not_ge (v.below p s (fun ⦃_⦄ q => (w.high q).trans_lt z))
    subst g;exact .top w
  have R' := v.register p t s
  by_cases q : Continued A (r+1) g
  · have z := w'.lt_of_ne (fun e => by subst g;exact end_not (top_end p w) q)
    obtain ⟨X,e⟩ := trace_exists (A.fits (r+1)) (H ≤ ·) (r+1)
    have n : X ≠ [] := fun k => end_not (no_out p w band.reach z (k ▸ e)) q
    obtain ⟨b0,b1⟩ := R'.turn band z e n
    have a0 := List.singleton_inj.mp ((credit_strict _).injective (f.symm.trans b0))
    exact ⟨_,_,band,.direct rfl q a0,.inl ((later_charge _ e).trans (b1.symm.trans y))⟩
  have paid : LastPaid A (r+1) r g := ⟨direct_paid w.bit,
    fun ⦃_ _⦄ v => le_of_not_gt fun t => q ⟨_,_,t,v⟩⟩
  rcases Nat.eq_zero_or_pos g.deg with z|z
  · have l := (R'.zero band paid z).2
    rw [y] at l;contradiction
  by_cases plus : M.plus (r+1)
  · obtain ⟨v0,v1,v2⟩ := R'.sat band paid z plus
    have l := sat_end (R:=booked) (H:=H) (r:=r) z k f v0 v1 v2
    rw [y] at l;contradiction
  have g' := R'.part band paid z plus
  rw [band.issued booked p paid z plus] at g'
  have a0 := List.singleton_inj.mp ((credit_strict _).injective (f.symm.trans g'))
  have s' : Unfilled booked r ((booked).name r) := ⟨plus,lt_of_not_ge (by rw [a0] at k;exact k)⟩
  rw [book_back paid z plus,back] at y
  cases step : link A r H with
  | none => rw [step] at y;contradiction
  | some x =>
    rw [step] at y
    exact ⟨_,_,band,.low step paid z s' a0,.inr y⟩
end
end R5Z.Fee
