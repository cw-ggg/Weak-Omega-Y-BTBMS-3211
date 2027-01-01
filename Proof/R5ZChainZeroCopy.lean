import R5ZChainZeroFlat
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (child rho)
open OneY.Normalization (push)
noncomputable section
local notation "B" => R5Series.board
variable {a x i j n h : ℕ} {v t : GeneratedExpr} {T V : Table}

theorem Flat.peak (f : Flat v a (h+1)) : (B v).Peak (a+1+h) G a :=
  f.after _ (by omega) (by rw [f.size];omega)

theorem Flat.copy (f : Flat v a (h+1)) (n : ℕ) : Flat (child v n) (a+n*(h+1)) h := by
  have p := f.peak
  have w : (B v).n = a+1+h+1 := f.size
  have m : a+1+h-a = h+1 := by omega
  have l := f.pos
  have b := top_four p w l f.four n
  rw [m] at b
  refine ⟨by omega,by rw [R5Series.native _ w p,term_n,border,m];omega,b,?_⟩
  rw [R5Series.native _ w p]
  intro j d k
  have r : Grid.Roll ((B v).take (a+1+h)) (term p n) a (n*(h+1)) := by
    refine ⟨l,by rw [term_n,border,m,take_n,w];omega,?_⟩
    rw [take_n,min_eq_left p.bound.le,← m];exact Segment.slide _ _
  have e : j-n*(h+1) < a+1+h := by rw [term_n,border,m] at k;omega
  have q := f.after _ (by omega : a < j-n*(h+1)) (e.trans p.bound)
  have t := roll_peak r le_rfl (j:=j-n*(h+1)) ⟨take_bit.mpr ⟨e,q.bit⟩,fun v => q.high (take_bit.mp v).2⟩
  rwa [Nat.sub_add_cancel (by omega)] at t

theorem take_word (w : (B v).take i = B t) : v.val.val.take i = t.val.val := by
  have e : OmegaY.Expansion.Dynamics.take v.val i = t.val := by apply code_injective;rw [code_take];exact w
  exact congrArg Subtype.val e

theorem Flat.start (f : Flat v a (h+1)) : (child v 0).val.val.take a = v.val.val.take a := by
  have e : OmegaY.Expansion.Dynamics.take (child v 0).val a = OmegaY.Expansion.Dynamics.take v.val a := by
    apply code_injective;rw [code_take,code_take,← R5Series.board,R5Series.native _ f.size f.peak]
    exact term_cut f.peak 0 (by omega)
  exact congrArg Subtype.val e

theorem Flat.next (f : Flat v a (h+1)) (n : ℕ) :
    (child v (n+1)).val.val.take (a+(n+1)*(h+1)) = (child v n).val.val := by
  apply take_word
  rw [R5Series.native _ f.size f.peak,R5Series.native _ f.size f.peak,
    show a+(n+1)*(h+1) = border (a+1+h) a n by rw [Nat.succ_mul,border,show a+1+h-a=h+1 by omega];omega]
  exact term_head f.peak n

theorem Flat.series (f : Flat v a (h+1)) (n : ℕ) :
    (child v n).val.val = v.val.val.take a ++ (List.replicate (n+1) (4 :: List.replicate h 5)).flatten := by
  induction n with
  | zero =>
    rw [(f.copy 0).word,Nat.zero_mul,Nat.add_zero,f.start,List.replicate_succ,List.replicate_zero,
      List.flatten_cons,List.flatten_nil,List.append_nil]
  | succ n ih => rw [(f.copy (n+1)).word,f.next,ih,List.replicate_succ' (n:=n+1),List.flatten_append,List.append_assoc];simp
end
end R5ZChain.HZY.Zero
