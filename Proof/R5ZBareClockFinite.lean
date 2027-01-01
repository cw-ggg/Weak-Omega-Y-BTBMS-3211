import R5ZBareClockInsert
/-! 不固定首步费用时，无论终点多高，任意有限视野从三列出发都能通过。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZBareClock
open OneY.PairPTO Ordinal
open Ribbon (Rail)
open OmegaY.PTO.Gap hiding dst
open scoped Classical
noncomputable section
attribute [local instance] wo

def Budget (g : domain) (m : ℕ) (b : ℕ → ℕ) (K : ℕ) :=
  {T : Test g m (fun k => k < K) // ∀ ⦃k w D p⦄, T.ok k w D p → w ≤ b k}

theorem valid_first (n : ℕ) : Scores.Valid first 2 n := by
  constructor
  · intro i h
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact (Scores.initial_valid 2 n).layer (show 0 < 2 by decide)
    constructor
    · intros;simp [first]
    · intro x y xy _;simp [first,xy.ne]
    · intro x y xy _;simp [first,xy.ne];omega
    · intro x y z xy yz _;simp [first,xy.ne,yz.ne,(xy.trans yz).ne]
  intro i j _ _ _ _ _ _ _
  obtain rfl : i = 0 := by omega
  rfl

theorem space (K : ℕ) : ∃ v E e, Scores.Prepare 2 3 first v E e ∧ Rail v E ∧ v = K+3 ∧ e 1 + 1 = e 2 := by
  induction K with
  | zero => exact ⟨_,_,_,.refl,fun _ _ _ _ => Nat.succ_pos _,rfl,rfl⟩
  | succ K ih =>
    obtain ⟨v,E,e,d,t,l,z⟩ := ih
    have a := d.strict (show 1 < 2 by decide)
    have b := d.slot (show 2 < 3 by decide)
    have pay : 1+1 ≤ E 0 (e 1) (e 2) := d.ge (i:=0) (show 1 ≤ 2 by decide)
    have s := Scores.Prepare.one a b (by decide : 0 < 2) pay
    have cut : Ribbon.Cut E 2 v (e 1) (e 2) 0 1 := ⟨d.valid (valid_first _),a,b,by decide,pay⟩
    refine ⟨_,_,_,d.trans s,t.copy cut (fun _ => Nat.zero_lt_succ _),by omega,?_⟩
    simp only [Function.comp_apply,Price.old_of_ge le_rfl,Price.old_of_ge a.le]
    omega

def past (K i : ℕ) := (Finset.range K).filter (fun j => checked.full.lt j i)

theorem past_lt {K : ℕ} {i j : domain} (h : i.val < K) (l : lt i j) :
    (past K i.val).card < (past K j.val).card := by
  letI := checked.full.wo
  have le : checked.full.lt i.val j.val := (Declared.within i.property j.property).mpr l
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro a e
    obtain ⟨r,f⟩ := Finset.mem_filter.mp e
    exact Finset.mem_filter.mpr ⟨r,_root_.trans f le⟩
  intro s
  have m := s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,le⟩)
  exact irrefl _ (Finset.mem_filter.mp m).2

theorem finite_test (g : domain) (K : ℕ) : Nonempty (Budget g 3 (fun _ => K+3) K) := by
  obtain ⟨v,E,e,d,t,l,_⟩ := space K
  let q := fun i : ℕ => if i = g.val then e 2 else (past K i).card
  have last : e 2 = v - 1 := d.last (by decide)
  have size (i) : (past K i).card ≤ K :=
    (Finset.card_le_card (Finset.filter_subset _ (Finset.range K))).trans_eq (Finset.card_range _)
  have bound (i) : q i < v := by have := size i;unfold q;split <;> omega
  have old {i : domain} (h : lt i g) : q i.val = (past K i.val).card := by
    have ne : i.val ≠ g.val := fun p => irrefl _ (show lt g g from Subtype.ext p ▸ h)
    exact if_neg ne
  let ok := fun (k w : ℕ) (D : Scores) (p : ℕ → ℕ) =>
    (k = 0 ∧ w = 3 ∧ D = first ∧ p = fun _ => 2) ∨
    (k ≤ K ∧ w = v ∧ D = E ∧ p = q)
  refine ⟨⟨⟨ok,⟨_,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,?_,?_,?_⟩,?_⟩⟩
  case refine_4 =>
    rintro k w D p (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp only <;> omega
  · rintro k w D p (⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩) i _
    · exact Nat.lt_succ_self _
    exact bound _
  · rintro k w D p (⟨rfl,_,_,_⟩|⟨h,rfl,rfl,rfl⟩) i j ik jk ij
    · omega
    have a : q i.val < q j.val := by
      rcases jk with rfl|⟨_,b⟩
      · rw [old ij,show q j.val = e 2 from if_pos rfl];have := size i.val;omega
      rw [old (_root_.trans ij b),old b]
      exact past_lt (ik.trans_le h) ij
    exact ⟨a,t _ _ a.le (bound _)⟩
  rintro k w D p (⟨rfl,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩) a
  · refine ⟨_,_,_,_,d,.inr ⟨a,rfl,rfl,rfl⟩,?_⟩
    rintro i (rfl|⟨b,_⟩)
    · exact if_pos rfl
    omega
  exact ⟨_,_,_,_,.refl,.inr ⟨a,rfl,rfl,rfl⟩,fun _ _ => rfl⟩
end
end R5ZBareClock
