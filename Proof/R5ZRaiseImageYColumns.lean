import R5ZRaiseImageYBits
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
variable {s t : Expr} {i j k : ℕ} {g h : Addr}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

theorem branch_bit (v : Input s) (a : copy s h i j) (l : k < i) (b : g ≤ h) :
    copy s g k j ↔ copy s g k i := by
  obtain ⟨z,u,rfl,w⟩ := a
  by_cases y : i = 2
  · subst i
    have e := small v w
    rw [e.2.1] at b
    rw [first v le_rfl]
    constructor
    · rintro ⟨_,x,rfl,p⟩
      rw [idx,if_pos l] at p
      have d : x.map (μ) = x := by rcases early v l p with rfl|rfl <;> rfl
      rw [d] at b ⊢
      rcases lt_or_ge k 1 with r|r
      · exact (branch e.1 r b).mpr ((branch w r b).mp p)
      obtain rfl : k = 1 := by omega
      exact (small v p).1
    intro p
    have d : g.map (μ) = g := by rcases early v l p with rfl|rfl <;> rfl
    refine ⟨l.trans z,g,d.symm,?_⟩
    rw [idx,if_pos l]
    rcases lt_or_ge k 1 with r|r
    · exact (branch w r b).mpr ((branch e.1 r b).mp p)
    obtain rfl : k = 1 := by omega
    exact lower w (loc p) b
  rw [rowIndex,if_neg y] at w
  have d : rowIndex k < ν i := by rw [idx,pull_eq];split_ifs <;> omega
  constructor
  · rintro ⟨_,x,rfl,p⟩
    exact ⟨l,x,rfl,(branch w d ((Addr.strict (pushMono 2 1)).le_iff_le.mp b)).mp p⟩
  rintro ⟨_,x,rfl,p⟩
  exact ⟨l.trans z,x,rfl,(branch w d ((Addr.strict (pushMono 2 1)).le_iff_le.mp b)).mpr p⟩

theorem dominate (l : i < j) : Dom (col (copy s) j) (col (copy s) i) i := by
  intro k h y a b
  obtain ⟨_,g,rfl,u⟩ := a
  have f : ¬(code s) g (rowIndex k) (ν i) := fun h => b (mapped.mpr ⟨y,h⟩)
  have e : ν i < ν j := by
    have z : ν i ≤ ν j := by rw [pull_eq,pull_eq];split_ifs <;> omega
    exact z.lt_of_ne (fun e => f (by rwa [e]))
  obtain ⟨r,v,w,z,c,q⟩ := code_order s e (by rw [idx,pull_eq];split_ifs <;> omega) u f
  refine ⟨μ r,v.map (μ),?_,?_,mapped.mpr ⟨?_,by rwa [idx_back]⟩,?_⟩
  · rw [idx] at w;unfold push;split_ifs at * <;> omega
  · rw [pull_eq] at z;unfold push;split_ifs at * <;> omega
  · rw [pull_eq] at z;unfold push;split_ifs at * <;> omega
  intro h;have p := (mapped.mp h).2;rw [idx_back] at p;exact q p

theorem columns (v : Input s) (j : ℕ) : Scale.Fits (copy s) j (col (copy s) j) := by
  refine ⟨fun ⦃_ _⦄ a => shape v a,fun ⦃_ _ _ _⦄ a b c => branch_bit v a b c,
    fun ⦃_ _ _⦄ a b c => lower_bit v a b c,?_,fun ⦃_ _⦄ a => dominate a.1⟩
  exact (((code s).finite (ν j)).image (Addr.map (μ))).subset (by
    rintro h ⟨i,_,g,rfl,u⟩;exact ⟨g,⟨_,u⟩,rfl⟩)

theorem represent (v : Input s) : ∃ t : Expr, len t = len s + 1 ∧ (code t).bit = copy s := by
  let A : Table := ⟨len s+1,copy s,by
    rintro h i j ⟨_,_,_,b⟩
    have := bound b;rw [code_n,pull_eq] at this;split at this <;> omega,columns v⟩
  have o : Ordered A := fun ⦃_ _⦄ l => dominate l
  obtain ⟨t,e⟩ := o.represent
  exact ⟨t,by rw [←code_n,←e],by rw [←e]⟩
end R5ZRaiseImageY
