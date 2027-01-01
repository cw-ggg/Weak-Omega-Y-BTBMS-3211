import R5ZRaiseGridYSeven
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZRaisedY
variable {s t : Expr} {i j r : ℕ} {g : Addr}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

theorem unshift (k : i ≠ 2) : μ (ν i) = i := by rw [pull_eq];unfold push;split_ifs <;> omega

theorem Twin.inv (p : Twin t) (u : (code t) g i j) : (g.map (ν)).map (μ) = g := by
  induction g generalizing i j with
  | sky => rfl
  | tip P q n ih =>
    have k : q ≠ 2 := by
      rintro rfl
      have y := p.cap (root u)
      rcases only_B p.input.strong.toThin (slot_four p.input.strong p.input.first) u (y.trans_lt next_gap) with a|a <;> cases a
    have e : (P.map (ν)).map (μ) = P := by
      rcases (loc u).prefix with rfl|v
      · rfl
      exact ih v
    simp only [Addr.map,e,unshift k]

theorem Twin.dom (p : Twin t) (l : i < j) : Dom (col ((code t).collect (μ)) j) (col ((code t).collect (μ)) i) i := by
  intro r g k u v
  have y := pushMono 2 1
  obtain ⟨a,h,m,n,c,d⟩ := code_order t (y l) (y k) u v
  have f : ∃ b h, μ r < μ b ∧ μ b < μ i ∧ (code t) h (μ b) (μ i) ∧ ¬ (code t) h (μ b) (μ j) := by
    by_cases z : a = 2
    · subst a
      have b : 3 ≤ μ j := by have := y l;omega
      rcases lt_or_ge r 1 with e|e
      · exact ⟨1,h,y e,(by change 1 < μ i;omega),(p.same n).mpr c,fun h => d ((p.same b).mp h)⟩
      obtain rfl : r = 1 := by unfold push at m;split at m <;> omega
      obtain ⟨a,h,m',n',c',d'⟩ := code_order t (y l) n ((p.same b).mp u) (fun z => v ((p.same n).mpr z))
      exact ⟨ν a,h,by rw [unshift m'.ne'];omega,by rw [unshift m'.ne'];exact n',by rw [unshift m'.ne'];exact c',by rw [unshift m'.ne'];exact d'⟩
    exact ⟨ν a,h,by rw [unshift z];exact m,by rw [unshift z];exact n,by rw [unshift z];exact c,by rw [unshift z];exact d⟩
  obtain ⟨b,h,z,q,w,f⟩ := f
  refine ⟨b,h.map (ν),y.lt_iff_lt.mp z,y.lt_iff_lt.mp q,?_,?_⟩
  · unfold col collect;rwa [p.inv w]
  unfold col collect;rwa [p.inv w]

theorem Twin.fits (p : Twin t) (j : ℕ) : Scale.Fits ((code t).collect (μ)) j (col ((code t).collect (μ)) j) := by
  have y := pushMono 2 1
  refine ⟨fun ⦃_ _⦄ h => ⟨(collect_loc y).mpr (loc h),y.lt_iff_lt.mp (lt h)⟩,
    fun ⦃_ _ _ _⦄ h l u => branch h (y l) ((Addr.strict y).monotone u),
    fun ⦃_ _ _⦄ h v l => lower h ((collect_loc y).mp v) ((Addr.strict y).monotone l),
    ?_,fun ⦃_ _⦄ h => p.dom (y.lt_iff_lt.mp (lt h))⟩
  exact (((code t).finite (μ j)).preimage (Addr.strict y).injective.injOn).subset
    (by rintro g ⟨i,u⟩;exact ⟨μ i,u⟩)

def Projection (s t : Expr) := len s+1 = len t ∧ ∀ ⦃h i j⦄,
    ((code s) h i j ↔ (code t) (h.map (μ)) (μ i) (μ j))

theorem Twin.project (p : Twin t) : ∃ s, Projection s t := by
  let A := ofColumns (len t-1) ((code t).collect (μ)) (fun j _ => p.fits j)
  have z {g i j} : A g i j ↔ j < len t-1 ∧ (code t) (g.map (μ)) (μ i) (μ j) := Iff.rfl
  have o : Ordered A := by
    intro i j l r h k u v
    obtain ⟨w,v'⟩ := z.mp u
    obtain ⟨s,g,a,c,y,b⟩ := p.dom l k v' (fun e => v (z.mpr ⟨l.trans w,e⟩))
    exact ⟨s,g,a,c,z.mpr ⟨l.trans w,y⟩,fun x => b (z.mp x).2⟩
  obtain ⟨s,e⟩ := o.represent
  have h := p.input.strong.wide
  refine ⟨s,?_,?_⟩
  · rw [←code_n,←e];change len t-1+1 = _;omega
  intro g i j;rw [←e,z]
  refine and_iff_right_of_imp ?_
  intro a;have := bound a;rw [code_n] at this;unfold push at this;split at this <;> omega
end R5ZRaiseGridY
