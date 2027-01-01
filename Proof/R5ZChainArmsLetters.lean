import R5ZChainArmsTypes

/-! 每个活动标记用两枚静态字母作内行计数，价字本身可以任意长。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter)
open R5ZChain.HZY.Cap (label)
variable {h g : Addr} {r t i j a x k : ℕ}

structure Digits where
  val : List Letter
  ne : val ≠ []
  desc : WordPrice.Desc val
  alphabet : ∀ z ∈ val, z = label 0 ∨ z = label 1

abbrev branchAt (r t : ℕ) := (bare r 1).tip t 0

def charge : Addr → Digits → List Letter
  | .tip .sky r 0, _ => [label (r-2)]
  | .tip .sky r (_+1), _ => high (r-2)
  | .tip (.tip _ r _) _ _, w => label (r-2) :: w.val
  | .sky, _ => []

variable {v w : Digits}

theorem Digits.lt (w : Digits) (l : 4 ≤ r) : w.val < [label (r-2)] := by
  have y := w.alphabet
  obtain ⟨a,b,e⟩ := List.exists_cons_of_ne_nil w.ne
  rw [e] at y ⊢
  apply List.cons_lt_cons_iff.mpr;left
  rcases y a (List.mem_cons_self ..) with rfl|rfl <;> exact label_lt.mpr (by omega)

theorem Digits.small (w : Digits) : Small w.val 1 := by
  intro z b;rcases w.alphabet z b with rfl|rfl <;> exact R5ZChain.HZY.Cap.legal (by decide)

theorem Digits.positive (w : Digits) : [] < w.val := by
  obtain ⟨a,b,e⟩ := List.exists_cons_of_ne_nil w.ne;rw [e];exact List.nil_lt_cons _ _

theorem legal_charge (m : Kind h) (l : 4 ≤ i) (d : h.q ≤ i) (w : Digits) :
    charge h w ≠ [] ∧ Small (charge h w) (i-2) ∧ WordPrice.Desc (charge h w) ∧
      ∀ z ∈ charge h w, ⊥ < z := by
  rcases m with rfl|⟨b,_,rfl⟩|⟨b,_,rfl⟩|⟨b,c,p,o,rfl⟩
  · refine ⟨by simp [G,bare,charge],?_,by simp [WordPrice.Desc,G,bare,charge],?_⟩
    · intro z e;rw [List.mem_singleton.mp e];exact R5ZChain.HZY.Cap.legal (by omega)
    intro z e;rw [List.mem_singleton.mp e];exact LetterHeight.bot_lt _ _
  · change b ≤ i at d
    refine ⟨by simp [bare,charge],?_,by simp [WordPrice.Desc,bare,charge],?_⟩
    · intro z e;rw [List.mem_singleton.mp e];exact R5ZChain.HZY.Cap.legal (by omega)
    intro z e;rw [List.mem_singleton.mp e];exact LetterHeight.bot_lt _ _
  · change b ≤ i at d
    change high _ ≠ [] ∧ Small (high (b-2)) _ ∧ WordPrice.Desc (high _) ∧ ∀ z ∈ high _, _
    refine ⟨by simp,?_,by simp [WordPrice.Desc],?_⟩
    · intro z e;simp at e;rw [e];exact R5ZChain.HZY.Cap.legal (by omega)
    intro z e;simp at e;rw [e];exact LetterHeight.bot_lt _ _
  change c ≤ i at d
  refine ⟨List.cons_ne_nil _ _,?_,List.pairwise_cons.mpr ⟨?_,w.desc⟩,?_⟩
  · intro z e;rcases List.mem_cons.mp e with rfl|e
    · exact R5ZChain.HZY.Cap.legal (by omega)
    exact w.small.mono (by omega) _ e
  · intro z e;rcases w.alphabet _ e with rfl|rfl <;> exact (label_lt.mpr (by omega)).le
  intro z e;rcases List.mem_cons.mp e with rfl|e
  · exact LetterHeight.bot_lt _ _
  rcases w.alphabet _ e with rfl|rfl <;> exact LetterHeight.bot_lt _ _
end R5ZChainArms
