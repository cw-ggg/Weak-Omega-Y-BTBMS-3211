import R5ZPhysBTSupply

/-! 对补链上任意内价、其中任意深度位置与实槽，追溯 (6.8)。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

/-- 只要求来源处相关内价的宿主形状，含递入原件的每层。 -/
def Shaped (w : ℕ) (c : Column) : Prop :=
  ∀ (j q : ℕ) G t k U a H, c[j]? = some (q,G) → View (w+1) G t k U a H →
    (∀ b ∈ U, HostShape w b) ∧ HostShape w a

def Bound (x : ℕ) (A : Forest) (log : List (List Key × Forest))
    (S : Stack) (c : Column) (i : ℕ) (V : Forest) : Prop :=
  V ≤ shift x (S.length-x) (history A log (due (row S.length c) i))

abbrev atCopy (A : Stack) (c : Column) (d : ℕ) (B : Stack) :=
  ((A ++ [c]) ++ added A c d) ++ B

/-- 首遇截口的来源比较仍留作归纳前提。新比较只用同地址、同实槽 i 的来源。 -/
theorem transfer {A B : Stack} {c a r : Column} {i p k n x : ℕ} {F V D : Forest} {t : Trail}
    {log : List (List Key × Forest)} (base : Sound (A ++ [c])) (shape : Shaped A.length c)
    (hx : x ≤ A.length) (early : ∀ e ∈ log, Early x e.1)
    (made : (closeLevel A.length c)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (A.length+(i+1)+1) F t k B r V)
    (old : ∀ (j q : ℕ) G U b H, c[j]? = some (q,G) → View (A.length+1) G t k U b H →
      Exit ((A ++ [c]) ++ U) b n x → Bound x D log ((A ++ [c]) ++ U) b n H)
    (e : Exit (atCopy A c (i+1) B) r n x) : Bound x D log (atCopy A c (i+1) B) r n V := by
  rcases supply made slot v with rfl | ⟨j,q,G,U,b,H,m,u,rfl,rfl,rfl⟩
  · exact empty_le_D3 _
  · obtain ⟨s,h⟩ := shape j q G t k U b H m u
    have L := chain_lift base (List.getElem?_eq_some_iff.mp made).choose s
    exact L.bound hx h early (old j q G U b H m u) e

end R5Z.PhysBT
