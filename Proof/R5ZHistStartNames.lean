import R5ZHistStartFlat
/-! 同胞退出后，余段任一深度的付款都不能重新指向退出的名字。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

/-- 逐槽查父号的空隙，不预给退号原像。 -/
def Clear (x z : ℕ) (R : Stack) := ∀ B c H, Place z (forest R) B c H →
    ∀ q F, (q,F) ∈ c → q ≤ x ∨ z ≤ q

def Borders (x : ℕ) (D : Forest) := ∀ P c T, D.cols = P ++ c::T →
    ∀ p, paysFirst c p → p ≤ x → Clear x (x+1+P.length) (c::T)

theorem map_fixed {f : ℕ → ℕ} (h : ∀ B c G, Place z F B c G → ∀ p H, (p,H) ∈ c → f p = p) :
    Tree.map f F = F := by
  induction t : sizeOf F using Nat.strongRecOn generalizing z F with
  | ind n ih =>
    cases F with
    | node R =>
      rw [Tree.map,mapCols_eq_map_D7]
      congr 1
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro a m
      obtain ⟨P,T,rfl⟩ := List.mem_iff_append.mp m
      rw [mapCol_eq_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      rintro ⟨p,H⟩ u
      have lt : sizeOf H < n := by
        have v := List.sizeOf_lt_of_mem (show a ∈ P ++ a::T by simp)
        have k := List.sizeOf_lt_of_mem u
        rw [Tree.node.sizeOf_spec] at t;rw [Prod.mk.sizeOf_spec] at k;omega
      exact Prod.ext (h _ _ _ (here _ _ _ _) _ _ u) (ih _ lt (z := z+P.length+1) (F := H)
        (fun _ _ _ v => h _ _ _ (inside T u v)) rfl)

theorem Clear.image (h : Clear x (x+1+P.length) R) : ∃ W, shift (x+1) P.length W = forest R := by
  let f (q : ℕ) := if q ≤ x then q else q-P.length
  refine ⟨Tree.map f (forest R),?_⟩
  rw [shift,treeMap_map]
  apply map_fixed (z := x+1+P.length)
  intro B c H v q F m
  have a := h _ _ _ v _ _ m
  simp only [Function.comp_apply,f,shiftVal];split_ifs <;> omega

theorem Borders.replace (h : Borders x D) (form : Formed D) (lay : D.cols = P ++ R)
    (low : ∀ c T, R = c::T → ∀ p, paysFirst c p → p ≤ x) : replaceable x D P := by
  cases R with
  | nil => exact ⟨Tree.empty,lay⟩
  | cons c T =>
    cases c with
    | nil =>
      cases form with
      | @node X nz _ => change X = _ at lay;exact (nz [] (by rw [lay];simp) rfl).elim
    | cons v c =>
      obtain ⟨W,y⟩ := (h _ _ _ lay v.1 rfl (low _ _ rfl _ rfl)).image
      exact ⟨W,by rw [y];exact lay⟩

end R5Z.HistStart
