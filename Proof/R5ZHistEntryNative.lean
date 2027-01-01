import R5ZHistEntryPath
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

/-- 每个附高只读首列对宿主的首段。 -/
def TopTwo (E : Forest) : Prop := ∀ r S l, StackAt E r S → E.colAt r = some l →
    ∀ p F, (p,F) ∈ l → ∀ a, F.cols.head? = some a → firstBill S.length a ≤ two

theorem innerRows (path : Roads E) (sorted : Ordered E) (st : StackAt E o A) (get : E.colAt o = some b)
    (m : (p,F) ∈ b) : Rows (A.length+1) F := by
  intro B c G v
  obtain ⟨y,u,g⟩ := inner_address st get m v
  have l := u.sound path.1 g (A ++ [b] ++ B).length (by simp)
  have n := sorted y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at l
  simp only [List.length_append,List.length_singleton] at l n
  exact ⟨l,n⟩

theorem siblingsAt (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (st : StackAt E o A)
    (get : E.colAt o = some b) (m : (p,F) ∈ b) : Siblings A.length F := by
  intro B c G v e a head
  have eq : (B ++ [c]).head? = some a := by
    rw [← unpack F] at v
    rcases v.cases' with ⟨R,u,_⟩|⟨R,d,U,q,H,W,u,_,_,rfl⟩
    · rw [u] at head;cases B <;> exact head
    rw [u] at head;cases R <;> exact head
  obtain ⟨y,h,g⟩ := inner_address st get m v
  cases B with
  | nil => obtain rfl := Option.some.inj eq;exact le_rfl
  | cons d B =>
    obtain rfl := Option.some.inj eq
    obtain ⟨r,z,f,n⟩ := native_visible (B := A ++ [b]) h rfl
    rw [List.length_append,List.length_singleton] at n z
    have len : y.num 0 = A.length+1+(d::B).length := by rw [← h.len,List.length_append,List.length_append,List.length_singleton]
    rw [← same_native g len,parent_row] at e
    obtain ⟨T,rfl⟩ := first_of head
    have pos := here (A.length+1) [] d T
    obtain ⟨x,u,l⟩ := withinAt path st get m _ _ _ pos
    have k := first_lt (innerRows path sorted st get m _ _ _ pos).1 ((first_parent _).mp u)
    obtain rfl : x=A.length := by rw [List.length_nil] at k;omega
    rw [← same_native g len,← same_native f n]
    exact sib _ _ _ e (by rw [n];exact z) (by rw [← parent_row,same_native f n];exact u)

theorem heightAt (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (first : TopTwo E)
    (route : PathB E) : Height E := by
  intro o A b st get p F m
  refine ⟨route.switch path st get m,?_⟩
  intro B c H v e
  cases h : F.cols.head? with
  | none =>
    have z : F = Tree.empty := cols_inj (List.head?_eq_none_iff.mp h)
    exact (empty_no_place (z ▸ v)).elim
  | some a =>
    exact (leading (innerRows path sorted st get m) (siblingsAt path sorted sib st get m) h _ _ _ v e).trans
      (first _ _ _ st get _ _ m a h)

theorem fromConditions (path : Roads E) (sib : SameFather E) (route : PathB E)
    (first : TopTwo E) (ends : Ends E) (st : StackAt E o A) (get : E.colAt o = some b)
    (pub : Public (A ++ [b]) A.length) (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    InitialAt A b (Phys.body E o) ∧ ∃ L, execute A b (Phys.body E o) = some L ∧ Finished A b (Phys.body E o) L := by
  have sorted : Ordered E := sorted_row path.2.2.1
  have init := R5Z.HistEntry.physical path sorted sib (route.after path sorted) st get pub ends
    (heightAt path sorted sib first route) surface
  exact ⟨init,init.total⟩
end R5Z.HistEntry
