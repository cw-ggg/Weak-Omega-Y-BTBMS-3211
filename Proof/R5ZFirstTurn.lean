import R5ZFirstBand
/-! 真正转往早父或尚未越出自由组时的同次比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {H g : Addr} {q r z i j t d f m : ℕ}

def SameDemand (A B : Table) (r f : ℕ) := ∀ g, A g r f ↔ B g r f

theorem freeze_both (c : Ceiling A q r H) (p : Same B A f) (v : r < f)
    (e : A g r f) (l : H.tip r 0 ≤ g) (b : SameDemand A B r f) (u : q ≤ i) (z : i < r) :
    SameDemand B A i f := by
  have y : B g r f := (b _).mp e
  have k : Ceiling B q r H := fun ⦃_ _⦄ t w => c t ((p v).mp w)
  exact fun h => (k.freeze y l u z _).trans ((p v).trans (c.freeze e l u z h).symm)

theorem Early.dom {U V : Column} {x : ℕ} (d : Dom U V x)
    (s : ∀ i, q ≤ i → i < x → ∀ h, U h i ↔ V h i) (l : q ≤ x) : Dom U V q := by
  intro i h t y n
  obtain ⟨k,g,w,z,b,r⟩ := d (t.trans_le l) y n
  exact ⟨k,g,w,lt_of_not_ge (fun e => r ((s k e z g).mpr b)),b,r⟩

namespace Forecast
variable (w : Forecast A B q d j)
include w

theorem turn (u : q ≤ r) (t : r < j) (b : OY.Pays (col A r) H m)
    (l : m < q) (a : Ceiling A q (q+d) H) (e : A g r (r+1)) (k : H.tip r 0 ≤ g)
    (fee : SameDemand A B (r+d) (r+1+d)) :
    ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d) := by
  intro i v y
  rcases lt_or_eq_of_le (by omega : i ≤ r+d) with h|h
  · have f := ceiling_of_paid (w.early_paid t u b l a) l
    have c := Addr.strict (pushMono q d) |>.monotone k
    rw [Addr.map_tip,early_map b.1 l,push_right u] at c
    exact freeze_both f (w.pre.restrict (by omega)) (by omega) (w.next t u e) c fee v h
  subst i;exact fun h => (fee h).symm

theorem early_dom (u : q ≤ r) (t : r < j)
    (frozen : ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d)) :
    Dom (col A (r+1)) (col A (r+1+d)) q := by
  have upper := Early.dom (q:=q) (w.through (by omega : r+1 ≤ j)) frozen (by omega)
  have y : Agree (col B (r+1+d)) (col A (r+1)) q :=
    fun ⦃_ _⦄ l => w.matchAll.late (by omega) (by omega) l
  exact y.symm.dom.trans upper

theorem early_equal (u : q ≤ r) (t : r < j)
    (frozen : ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d))
    (eq : Agree (col A (r+1)) (col A (r+1+d)) q) : r+1 < j := by
  by_contra! z
  have e : r+1 = j := by omega
  subst j
  apply w.strict.2
  intro h i l
  rcases lt_or_ge i q with v|v
  · exact (w.matchAll.late (Nat.lt_succ_self _) (by omega) v).trans (eq v)
  exact frozen i v l h

/-- 低于共同末高的每一早格已经固定。比较首差时只能遇到不低于 H 的新增要求。 -/
theorem below_fixed {h : Addr} (u : q ≤ r) (t : r < j) (e : A g r (r+1)) (k : H.tip r 0 ≤ g)
    (l : i < q) (v : A h i (r+1+d)) (x : h < H) : A h i (r+1) := by
  have p := Table.loc v
  have z := p.root
  have b : h.size ≤ r := by rw [Addr.size_eq (Table.pos v)];omega
  have le := (Addr.lt_tip p.valid b x 0).le.trans k
  have a := w.next t u e
  have c := (Table.branch a (by omega : i < r+d) (le.trans (raised g q d))).mp v
  exact (Table.branch e (l.trans_le u) le).mpr ((w.early_eq t u l).mp c)

theorem carry_early (u : q ≤ r) (t : r < j)
    (frozen : ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d))
    (p : A g r (r+1)) (k : H.tip r 0 ≤ g)
    (e : A H m (r+1)) (l : m < q) :
    ∃ i h, i < q ∧ A h i (r+1+d) ∧ H ≤ h := by
  by_cases y : A H m (r+1+d)
  · exact ⟨_,_,l,y,le_rfl⟩
  obtain ⟨i,h,_,a,b,c⟩ := w.early_dom u t frozen l e y
  exact ⟨i,h,a,b,le_of_not_gt (fun x => c (w.below_fixed u t p k a b x))⟩

theorem two_cases (u : q ≤ r) (t : r < j) (e : A g r (r+1)) (k : H.tip r 0 ≤ g)
    (frozen : ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d)) :
    (r+1 < j ∧ Agree (col A (r+1)) (col A (r+1+d)) q) ∨
    (r+1 = j ∧ ∃ i h, i < q ∧ H ≤ h ∧ A h i (r+1+d) ∧ ¬ A h i (r+1) ∧
      ∀ z, i < z → z < q → ∀ g, A g z (r+1) ↔ A g z (r+1+d)) := by
  by_cases y : Agree (col A (r+1)) (col A (r+1+d)) q
  · exact .inl ⟨w.early_equal u t frozen y,y⟩
  have b : Earlier (col A (r+1)) (col A (r+1+d)) q := ⟨w.early_dom u t frozen,y⟩
  obtain ⟨i,h,l,p,a,c⟩ := b.witness
  have z : ¬r+1 < j := fun g => y (fun ⦃_ _⦄ v => (w.early_eq g (by omega) v).symm)
  exact .inr ⟨by omega,i,h,l,le_of_not_gt (fun x => a (w.below_fixed u t e k l p x)),p,a,c⟩

end Forecast
end R5Z.Failure
