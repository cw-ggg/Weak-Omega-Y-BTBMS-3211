import R5ZHistGrowthForward
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- (6.1) 的字面实位版本。第二式在 y=x+1+|P|，没有先撤号或补全。 -/
def Raw (A : Stack) (b : Column) (D : Forest) (s : List Key) :=
  ∀ P R V, Draw A.length b s D P R V →
    (∀ g : Protect.Port, g.x = A.length → g.s = s → Protect.Protected g (A ++ [b]) (forest P) (forest P)) ∧
    ∃ j : Protect.Port, j.x = A.length+1+P.length ∧ j.s = s ∧
      Protect.beta j (forest (top (A.length+1+P.length) s R)) ≤ shift A.length (1+P.length) (forest P)

theorem prefix_fee (l : s < fee n) : s <+: fee n := by
  induction n generalizing s with
  | zero => exact (List.not_lt_nil _ l).elim
  | succ n ih =>
    cases s with
    | nil => exact List.nil_prefix
    | cons a s =>
      rcases List.cons_lt_cons_iff.mp l with h|⟨rfl,t⟩
      · have z : Tree.empty ≤ a := by
          cases a with
          | node c => cases c with
            | nil => exact le_rfl
            | cons => exact le_of_lt (by rfl)
        exact (h.not_ge z).elim
      exact List.cons_prefix_cons.mpr ⟨rfl,ih t⟩

/-- 不预给 P 为空。固定性与首笔实付的前缀关系会排除任何非空保留段。 -/
theorem must_empty (o : Current A b D) (d : Draw A.length b s D P R V) (k : KeyOK A.length s)
    (pref : ∀ a, D.cols.head? = some a → s < firstBill A.length a → s <+: firstBill A.length a)
    (fixed : ∀ g : Protect.Port, g.x = A.length → g.s = s → Protect.Protected g (A ++ [b]) (forest P) (forest P)) :
    P = [] := by
  cases P with
  | nil => rfl
  | cons a P =>
    have e := d.layout
    rw [List.cons_append] at e
    obtain ⟨ear,ord⟩ := row_at (P := []) o.fit.2 e
    have high := d.earlier [] a P rfl
    have lt : s < charge A.length (priceRow (A.length+1) a) := by
      rcases high with ⟨p,y,l⟩|u
      · exact (l.not_ge (Nat.le_of_lt_succ (first_lt ear ((first_parent _).mp y)))).elim
      exact u
    change s < nu (firstBill A.length a) at lt
    rw [nu_of_noninc (first_sorted ord)] at lt
    have r := pref a (by rw [e];rfl) lt
    obtain ⟨g,x,t⟩ := port_exists k
    have stop : Protect.beta g (forest (a::P)) = Tree.empty := by
      apply paid_zero
      rw [Protect.Port.start,x,t]
      exact (r.map _).trans (full_bill _ _)
    have q := fixed g x t
    unfold Protect.Protected at q
    rw [stop] at q
    have y := Protect.close_same q .empty
    exact Tree.node.inj y

theorem raw_direct (o : Current A b D) (k : KeyOK A.length s) (h : Raw A b D s)
    (pref : ∀ a, D.cols.head? = some a → s < firstBill A.length a → s <+: firstBill A.length a) :
    Direct A b D s := by
  intro P R V d
  obtain ⟨f,j,x,t,r⟩ := h P R V d
  obtain rfl := must_empty o d k pref f
  rw [if_pos rfl]
  rw [← d.high,List.length_nil,shift_zero,unpack] at r
  exact ⟨j,x,t,r⟩

theorem raw_shielded (h : Host A b) (o : Current A b D) (n : Nested (A.length+1) D)
    (k : KeyOK A.length s) (u : Raw A b D s)
    (bare : ∀ a, D.cols.head? = some a → ∃ m, firstBill A.length a = fee m) : Shielded A b D s := by
  apply (guard_iff h o n k).mp
  apply guarded o (raw_direct o k u ?_)
  intro a m
  obtain ⟨_,e⟩ := bare a m
  rw [e];exact prefix_fee

end R5Z.HistGrowth
