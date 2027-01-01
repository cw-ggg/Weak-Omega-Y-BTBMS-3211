import R5ZHistEntryPure
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- §6.1 第二项的首次纯口部分。首列真额即 s，下一层首个直接孩子只查第一件。 -/
def FirstPure (x : ℕ) (b : Column) (D : Forest) (s : List Key) : Prop :=
  pureTop x b D = some s → ∀ c R, D.cols = c::R → firstBill x c = s ∧ Small (x+1) s R

/-- §6.1 第三项。只看真实底体，先算高段，只有完整首列相等时才要求第二式。 -/
def GuardedAt (A : Stack) (x : ℕ) (b : Column) (D : Forest) (s : List Key) : Prop :=
  Allowed x b D s →
  let P := top x s D.cols
  (∀ g : Port, g.x = x → g.s = s → Protected g A (forest P) (forest P)) ∧
  ∀ T, bottom x s D.cols = History.crown x b s P :: T → ∀ j : Port,
    j.x = x+1+P.length → j.s = s →
    beta j (forest (top (x+1+P.length) s T)) ≤ shift x (1+P.length) (forest P)

theorem highMono (h : P <+: R) (sc : Scanned x s P) : P <+: top x s R := by
  rcases List.prefix_or_prefix_of_prefix h (show top x s R <+: R from (read_high _ _ _ _).1) with a|⟨U,f⟩
  · exact a
  cases U with
  | nil => rw [List.append_nil] at f;rw [f]
  | cons c U =>
    obtain ⟨T,g⟩ := h
    rw [← f,List.append_assoc,List.cons_append] at g
    exact ((read_high _ _ _ _).2.2 _ _ g.symm (sc _ _ _ f.symm)).elim

theorem smallPart (h : Small x s T) (pre : R <+: T) : Small x s R := by
  intro c head
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨W,rfl⟩ := pre
  exact h c rfl

theorem payBelow (h : paysFirst c x) : PhysBT.below x c = true := by
  cases c with
  | nil => contradiction
  | cons a c =>
    have y : a.1=x := Option.some.inj h
    simp [PhysBT.below,y]

theorem fromFace (e : D.cols = P ++ c :: T) (h : Link (A ++ [b]) A.length s P c)
    (ear : Earlier A.length b) (ord : Noninc (tokens (priceRow A.length b))) (k : KeyOK A.length s)
    (sc : Scanned A.length s P) (sub : (PhysBT.body A.length R).cols <+: T) (fit : Fit (A.length+1) (forest (P ++ c :: R)))
    (pure : FirstPure A.length b D s) (guard : GuardedAt (A ++ [b]) A.length b D s) :
    Pair (A ++ [b]) A.length s P R := by
  rw [Link,read_end] at h
  have cr : c = History.crown A.length b s P := by
    apply (price_eq (A.length+1+P.length) _ _).mp
    rw [h.2,History.crown,head_relative (by omega) b k.2.2]
  subst c
  have cut := splitGate (R := T) sc (crown_below ear ord k.2.2 k.1 P)
  rw [← e] at cut
  have tail := (fit_cons.mp (fit_append.mp fit).2).2
  by_cases t : pureTop A.length b D = some s
  · cases P with
    | cons a P =>
      rw [List.cons_append] at e
      have l := (fit_cons.mp fit).1
      rcases sc [] a P rfl with ⟨p,v,z⟩|lt
      · exact (z.not_ge (Nat.le_of_lt_succ (first_lt l.ear ((first_parent _).mp v)))).elim
      change s < nu (firstBill A.length a) at lt
      rw [nu_of_noninc (first_sorted l.ord),(pure t _ _ e).1] at lt
      exact (lt_irrefl _ lt).elim
    | nil =>
      refine ⟨fun _ _ _ => empty_fixed _ _,?_⟩
      intro j pos same
      have cap : Small j.x s R := by
        rw [pos,List.length_nil,Nat.add_zero]
        intro c head pay
        refine smallPart (pure t _ _ e).2 sub c ?_ pay
        obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp head
        cases c with
        | nil => contradiction
        | cons a c =>
          have y : a.1=A.length+1 := Option.some.inj pay
          simp [PhysBT.body,PhysBT.below,y,Tree.cols]
      rw [pureStop t (by rw [pos];exact tail) cap same]
      exact empty_le_D3 _
  have y := guard ⟨h.1,fun _ => t⟩
  dsimp only at y
  rw [← cut.1] at y
  refine ⟨y.1,?_⟩
  intro j pos same
  have r := y.2 _ cut.2 j pos same
  rw [betaTop j (by rw [pos];exact tail.2),pos,same]
  have pre : top (A.length+1+P.length) s R <+: top (A.length+1+P.length) s T := by
    apply highMono _ (scanned _ _ _)
    apply List.IsPrefix.trans _ sub
    obtain ⟨U,m⟩ := show top (A.length+1+P.length) s R <+: R from (read_high _ _ _ _).1
    have y : ∀ a ∈ top (A.length+1+P.length) s R, PhysBT.below A.length a = true := by
      intro a h
      have b0 := high_below (scanned _ _ _) a h
      cases a with
      | nil => contradiction
      | cons v a => simp only [PhysBT.below,decide_eq_true_eq] at b0 ⊢;omega
    unfold PhysBT.body
    rw [Tree.cols]
    conv_rhs => rw [← m,List.takeWhile_append_of_pos y]
    exact List.prefix_append _ _
  exact (beta_mono j (forest_prefix (D := forest _) (H := forest _) pre)).trans r
end R5Z.HistEntry
