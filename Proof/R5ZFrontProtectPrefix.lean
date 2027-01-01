import R5ZFrontProtectFixed
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

private theorem clip_prefix (g : Port) (n : ℕ) (m : Scope) (P R : Stack) :
    decodeRows (clipped g n m (board P)) = forest P ∨
    decodeRows (clipped g n m (board P)) = decodeRows (clipped g n m (board (P ++ R))) := by
  induction P generalizing m with
  | nil => exact .inl rfl
  | cons a P ih =>
    rw [List.cons_append]
    by_cases e : ahead g m (tokens a)
    · cases u : (line g m (protect g n m.inner)).cut (tokens a) with
      | some => exact .inr ((clipStop e u _).trans (clipStop e u _).symm)
      | none =>
        rw [clipSkip e u,clipSkip e u]
        rcases ih (advance g m (tokens a)) with h|h
        · rw [h];exact .inl rfl
        rw [h];exact .inr rfl
    exact .inr ((clipOff e _ _).trans (clipOff e _ _).symm)

theorem fixed_prefix (sub : P <+: R) (old : Protected g A (forest R) (forest R))
    (f : Formed (forest P)) (se : Sealed A (forest P)) : Protected g A (forest P) (forest P) := by
  obtain ⟨T,rfl⟩ := sub
  let n := max (sizeOf (forest P)) (sizeOf (forest (P ++ T)))
  have e (U : Stack) (k : sizeOf (forest U) ≤ n) :
      decodeRows (clipped g n g.start (board U)) = beta g (forest U) := by
    rw [← show encode (forest U) = board U from rfl,← beta_at g k,unpacked]
  have h := clip_prefix g n g.start P T
  rw [e _ (le_max_left _ _),e _ (le_max_right _ _)] at h
  rcases h with h|h
  · rw [Protected,h];exact sealed_close se f
  have lower := (Closes.le_iff old se).mpr (h.ge.trans (beta_le _ _))
  have eq := le_antisymm lower (forest_prefix (List.prefix_append P T))
  rw [← eq];exact old

/-- 若材料经历过首遇，要求截点后有一列，其首父回到本根或更早。 -/
def BackTo (x : ℕ) (R : Stack) := ∃ c T p, R = c::T ∧ paysFirst c p ∧ p ≤ x

def Invariant (S : Stack) (D : Forest) (s : List Key) (full : Prop) :=
  ∀ B x P R, (S ++ B).length = x+1 → D.cols = B ++ (P ++ R) → Public (S ++ B) x →
    port (PhysBT.read (S ++ B) x) s = true → Scanned x s P → (full ∨ BackTo x R) →
    Formed (forest P) → Sealed (S ++ B) (forest P) →
    ∀ g : Port, g.x = x → g.s = s → Protected g (S ++ B) (forest P) (forest P)

theorem nonempty_gate (fit : Fit (x+1) (forest P)) (sc : Scanned x s P) (ne : P ≠ [])
    (sub : P <+: D.cols) (pure : FirstPure x b D s) : pureTop x b D ≠ some s := by
  intro hit
  obtain ⟨a,T,rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨U,e⟩ := sub
  have l := (fit_cons.mp fit).1
  rcases sc [] a T rfl with ⟨p,v,z⟩|lt
  · exact z.not_ge (Nat.le_of_lt_succ (first_lt l.ear ((first_parent _).mp v)))
  change s < nu (firstBill x a) at lt
  rw [nu_of_noninc (first_sorted l.ord),(pure hit _ _ e.symm).1] at lt
  exact lt_irrefl _ lt

theorem initial (fit : Fit (A.length+1) D) (surf : SurfaceRows A b D)
    (key : KeyOK A.length s) (active : menu A.length D ≠ []) : Invariant (A ++ [b]) D s True := by
  intro B x P R pos e pub gate sc _ f se g gx gs
  by_cases ne : P = []
  · rw [ne];exact HistGrowth.empty_fixed _ _
  rw [List.length_append,List.length_append,List.length_singleton] at pos
  by_cases listed : s ∈ menu A.length D
  · obtain ⟨S,c,eq⟩ : ∃ S c, A ++ [b] ++ B = S ++ [c] := by
      rcases List.eq_nil_or_concat B with rfl|⟨U,c,rfl⟩
      · exact ⟨A,b,by simp⟩
      exact ⟨_,c,by rw [List.concat_eq_append,← List.append_assoc]⟩
    have len : x=S.length := by have := congrArg List.length eq;simp at this;omega
    rw [len] at gate pub sc pos gx
    rw [eq,read_end] at gate
    rw [eq] at pub se ⊢
    obtain ⟨pure,guarded⟩ := surf _ listed _ _ _ _ e eq pub
    have sub : P <+: (PhysBT.body S.length (P ++ R)).cols := by
      rw [PhysBT.body,Tree.cols,List.takeWhile_append_of_pos (high_below sc)];exact List.prefix_append _ _
    rw [← HistRun.unpack D,e] at fit
    have u := (fit_append.mp fit).2
    rw [pos] at u
    have no := nonempty_gate (fit_append.mp u).1 sc ne sub pure
    exact fixed_prefix (high_part sc sub) ((guarded ⟨gate,fun _ => no⟩).1 g gx gs) f se
  have absent : Absent s (A.length+1) D := by
    rw [menu] at listed active
    split at listed
    · intro C c H v k;apply listed
      exact candidate_iff.mpr ⟨⟨_,_,_,v,k⟩,key.2.1,key.2.2⟩
    rename_i h;rw [if_neg h] at active;contradiction
  have a : Absent g.s (g.x+1) (forest P) := by
    rw [gs,gx,← pos]
    intro C c H v u
    obtain ⟨Y,j,_⟩ := in_segment (P:=B) (V:=forest P) (D:=D) (by rw [e,Tree.cols,← List.append_assoc];exact List.prefix_append _ _) v
    apply absent _ _ _ j
    rw [List.length_append,← Nat.add_assoc];exact u
  rw [← HistRun.unpack D,e] at fit
  have rows := (fit_append.mp (fit_append.mp fit).2).1.2
  rw [pos] at rows
  rw [Protected,absent_beta a (by rw [gx,gs];exact rows_band rows sc)]
  exact sealed_close se f
end R5ZFrontProtect
