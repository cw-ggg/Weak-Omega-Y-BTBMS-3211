import R5ZFrontBTGateRead

/-! Follow the first actual root and keep the whole directory at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTGate
open BTBMS R5Z.Cantor R5ZRaisedBT R5ZFan
open R5ZZoneBTRun hiding read
open R5ZTreeBT (book)
open R5Z.Cantor.Codec (forests forests_ok)
open R5ZHeadWF (bFace)
open R5Z.Cantor.Queries.LiftRun (bRun level_zero)
open R5ZStableBT (stable budget)
open R5ZTipStruct (fresh_le)
variable {f H : Forest} {m n : ℕ} {v : Option Forest}

abbrev Stable := bRun.Level bFace 0

def run : ℕ → ℕ → Forest → Option (Option Forest) :=
  Nat.rec (motive:=fun _ => ℕ → Forest → Option (Option Forest)) (fun _ _ => none)
    (fun _ prev n f => if stable f then some (some f) else
      (read n f).bind fun o => match o with
        | none => some none
        | some x => prev (n+(book f).high.length) x)

def q (n : ℕ) (f : Forest) := run (budget f+1) n f

def width (f : Forest) := R5ZTipStruct.fresh ((supportLeaves f).filterMap forests.index)

theorem width_iff (t : Queries.Tagged forests (supportLeaves f)) :
    width f ≤ n ↔ supportLeaves f ⊆ old n := by
  rw [width,fresh_le]
  constructor
  · intro l y j
    obtain ⟨i,rfl⟩ := t _ j
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (l _ ((R5ZTipTails.index_mem forests_ok t i).mpr j)),rfl⟩
  intro p i m
  obtain ⟨j,k,e⟩ := List.mem_map.mp (p ((R5ZTipTails.index_mem forests_ok t i).mp m))
  rw [←forests_ok.tag_inj e];exact List.mem_range.mp k

structure Result (n : ℕ) (f : Forest) (v : Option Forest) : Prop where
  terminal : ∀ x ∈ v, Stable x
  test : ∀ H, Shape H → supportLeaves H ⊆ old n → (∀ x ∈ v, x < H) → f < H
  bound : ∀ k, Stable k → supportLeaves k ⊆ old n → (f < k ↔ ∀ x ∈ v, x < k)

theorem run_spec (a : RealHead f) (p : supportLeaves f ⊆ old n) (l : budget f < m) :
    ∃ v, run m n f = some v ∧ Result n f v := by
  induction m generalizing f n with
  | zero => omega
  | succ m ih =>
    change ∃ v, (if stable f then some (some f) else (read n f).bind fun o => match o with
      | none => some none
      | some x => run m (n+(book f).high.length) x) = some v ∧ _
    cases e : stable f with
    | true =>
      refine ⟨some f,rfl,?_,?_,?_⟩
      · simpa using (level_zero.mpr ⟨fin a p,e⟩ : Stable f)
      · simp
      simp
    | false =>
      obtain ⟨_,g⟩ := R5ZRaiseNativeBT.domain.mpr a
      obtain ⟨y,r,w⟩ := mount_more g (padded a p)
      have j := read_eq a p g w
      have test := fun H (s : Shape H) (u : supportLeaves H ⊆ old n) => first_lt a r s u
      have cut := fun k (s : Stable k) (u : supportLeaves k ⊆ old n) => true_test a p s u j
      rw [j,if_neg Bool.false_ne_true,Option.bind_some]
      cases b : first (scanLetters y) with
      | none =>
        rw [b] at test cut
        exact ⟨none,rfl,by simp,test,cut⟩
      | some x =>
        obtain ⟨i,k,t⟩ := first_info a r e (x:=x) b
        obtain ⟨v,d,z⟩ := ih i t (by omega)
        rw [b] at test cut
        refine ⟨v,d,z.terminal,?_,?_⟩
        · intro H s u h
          apply test H s u
          simpa using z.test H s (List.Subset.trans u (old_mono (Nat.le_add_right _ _))) h
        intro H s u
        rw [cut H s u]
        simpa using z.bound H s (List.Subset.trans u (old_mono (Nat.le_add_right _ _)))

theorem total (a : RealHead f) (p : supportLeaves f ⊆ old n) :
    ∃ v, q n f = some v ∧ Result n f v := run_spec a p (Nat.lt_succ_self _)

theorem provisional (a : RealHead f) (p : supportLeaves f ⊆ old n) (e : q n f = some v)
    (s : Shape H) (u : supportLeaves H ⊆ old n) : (∀ x ∈ v, x < H) → f < H := by
  obtain ⟨_,g,r⟩ := total a p
  obtain rfl := Option.some.inj (g.symm.trans e)
  exact r.test _ s u
end R5ZFrontBTGate
