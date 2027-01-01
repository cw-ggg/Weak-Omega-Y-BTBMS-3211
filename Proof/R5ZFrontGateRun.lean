import R5ZFrontGateRead

/-! Follow the first actual root and keep the whole directory at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks)
open R5ZHeadWF (yFace)
open R5Z.Cantor.Queries.LiftRun (yRun level_zero)
open R5ZStableY (stable rank)
open R5ZTipStruct (fresh fresh_le)
variable {f H : Word} {m n : ℕ} {v : Option Word}

abbrev Stable := yRun.Level yFace 0

def run : ℕ → ℕ → Word → Option (Option Word) :=
  Nat.rec (motive:=fun _ => ℕ → Word → Option (Option Word)) (fun _ _ => none)
    (fun _ prev n f => if stable f then some (some f) else
      (read n f).bind fun o => match o with
        | none => some none
        | some x => prev (n+(book f).high.length) x)

def q (n : ℕ) (f : Word) := run (rank f+1) n f

def width (f : Word) := fresh ((supportLeaves f).filterMap words.index)

theorem width_iff (t : Queries.Tagged words (supportLeaves f)) :
    width f ≤ n ↔ supportLeaves f ⊆ old n := by
  rw [width,fresh_le]
  constructor
  · intro l y j
    obtain ⟨i,rfl⟩ := t _ j
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (l _ ((R5ZTipTails.index_mem words_ok t i).mpr j)),rfl⟩
  intro p i m
  obtain ⟨j,k,e⟩ := List.mem_map.mp (p ((R5ZTipTails.index_mem words_ok t i).mp m))
  rw [←words_ok.tag_inj e];exact List.mem_range.mp k

structure Result (n : ℕ) (f : Word) (v : Option Word) : Prop where
  terminal : ∀ x ∈ v, Stable x
  test : ∀ H, Shape H → supportLeaves H ⊆ old n → (f < H ↔ ∀ x ∈ v, x < H)

theorem fin (a : RealHead f) (p : supportLeaves f ⊆ old n) : yFace.Fin f := by
  refine ⟨a,?_⟩
  intro x j
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (p j)
  exact ⟨i,rfl⟩

theorem run_spec (a : RealHead f) (p : supportLeaves f ⊆ old n) (l : rank f < m) :
    ∃ v, run m n f = some v ∧ Result n f v := by
  induction m generalizing f n with
  | zero => omega
  | succ m ih =>
    change ∃ v, (if stable f then some (some f) else (read n f).bind fun o => match o with
      | none => some none
      | some x => run m (n+(book f).high.length) x) = some v ∧ _
    cases e : stable f with
    | true =>
      refine ⟨some f,rfl,?_,?_⟩
      · simpa using (level_zero.mpr ⟨fin a p,e⟩ : Stable f)
      simp
    | false =>
      obtain ⟨bs,r⟩ := mount_more a (padded a p)
      rw [read_eq r,if_neg Bool.false_ne_true,Option.bind_some]
      cases b : first bs with
      | none =>
        refine ⟨none,rfl,by simp,fun H s u => ?_⟩
        rw [first_iff r s u,b]
      | some x =>
        obtain ⟨i,k,t⟩ := first_info r e (x:=x) b
        obtain ⟨v,g,y⟩ := ih i t (by omega)
        refine ⟨v,g,y.terminal,fun H s u => ?_⟩
        rw [first_iff r s u,b]
        simpa using y.test H s (fun _ j => old_mono (Nat.le_add_right _ _) (u j))

theorem total (a : RealHead f) (p : supportLeaves f ⊆ old n) :
    ∃ v, q n f = some v ∧ Result n f v := run_spec a p (Nat.lt_succ_self _)

theorem exact_test (a : RealHead f) (p : supportLeaves f ⊆ old n) (e : q n f = some v)
    (s : Shape H) (u : supportLeaves H ⊆ old n) : f < H ↔ ∀ x ∈ v, x < H := by
  obtain ⟨_,g,r⟩ := total a p
  obtain rfl := Option.some.inj (g.symm.trans e)
  exact r.test _ s u
end R5ZFrontGate
