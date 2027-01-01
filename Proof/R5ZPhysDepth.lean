import R5ZPhysBarrier

/-! 保护首截的深度界。大于输入树大小的任意余量都无影响。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {m : Scope} {R : Column} {n k : ℕ} {F : Forest} {L : Ledger} {Y : Fees Forest}

theorem slots_agree (h : m.good g.x)
    (q : ∀ u ∈ Y, (protect g n m.inner).cut (ofLex u).2 = (protect g k m.inner).cut (ofLex u).2)
    (c : Column) : Pass.scan (payment g m (protect g n m.inner)) c Y =
      Pass.scan (payment g m (protect g k m.inner)) c Y := by
  induction Y generalizing c with
  | nil => rfl
  | cons u Y ih =>
    have eq : (payment g m (protect g n m.inner) c).cut u = (payment g m (protect g k m.inner) c).cut u := by
      change ((inside g m (protect g n m.inner) c (ofLex u).1).cut (ofLex u).2).map (fee (ofLex u).1) =
        ((inside g m (protect g k m.inner) c (ofLex u).1).cut (ofLex u).2).map (fee (ofLex u).1)
      rw [paid n h,paid k h,q _ List.mem_cons_self]
    cases t : (payment g m (protect g k m.inner) c).cut u with
    | none => rw [Pass.no (eq.trans t),Pass.no t,ih (fun v y => q v (List.mem_cons_of_mem _ y))]
    | some a => rw [Pass.yes (eq.trans t),Pass.yes t]

theorem lines_agree (h : m.good g.x)
    (q : ∀ v : Scope, v.good g.x → ∀ Y ∈ L, ∀ u ∈ Y,
      (protect g n v).cut (ofLex u).2 = (protect g k v).cut (ofLex u).2) :
    (firstPass g n m).cut L = (firstPass g k m).cut L := by
  change Series.run (fun v => line g v (protect g n v.inner)) (advance g) m L =
    Series.run (fun v => line g v (protect g k v.inner)) (advance g) m L
  induction L generalizing m with
  | nil => rfl
  | cons Y L ih =>
    have y : (line g m (protect g n m.inner)).cut Y = (line g m (protect g k m.inner)).cut Y :=
      slots_agree h (q m.inner (Scope.deeper h) Y List.mem_cons_self) []
    rw [Series.run_cons,Series.run_cons,y,ih (advance_good h Y) (fun v a Z z => q v a Z (List.mem_cons_of_mem _ z))]

theorem slot_smaller (r : Y ∈ encode F) {u : Token Forest} (a : u ∈ Y) : sizeOf (ofLex u).2 < sizeOf F := by
  cases F with
  | node T =>
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp r
    obtain ⟨⟨p,H⟩,v,rfl⟩ := List.mem_map.mp a
    have h : sizeOf (p,H) < sizeOf c := List.sizeOf_lt_of_mem v
    have b : sizeOf c < sizeOf T := List.sizeOf_lt_of_mem m
    change sizeOf H < _
    rw [Prod.mk.sizeOf_spec] at h
    rw [Tree.node.sizeOf_spec];omega

theorem enough (h : m.good g.x) (bound : sizeOf F ≤ n) (more : n ≤ k) :
    (protect g n m).cut F = (protect g k m).cut F := by
  induction n generalizing F m k with
  | zero => cases F;rw [Tree.node.sizeOf_spec] at bound;omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [protect_succ,protect_succ]
      change ((firstPass g n m).cut (encode F)).map decodeRows =
        ((firstPass g k m).cut (encode F)).map decodeRows
      refine congrArg _ (lines_agree h ?_)
      intro v t Y y u r
      exact ih t (Nat.le_of_lt_succ ((slot_smaller y r).trans_le bound)) (Nat.le_of_succ_le_succ more)

theorem trim_sub (g : Port) (m : Scope) (L : Ledger) : trim g m L ⊆ L := by
  induction L generalizing m with
  | nil => exact List.Subset.refl _
  | cons Y L ih =>
    rw [trim_cons];split
    · exact List.cons_subset_cons _ (ih _)
    exact List.nil_subset _

noncomputable section

def beta (g : Port) (F : Forest) := decodeRows (clipped g (sizeOf F) g.start (encode F))

theorem beta_at (g : Port) (bound : sizeOf F ≤ n) : encode (beta g F) = clipped g n g.start (encode F) := by
  rw [beta,roundtrip,clipped,clipped,finish,finish]
  have eq : (firstPass g (sizeOf F) g.start).cut (trim g g.start (encode F)) =
      (firstPass g n g.start).cut (trim g g.start (encode F)) := by
    apply lines_agree g.first
    intro v t Y y u r
    exact enough t (slot_smaller (trim_sub _ _ _ y) r).le bound
  rw [eq]

theorem beta_le (g : Port) (F : Forest) : beta g F ≤ F := by
  rw [as_board,beta_at g le_rfl];exact clipped_le _ _ _ _

theorem beta_mono (g : Port) : Monotone (beta g) := by
  intro A B l
  rw [as_board,beta_at g (le_max_left (sizeOf A) (sizeOf B)),beta_at g (le_max_right (sizeOf A) (sizeOf B))]
  exact clipped_mono _ _ _ ((as_board A B).mp l)

theorem beta_fixed (g : Port) (F : Forest) : beta g (beta g F) = beta g F := by
  let k := max (sizeOf F) (sizeOf (beta g F))
  have z : encode (beta g (beta g F)) = encode (beta g F) := by
    rw [beta_at g (show sizeOf (beta g F) ≤ k from le_max_right _ _),
      beta_at g (show sizeOf F ≤ k from le_max_left _ _),clipped_fixed k g.first]
  exact (unpacked _).symm.trans ((congrArg decodeRows z).trans (unpacked _))

end
end R5Z.Phys.Protect
