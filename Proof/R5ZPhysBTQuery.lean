import R5ZBTMinimum

/-! §6.4. 逐个实槽的改号、含等号的发送者与宿主上限。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

abbrev fees (w d : ℕ) := List.map (kappa w d 1)
abbrev move (w d : ℕ) := Tree.mapCol (shiftVal w d)
def stepSlot (w d : ℕ) (a : ℕ × Key) := (shiftVal w d a.1, kappa w d 1 a.2)
abbrev moved (w d : ℕ) := List.map (stepSlot w d)
abbrev row (z : ℕ) (c : Column) := priceRow z c

def Earlier (z : ℕ) (c : Column) : Prop := ∀ a ∈ c, a.1 < z

theorem moved_inj (w d : ℕ) : Function.Injective (moved w d) := by
  apply List.map_injective_iff.mpr
  intro a b e
  exact Prod.ext ((ker_shiftVal_strictMono w d).injective (congrArg Prod.fst e))
    ((kappa_strictMono w d 1).injective (congrArg Prod.snd e))

theorem fees_inj (w d : ℕ) : Function.Injective (fees w d) :=
  List.map_injective_iff.mpr (kappa_strictMono w d 1).injective

theorem fees_lt (w d : ℕ) (Q R : List Key) : fees w d Q < fees w d R ↔ Q < R :=
  list_map_lt_iff (S := Set.univ) ((kappa_strictMono w d 1).strictMonoOn Set.univ)
    (fun _ _ => trivial) (fun _ _ => trivial)

@[simp] theorem fees_two (w d : ℕ) : fees w d two = two := rfl

theorem fees_noninc (w d : ℕ) {Q : List Key} (h : Noninc Q) : Noninc (fees w d Q) := by
  apply List.pairwise_map.mpr
  exact h.imp fun a => (kappa_strictMono w d 1).monotone a

theorem moved_old {x w : ℕ} (d : ℕ) (h : x ≤ w) {c : Column} (e : Earlier x c) :
    moved w d (row x c) = row x c := by
  simp only [moved,row,priceRow,List.map_map]
  apply List.map_congr_left
  intro a m
  simp [stepSlot,shiftVal,not_le.mpr ((e a m).trans_le h),kappa_fix w d 1 x h]

theorem moved_inner {w z : ℕ} (d : ℕ) (h : w ≤ z) (c : Column) :
    row (z+d) (move w d c) = moved w d (row z c) := by
  simp only [move,moved,row,priceRow,mapCol_eq_map,List.map_map]
  apply List.map_congr_left
  intro a _
  have e := relKey_shift w d 1 z h a.2
  rw [one_mul] at e
  exact Prod.ext rfl e

theorem moved_keys (w d : ℕ) (r : Row Key) : keys (moved w d r) = fees w d (keys r) := by
  simp [moved,keys,stepSlot,fees,Function.comp_def]

theorem moved_pos (w d : ℕ) (r : Row Key) (Q : List Key) :
    pos (moved w d r) (fees w d Q) = pos r Q := by
  rw [pos,moved_keys]; exact cursor_map (kappa_strictMono w d 1) _ _

theorem moved_due (w d : ℕ) (r : Row Key) (i : ℕ) :
    due (moved w d r) i = fees w d (due r i) := by
  rw [due,moved_keys]; exact cutQuery_map (kappa_strictMono w d 1) _ _

theorem moved_rest (w d : ℕ) (r : Row Key) (Q : List Key) :
    rest (moved w d r) (fees w d Q) = moved w d (rest r Q) := by
  rw [rest,moved_pos,rest,moved,List.map_drop]

theorem moved_hit (w d : ℕ) (r : Row Key) (Q : List Key) :
    hit (moved w d r) (fees w d Q) ↔ hit r Q := by
  rw [hit,moved_pos,moved_keys,fees,cutQuery_map (kappa_strictMono w d 1)]
  exact (fees_inj w d).eq_iff

def parent (r : Row Key) (i : ℕ) := r[i]?.map Prod.fst

theorem moved_parent (w d : ℕ) (r : Row Key) (i : ℕ) :
    parent (moved w d r) i = (parent r i).map (shiftVal w d) := by
  simp [parent,moved,stepSlot,Function.comp_def]

/-- 高额恰好命中也发送。低额须超过询问。 -/
def send (r : Row Key) (Q : List Key) := if two < Q then f r Q else g r Q

theorem moved_send (w d : ℕ) (r : Row Key) (Q : List Key) :
    send (moved w d r) (fees w d Q) = (send r Q).map (shiftVal w d) := by
  have e := fees_lt w d two Q
  rw [fees_two] at e
  simp only [send,e,f,moved_hit,g,rest,List.head?_drop,moved_pos]
  split_ifs <;> exact moved_parent w d _ _

/-- 在给宿主的槽处，允许真首裸或双根的第二裸，内价其余各父不受此限制。 -/
def HostShape (w : ℕ) (c : Column) : Prop :=
  ∀ i, c[i]?.map Prod.fst = some w →
    c.take (i+1) = [(w,Tree.empty)] ∨ c.take (i+1) = [(w,Tree.empty),(w,Tree.empty)]

theorem host_due {w z i : ℕ} {c : Column} (s : HostShape w c)
    (p : parent (row z c) i = some w) : due (row z c) i ≤ two := by
  have a : c[i]?.map Prod.fst = some w := by simpa [parent,row,priceRow,Function.comp_def] using p
  rw [due,cutQuery,keys,row,priceRow,← List.map_take,← List.map_take]
  rcases s i a with e | e
  · rw [e]; exact le_of_lt (show ([Tree.empty] : List Key) < [Tree.empty,Tree.empty] from List.cons_lt_cons_iff.mpr (.inr ⟨rfl,List.nil_lt_cons _ _⟩))
  · rw [e]; exact le_rfl

theorem send_witness {Q : List Key} (n : Noninc Q) {r : Row Key} {p : ℕ}
    (a : send r Q = some p) : ∃ i, parent r i = some p ∧ Q ≤ due r i := by
  have strict : g r Q = some p → ∃ i, parent r i = some p ∧ Q ≤ due r i := by
    intro b
    rw [g,rest,List.head?_drop] at b
    obtain ⟨v,h,_⟩ := Option.map_eq_some_iff.mp b
    have l := (List.getElem?_eq_some_iff.mp h).choose
    exact ⟨pos r Q,b,((cursor_spec _ _ n).2 (by rw [keys_length]; exact l)).le⟩
  unfold send at a
  split at a
  · rw [f] at a
    split at a
    · rename_i eq
      refine ⟨_,a,?_⟩
      exact (Eq.ge eq).trans (cutQuery_mono _ (by omega : pos r Q ≤ pos r Q - 1 + 1))
    · exact strict a
  · exact strict a

theorem send_host {w z : ℕ} {Q : List Key} {c : Column} (s : HostShape w c) (n : Noninc Q)
    (a : send (row z c) Q = some w) : Q ≤ two := by
  obtain ⟨_,p,q⟩ := send_witness n a
  exact q.trans (host_due s p)

end R5Z.PhysBT
