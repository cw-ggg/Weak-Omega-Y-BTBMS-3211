import R5ZPhysMask

/-! 只用了严格早名的整件，移到当前宿主后不含有效号。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {m : Scope} {F : Forest} {p e : ℕ} {Y : Fees Forest} {k : Key}
    {P : Stack} {c : Column} {l : List Atom}

def Silent (m : Scope) (l : List Atom) :=
  ∀ a ∈ l, ∀ p : ℕ, BT.parent a = ↑p → m.live p = false

theorem silent_price (h : m.good g.x) (e : ℕ) (y : k ∈ g.s) : Silent m.inner (gwordAt e (mount m.z k)) := by
  obtain ⟨H,r⟩ := g.early k y
  rw [r,← Nat.add_sub_of_le h.1.le,mount_relative,shift,gwordAt_map]
  intro a k p u
  obtain ⟨⟨i,j,t⟩,_,rfl⟩ := List.mem_map.mp k
  induction t using WithBot.recBotCoe with
  | bot => exact (WithBot.bot_ne_coe u).elim
  | coe t =>
    have eq : shiftVal g.x (m.z-g.x) t = p := WithBot.coe_injective (show (↑(shiftVal g.x (m.z-g.x) t) : WithBot ℕ) = ↑p from u)
    subst p
    apply Bool.eq_false_iff.mpr
    intro b
    obtain ⟨lo,hi⟩ := h.2 _ b
    by_cases bound : g.x ≤ t <;> simp [shiftVal,bound] at lo hi; omega

theorem silent_mount (h : m.good g.x) (e : ℕ) : Silent m.inner (gwordAt e (mount m.z g.upper)) :=
  silent_price h e (by simp [Port.s])

theorem Silent.left {u : List Atom} (h : Silent m (l ++ u)) : Silent m l :=
  fun a k => h a (List.mem_append_left _ k)

theorem Silent.right {u : List Atom} (h : Silent m (l ++ u)) : Silent m u :=
  fun a k => h a (List.mem_append_right _ k)

theorem Silent.tail {a : Atom} (h : Silent m (a :: l)) : Silent m l :=
  fun b k => h b (List.mem_cons_of_mem _ k)

def Dormant (m : Scope) (e : ℕ) (Y : Fees Forest) :=
  ∀ u ∈ Y, m.live (ofLex u).1 = false ∧ Silent m.inner (gwordAt (e+1) (ofLex u).2)

theorem silent_later (h : Silent m (gwordLater e c)) : Dormant m e (tokens c) := by
  induction c with
  | nil => exact fun u mem => (List.not_mem_nil mem).elim
  | cons a c ih =>
    obtain ⟨p,H⟩ := a
    rw [gwordLater] at h
    intro u mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨h _ List.mem_cons_self p rfl,h.tail.left⟩
    exact ih h.tail.right _ mem

theorem silent_head (h : Silent m (gwordCol e c)) : Dormant m e (tokens c) := by
  cases c with
  | nil => exact fun u mem => (List.not_mem_nil mem).elim
  | cons a c =>
    obtain ⟨p,H⟩ := a
    rw [gwordCol] at h
    intro u mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨h _ List.mem_cons_self p rfl,h.tail.left⟩
    exact silent_later h.tail.right _ mem

theorem Dormant.advance (d : Dormant m e Y) (h : m.good g.x) : advance g m Y = m.inner := by
  have no : fires g m Y = false := by
    apply Bool.eq_false_iff.mpr
    intro k
    obtain ⟨i,u,v,b,_⟩ := fires_iff.mp k
    have f := (d u (List.mem_iff_getElem?.mpr ⟨i,v⟩)).1
    rw [f] at b; contradiction
  rw [Protect.advance,Scope.inner]
  congr 1
  funext p
  split
  · subst p;exact no.trans (Bool.eq_false_iff.mpr (fun v => (h.2 _ v).2.false)).symm
  rfl

end R5Z.Phys.Protect
