import R5ZRaiseImageBTPath
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRenameBTFull (Rule Ticket cursorAt Cover col_mem)
open R5WReselectReview (Cut)
variable {E F X Y : Forest} {x : Cut} {c o : ColAddr} {p q i k : ℕ} {cs : List Column}

namespace Twin
variable (u : Twin F E)
include u

theorem vis (v : CondV E) : CondV F := by
  apply (condV_iff_lt _).mpr
  rintro ⟨c,i⟩ _ p X t
  by_cases j : c = outer 1
  · subst c;rw [Tree.entryAt,u.first,Option.bind_some] at t
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? t));exact Nat.zero_lt_one
  have b : E.entryAt ⟨c,i⟩ = some (p,X) := by rw [Tree.entryAt,← u.same _ j];exact t
  exact (condV_iff_lt _).mp v _ (mem_entry b) _ _ b

theorem transfer (a : Rule F c) (h : 0 < c.num 0) (ne : c ≠ outer 1)
    (pos : ∀ i q : ℕ, (parents F c)[i]? = some q → 0 < q) : Rule E c := by
  have col := u.same _ ne
  have ent (i) : F.entryAt ⟨c,i⟩ = E.entryAt ⟨c,i⟩ := by rw [Tree.entryAt,Tree.entryAt,col]
  have ps : parents F c = parents E c := by rw [parents,parents,col]
  have q (k) : query F c k = query E c k := by simp only [query,R5Z.Phys.row,R5Z.Phys.raw,col]
  have st (k) : cutStart F c k = cutStart E c k := by simp only [cutStart,ps]
  constructor
  · intro i p X t;rw [← ent] at t;exact a.vis _ _ _ t
  · intro i p X t;rw [← ent] at t;exact a.inner _ _ _ t
  · intro i x y t w;rw [R5Z.Phys.raw,← col] at t w;exact a.sorted _ _ _ t w
  · intro i p t;rw [← ps] at t
    have j := u.swapPath (to_along (a.path i p t) rfl) (pos _ _ t)
    rw [st,q] at j;exact of_along rfl j
  · intro i p X o j q Y t r s e
    have k : o ≠ outer 1 := by
      rintro rfl
      have b := R5ZRenameBTFull.owner_large (R5ZRenameBTFull.ent_mem t) s e
      rw [Tree.entryAt,u.second,Option.bind_some] at e
      have y := List.mem_of_getElem? e
      simp [doubleRoot,lowRoot] at y
      rw [y.2] at b;exact lt_irrefl (Tree.empty : Key) b
    rw [← ent] at t
    exact a.ret _ _ _ _ _ _ _ t r s (by rw [Tree.entryAt,u.same _ k];exact e)
  intro v o k p hp up t r
  have up' : IsUpward F c k p := by
    rw [isUpward_iff_parents_D7,Tree.mem_colAddrs_iff,col,ps,← Tree.mem_colAddrs_iff]
    exact isUpward_iff_parents_D7.mp up
  have l := u.backPath v (to_along t rfl) hp
  rw [← st,← q] at l
  have b := a.cuts (u.vis v) hp up' (of_along rfl l) r
  have x : suffix F c k = suffix E c k := by rw [suffix,suffix,R5Z.Phys.raw,R5Z.Phys.raw,col,u.rest _ h]
  rw [Ticket,x,cursorAt,q] at b
  apply b.trans_le
  apply le_of_not_gt
  rw [shift_lt_shift]
  exact (u.smaller (by rw [ColAddr.resolve_num r];exact hp) _).not_gt
end Twin

/-- 双裸首列本身只有零父。 -/
theorem start_rule (e : E.colAt (outer 1) = some doubleRoot) : Rule E (outer 1) := by
  have slot {i p X} (t : E.entryAt ⟨outer 1,i⟩ = some (p,X)) : p = 0 ∧ X = Tree.empty := by
    rw [Tree.entryAt,e,Option.bind_some] at t
    simpa [doubleRoot,lowRoot] using List.mem_of_getElem? t
  constructor
  · intro i p H t;rw [(slot t).1];exact Nat.zero_lt_one
  · intro i p H t;rw [(slot t).2];simp [Tree.empty,Tree.cols]
  · intro i x y t w
    rw [R5Z.Phys.raw,e,Option.getD_some] at t w
    have a := List.mem_of_getElem? t
    have b := List.mem_of_getElem? w
    simp [doubleRoot,lowRoot] at a b;subst x y;exact .inr ⟨rfl,le_rfl⟩
  · intro i p t;rw [parents,e] at t
    have h := List.mem_of_getElem? t
    simp [doubleRoot,lowRoot] at h;subst p
    apply of_along rfl;have z : cutStart E (outer 1) i = 0 := by
      rw [cutStart,parents,e];rcases i with _|_|i
      · rfl
      · rfl
      simp [doubleRoot,lowRoot] at t
    rw [z];exact .refl
  · intro i p H o j q Y t _ h b;rw [(slot t).2];exact R5ZRenameBTFull.owner_large (col_mem e) h b
  intro _ o k p hp _ _ r
  have t := ColAddr.resolve_lt r;rw [outer_num] at t;omega
end R5ZRaiseImageBT
