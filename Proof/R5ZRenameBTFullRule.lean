import R5ZRenameBTFullLead
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

abbrev Ticket (E : Forest) (c o : ColAddr) (k p : ℕ) :=
  suffix E c k < shift p (c.num 0-p) (suffix E o (cursorAt E c o k))

def Cuts (E : Forest) (c : ColAddr) := ∀ {o k p}, 0 < p → IsUpward E c k p →
  Along E c k p → c.resolve 0 p = some o → Ticket E c o k p

abbrev Has (E : Forest) (c : ColAddr) := ∃ p, Head E c p

structure Law (E : Forest) : Prop where
  legal : InL E
  nonempty : ∀ c ∈ E.colAddrs, 0 < c.num 0 → Has E c
  cuts : ∀ c, Cuts E c

structure Rule (E : Forest) (c : ColAddr) : Prop where
  vis : ∀ i p H, E.entryAt ⟨c,i⟩ = some (p,H) → p < c.num 0
  inner : ∀ i p H, E.entryAt ⟨c,i⟩ = some (p,H) → ∀ a ∈ H.cols, stays (c.num 0) a = true
  sorted : ∀ i x y, (R5Z.Phys.raw E c)[i]? = some x →
    (R5Z.Phys.raw E c)[i+1]? = some y → EntryLe y x
  path : ∀ i p, (parents E c)[i]? = some p → Along E c i p
  ret : ∀ i p H o j q G, E.entryAt ⟨c,i⟩ = some (p,H) → c.resolve 0 p = some o →
    o.container c = some ⟨o,j⟩ → E.entryAt ⟨o,j⟩ = some (q,G) → relKey (c.num 0) H < relKey (o.num 0) G
  cuts : CondV E → Cuts E c

theorem col_mem {C : Column} (e : E.colAt c = some C) : c ∈ E.colAddrs :=
  (Tree.mem_colAddrs_iff _ _).mpr (by rw [e];rfl)

theorem ent_mem (e : E.entryAt ⟨c,i⟩ = some (p,X)) : c ∈ E.colAddrs := by
  obtain ⟨_,x,_⟩ := Tree.colAt_of_entryAt e;exact col_mem x

theorem rules (h : ∀ c ∈ E.colAddrs, Rule E c) : InL E := by
  refine ⟨(condV_iff_lt _).mpr ?_,?_,fun c m => (h c m).sorted,fun c m => (h c m).path,?_⟩
  · rintro ⟨c,i⟩ _ p H e;exact (h _ (ent_mem e)).vis _ _ _ e
  · rintro ⟨c,i⟩ _ p H e _ a b
    have t := (h _ (ent_mem e)).inner _ _ _ e _ b
    cases a with
    | nil => contradiction
    | cons x a => exact ⟨x.1,x.2,a,rfl,of_decide_eq_true t⟩
  rintro ⟨o,j⟩ m ⟨c,i⟩ _ ⟨s,p,H,e,r⟩
  obtain ⟨⟨q,G⟩,u⟩ := Option.isSome_iff_exists.mp ((Tree.mem_entryAddrs_iff _ _).mp m)
  rw [Tree.heightAt,Tree.heightAt,u,e]
  exact (h _ (ent_mem e)).ret _ _ _ _ _ _ _ e r ((ColAddr.container_spec _ _ _).mpr ⟨rfl,s⟩) u

theorem in_return (a : InL E) (e : E.entryAt ⟨c,i⟩ = some (p,X)) (r : c.resolve 0 p = some o)
    (t : o.container c = some ⟨o,j⟩) (b : E.entryAt ⟨o,j⟩ = some (q,Y)) :
    relKey (c.num 0) X < relKey (o.num 0) Y := by
  have v := a.2.2.2.2 _ (mem_entry b) _ (mem_entry e) ⟨((ColAddr.container_spec _ _ _).mp t).2,_,_,e,r⟩
  rw [Tree.heightAt,Tree.heightAt,e,b] at v;exact v

theorem in_height (a : InL E) (e : E.entryAt ⟨c,i⟩ = some (p,X)) {d : Column} (b : d ∈ X.cols) :
    stays (c.num 0) d = true := by
  have n : X ≠ Tree.empty := by intro k;subst X;exact List.not_mem_nil b
  obtain ⟨_,_,_,rfl,j⟩ := a.2.1 _ (mem_entry e) _ _ e n d b
  exact decide_eq_true j

open R5ZBTAdmit

theorem law (u : Supplied X) : Law (adjoin rootBT X) := by
  have a := start_legal u
  have h : Present rootBT := by decide
  have nonempty (c) (m : c ∈ (adjoin rootBT X).colAddrs) (n : 0 < c.num 0) : Has (adjoin rootBT X) c := by
    rcases side rootBT c with l|⟨b,rfl⟩
    · rw [Tree.mem_colAddrs_iff,l.col] at m
      obtain ⟨π,j⟩ := c
      cases π with
      | nil => change j < 1 at l;simp [ColAddr.num] at n;omega
      | cons v π => obtain ⟨i,k⟩ := v;change i < 1 at l;obtain rfl : i = 0 := by omega
                    simp [rootBT,colAt_node_cons] at m
    obtain ⟨x,t,_⟩ := root_exists
    have y := R5ZRenameBT.legal_col u.1 (show InL (adjoin x.val.val X) by rw [t];exact a) ((spot_mem _ _ _).mp m)
    obtain ⟨z,r,g⟩ := List.exists_cons_of_ne_nil y
    exact ⟨ren rootBT z.1,by rw [Head,spot_parents,parents,← R5Z.Phys.raw,g];rfl⟩
  refine ⟨a,nonempty,?_⟩
  intro c o k p hp up path res
  have lt := ColAddr.resolve_lt res
  obtain ⟨m,l,upval⟩ := isUpward_iff_parents_D7.mp up
  obtain ⟨q,first⟩ := nonempty c m (hp.trans lt)
  have level : InLevel c k p := by
    intro e;subst k;exact first_level a.2.1 first (upval _ first).le rfl
  rcases side rootBT c with left|⟨b,rfl⟩
  · rw [Head,parents,left.col] at first
    obtain ⟨π,j⟩ := c
    cases π with
    | nil => change j < 1 at left;simp [ColAddr.num] at lt;omega
    | cons v π =>
      obtain ⟨i,j⟩ := v;change i < 1 at left;obtain rfl : i = 0 := by omega
      simp [rootBT,colAt_node_cons] at first
  have z : b.num 0 = 0 → k ≠ 0 := by rw [pos_num h] at lt;change p < b.num 0+1+0 at lt;omega
  obtain ⟨i,rfl,t⟩ := lower_along h a.1 z path
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ i =>
    rw [spot_eq h,(ren_ord _).lt_iff_lt] at lt
    obtain ⟨w,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 b i).mpr ⟨by omega,by omega⟩)
    rw [ren_pos h] at res
    obtain rfl := Option.some.inj (res.symm.trans (spot_resolve rootBT r))
    exact (test_at h ((spot_mem _ _ _).mp m) r).mp (interior u up level t r)

theorem local_of_rules (b : ∀ c ∈ (adjoin rootBT Y).colAddrs, Rule (adjoin rootBT Y) c) : Local Y := by
  refine ⟨rules b,?_⟩
  intro c o k i up _ path res
  have h : Present rootBT := by decide
  have m := (isUpward_iff_parents_D7.mp up).1
  apply (test_at h ((spot_mem _ _ _).mp m) res).mpr
  have lt := ColAddr.resolve_lt res
  exact (b _ m).cuts (rules b).1 ((ren_ord rootBT) (Nat.zero_lt_succ i)) up
    (raise_along h (by omega) path) (by rw [ren_pos h];exact spot_resolve _ res)
end R5ZRenameBTFull
