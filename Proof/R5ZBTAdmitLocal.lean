import R5ZBTAdmitPath
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

theorem ren_ord (A : Forest) : StrictMono (ren A) := ker_shiftVal_strictMono _ _

theorem spot_eq (h : Present A) (a : ColAddr) : (spot A a).num 0 = ren A (a.num 0+1) := by
  rw [spot,num_underCol,outer_num,ren_pos h]

theorem entry_mem {e : EntryAddr} {z : ℕ × Forest} (t : E.entryAt e = some z) : e ∈ E.entryAddrs :=
  (Tree.mem_entryAddrs_iff _ _).mpr (by rw [t];rfl)

theorem spot_entry (A d : Forest) (a : ColAddr) (i : ℕ) :
    (adjoin A d).entryAt ⟨spot A a,i⟩ =
    (d.entryAt ⟨a,i⟩).map (fun z => (ren A z.1,shift 1 (off A) z.2)) := by
  simp only [Tree.entryAt,spot_col];cases d.colAt a <;> simp [treeMapCol_eq_map,shift,ren]

theorem pull_entry {F : Forest} (h : (adjoin A d).entryAt ⟨spot A a,i⟩ = some (p,F)) :
    ∃ q G, d.entryAt ⟨a,i⟩ = some (q,G) ∧ p = ren A q ∧ F = shift 1 (off A) G := by
  rw [spot_entry] at h
  obtain ⟨⟨q,G⟩,e,t⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_,_,e,(Prod.mk.inj t).1.symm,(Prod.mk.inj t).2.symm⟩

theorem push_entry {F : Forest} (A : Forest) (h : d.entryAt ⟨a,i⟩ = some (p,F)) :
    (adjoin A d).entryAt ⟨spot A a,i⟩ = some (ren A p,shift 1 (off A) F) := by
  rw [spot_entry,h];rfl

theorem Left.ent (l : Left A c) (d : Forest) (i : ℕ) :
    (adjoin A d).entryAt ⟨c,i⟩ = A.entryAt ⟨c,i⟩ := by simp only [Tree.entryAt,l.col d]

theorem transferV (h : Present A) (g : Present B) (v : CondV A) (w : CondV (adjoin B d)) :
    CondV (adjoin A d) := by
  apply (condV_iff_lt _).mpr
  rintro ⟨c,i⟩ _ p F t
  rcases side A c with l|⟨a,rfl⟩
  · rw [l.ent] at t;exact (condV_iff_lt _).mp v _ (entry_mem t) _ _ t
  obtain ⟨q,G,r,rfl,rfl⟩ := pull_entry t
  have b := push_entry B r
  have u := (condV_iff_lt _).mp w _ (entry_mem b) _ _ b
  change ren B q < (spot B a).num 0 at u
  rw [spot_eq g] at u
  change ren A q < (spot A a).num 0
  rw [spot_eq h];exact (ren_ord A) ((ren_ord B).lt_iff_lt.mp u)

theorem transferI (h : Present A) (g : Present B) (v : CondI A) (w : CondI (adjoin B d)) :
    CondI (adjoin A d) := by
  rintro ⟨c,i⟩ _ p F t ne z m
  rcases side A c with l|⟨a,rfl⟩
  · rw [l.ent] at t;exact v _ (entry_mem t) _ _ t ne z m
  obtain ⟨q,G,r,rfl,rfl⟩ := pull_entry t
  rw [shift,ker_map_cols] at m
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
  have b := push_entry B r
  have f : Tree.mapCol (ren B) u ∈ (shift 1 (off B) G).cols := by
    rw [shift,ker_map_cols];exact List.mem_map_of_mem k
  have nz : shift 1 (off B) G ≠ Tree.empty := by
    intro e;rw [e] at f;exact List.not_mem_nil f
  obtain ⟨s,H,rest,e,y⟩ := w _ (entry_mem b) _ _ b nz _ f
  cases u with
  | nil => contradiction
  | cons z u =>
    obtain ⟨j,J⟩ := z
    have eq : ren B j = s := congrArg Prod.fst (List.cons.inj e).1
    change (spot B a).num 0 ≤ s at y
    rw [← eq,spot_eq g] at y
    refine ⟨ren A j,_,_,rfl,?_⟩
    change (spot A a).num 0 ≤ _
    rw [spot_eq h];exact (ren_ord A).monotone ((ren_ord B).le_iff_le.mp y)

theorem transferH (A : Forest) (v : CondH A) (w : CondH (adjoin B d)) : CondH (adjoin A d) := by
  intro c hc i x y t s
  rcases side A c with l|⟨a,rfl⟩
  · rw [Tree.mem_colAddrs_iff,l.col] at hc
    rw [l.col] at t s
    exact v _ ((Tree.mem_colAddrs_iff _ _).mpr hc) _ _ _ t s
  rw [← R5Z.Phys.raw,spot_raw,treeMapCol_eq_map,List.getElem?_map] at t s
  obtain ⟨u,r,rfl⟩ := Option.map_eq_some_iff.mp t
  obtain ⟨z,b,rfl⟩ := Option.map_eq_some_iff.mp s
  have j := w _ ((spot_mem B _ _).mpr ((spot_mem A _ _).mp hc)) i
    (ren B u.1,shift 1 (off B) u.2) (ren B z.1,shift 1 (off B) z.2)
    (by rw [← R5Z.Phys.raw,spot_raw,treeMapCol_eq_map,List.getElem?_map,r];rfl)
    (by rw [← R5Z.Phys.raw,spot_raw,treeMapCol_eq_map,List.getElem?_map,b];rfl)
  apply entryLe_shift_D3 1 (off A) (x:=u) (y:=z)
  rcases j with l|⟨e,l⟩
  · exact .inl ((ren_ord B).lt_iff_lt.mp l)
  exact .inr ⟨(ren_ord B).injective e,le_of_not_gt fun f => l.not_gt ((shift_lt_shift _ _).mpr f)⟩

theorem spot_key (h : Present A) {p : ℕ} {G : Forest} (r : d.entryAt ⟨a,i⟩ = some (p,G)) :
    relKey ((spot A a).num 0) (((adjoin A d).heightAt ⟨spot A a,i⟩).getD Tree.empty) =
      kappa 1 (off A) 1 (relKey (a.num 0+1) G) := by
  rw [Tree.heightAt,push_entry A r,pos_num h]
  simpa only [one_mul,Option.map_some,Option.getD_some] using relKey_shift 1 (off A) 1 (a.num 0+1) (by omega) G

theorem host_inside (f : o.container (spot A a) = some ⟨o,i⟩) :
    ∃ b, o = spot A b ∧ b.container a = some ⟨b,i⟩ := by
  rcases (onStack_underCol _ _ _).mp (onStack_of_container f) with l|⟨b,_,rfl⟩
  · rw [spot,container_underCol_of_onStack l] at f
    have t := ((ColAddr.container_spec _ _ _).mp f).2
    simp [EntryAddr.heightPath] at t
  rw [spot,container_underCol] at f
  obtain ⟨e,r,v⟩ := Option.map_eq_some_iff.mp f
  have u := container_col r
  exact ⟨b,rfl,r.trans (congrArg some (by cases e;simp_all only [EntryAddr.mk.injEq]))⟩

theorem transferS (h : Present A) (g : Present B) (v : CondS A) (w : CondS (adjoin B d)) :
    CondS (adjoin A d) := by
  rintro ⟨o,i⟩ ho ⟨c,j⟩ _ ⟨t,p,G,e,z⟩
  have f : o.container c = some ⟨o,i⟩ := (ColAddr.container_spec _ _ _).mpr ⟨rfl,t⟩
  obtain ⟨⟨u,H⟩,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_entryAddrs_iff _ _).mp ho)
  rcases side A c with l|⟨a,rfl⟩
  · have m := l.stack (onStack_of_container f)
    rw [m.ent] at b
    rw [l.ent] at e
    rw [Tree.heightAt,Tree.heightAt,l.ent,m.ent,← Tree.heightAt,← Tree.heightAt]
    exact v _ (entry_mem b) _ (entry_mem e) ⟨t,_,_,e,z⟩
  obtain ⟨o,rfl,own⟩ := host_inside f
  obtain ⟨q,J,dq,rfl,rfl⟩ := pull_entry e
  obtain ⟨r,K,dr,rfl,rfl⟩ := pull_entry b
  have eq := ColAddr.resolve_num z
  rw [spot_eq h] at eq
  have eq' := (ren_ord A).injective eq
  have u : (spot B o).container (spot B a) = some ⟨spot B o,i⟩ := by
    rw [spot,container_underCol,own];rfl
  have cont := ((ColAddr.container_spec _ _ _).mp u).2
  have rB : (spot B a).resolve 0 (ren B q) = some (spot B o) := by
    rw [← eq',← spot_eq g];exact EntryAddr.resolve_host (e:=⟨spot B o,i⟩) cont
  have zB := w _ (entry_mem (push_entry B dr)) _ (entry_mem (push_entry B dq))
    ⟨cont,_,_,push_entry B dq,rB⟩
  simp only [spot_key g dq,spot_key g dr] at zB
  simp only [spot_key h dq,spot_key h dr]
  exact kappa_strictMono _ _ _ ((kappa_strictMono _ _ _).lt_iff_lt.mp zB)
end R5ZBTAdmit
