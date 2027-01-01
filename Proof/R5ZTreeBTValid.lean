import R5ZTreeBTEmbed
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

namespace Site
open R5ZBTAdmit
variable {x y : Cut} {o z a b : ColAddr} {A F G : Forest} {i k q j : ℕ} {W : List Key}
variable (u : Site x z p d)
include u

theorem V (h : Present A) (v : CondV A) : CondV (adjoin A d) := by
  apply (condV_iff_lt _).mpr
  rintro ⟨c,i⟩ _ p F t
  rcases side A c with l|⟨a,rfl⟩
  · rw [l.ent] at t;exact (condV_iff_lt _).mp v _ (entry_mem t) _ _ t
  obtain ⟨q,G,r,rfl,rfl⟩ := pull_entry t
  change ren A q < (spot A a).num 0
  rw [spot_eq h,(ren_ord A).lt_iff_lt]
  rcases Nat.eq_zero_or_pos (a.num 0) with e|n
  · rw [(first_entry u.block r e).1];omega
  have b := u.at_entry r n
  have t := (condV_iff_lt _).mp (std_inL x.val.property).1 _ (entry_mem b) _ _ b
  change inc _ _ < (loc z a).num 0 at t
  rw [u.num_eq] at t;exact (inc_mono z).lt_iff_lt.mp t

theorem I (h : Present A) (v : CondI A) :
    CondI (adjoin A d) := by
  rintro ⟨c,i⟩ _ p F t ne z m
  rcases side A c with l|⟨a,rfl⟩
  · rw [l.ent] at t;exact v _ (entry_mem t) _ _ t ne z m
  obtain ⟨q,G,r,rfl,rfl⟩ := pull_entry t
  rw [shift,ker_map_cols] at m
  obtain ⟨col,k,rfl⟩ := List.mem_map.mp m
  rcases Nat.eq_zero_or_pos (a.num 0) with a0|n
  · rw [(first_entry u.block r a0).2] at k;contradiction
  have b := u.at_entry r n
  have f : Tree.mapCol (inc z) col ∈ (shift 1 (z.num 0-1) G).cols := by
    rw [shift,ker_map_cols];exact List.mem_map_of_mem k
  have nz : shift 1 (z.num 0-1) G ≠ Tree.empty := by
    intro e;rw [e] at f;exact List.not_mem_nil f
  obtain ⟨s,H,rest,e,y⟩ := (std_inL x.val.property).2.1 _ (entry_mem b) _ _ b nz _ f
  cases col with
  | nil => contradiction
  | cons elem tail =>
    obtain ⟨j,J⟩ := elem
    have eq : inc z j = s := congrArg Prod.fst (List.cons.inj e).1
    change (loc z a).num 0 ≤ s at y
    rw [← eq,u.num_eq] at y
    refine ⟨ren A j,_,_,rfl,?_⟩
    change (spot A a).num 0 ≤ _
    rw [spot_eq h];exact (ren_ord A).monotone ((inc_mono z).le_iff_le.mp y)

theorem H (A : Forest) (v : CondH A) : CondH (adjoin A d) := by
  intro c hc i m m' t s
  rcases side A c with l|⟨a,rfl⟩
  · rw [Tree.mem_colAddrs_iff,l.col] at hc
    rw [l.col] at t s
    exact v _ ((Tree.mem_colAddrs_iff _ _).mpr hc) _ _ _ t s
  rw [← R5Z.Phys.raw,spot_raw,treeMapCol_eq_map,List.getElem?_map] at t s
  obtain ⟨w,r,rfl⟩ := Option.map_eq_some_iff.mp t
  obtain ⟨w2,b,rfl⟩ := Option.map_eq_some_iff.mp s
  have m := (spot_mem A _ _).mp hc
  rcases Nat.eq_zero_or_pos (a.num 0) with a0|n
  · rw [zero_addr a0,R5Z.Phys.raw,first_root u.block,Option.getD_some] at r b
    have r1 := List.mem_of_getElem? r;have b1 := List.mem_of_getElem? b
    simp [doubleRoot,lowRoot] at r1 b1
    subst w w2;exact .inr ⟨rfl,le_rfl⟩
  have j := (std_inL x.val.property).2.2.1 _ (u.at_mem m) i
    (inc z w.1,shift 1 (z.num 0-1) w.2) (inc z w2.1,shift 1 (z.num 0-1) w2.2)
    (by rw [← R5Z.Phys.raw,u.raw_at m n,treeMapCol_eq_map,List.getElem?_map,r];rfl)
    (by rw [← R5Z.Phys.raw,u.raw_at m n,treeMapCol_eq_map,List.getElem?_map,b];rfl)
  apply entryLe_shift_D3 1 (off A) (x:=w) (y:=w2)
  rcases j with l|⟨e,l⟩
  · exact .inl ((inc_mono z).lt_iff_lt.mp l)
  exact .inr ⟨(inc_mono z).injective e,le_of_not_gt fun f => l.not_gt ((shift_lt_shift _ _).mpr f)⟩

theorem S (h : Present A) (v : CondS A) : CondS (adjoin A d) := by
  rintro ⟨o,i⟩ ho ⟨c,j⟩ _ ⟨t,p,G,e,f⟩
  have g : o.container c = some ⟨o,i⟩ := (ColAddr.container_spec _ _ _).mpr ⟨rfl,t⟩
  obtain ⟨⟨m,H⟩,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_entryAddrs_iff _ _).mp ho)
  rcases side A c with l|⟨a,rfl⟩
  · have w := l.stack (onStack_of_container g)
    rw [w.ent] at b
    rw [l.ent] at e
    rw [Tree.heightAt,Tree.heightAt,l.ent,w.ent,← Tree.heightAt,← Tree.heightAt]
    exact v _ (entry_mem b) _ (entry_mem e) ⟨t,_,_,e,f⟩
  obtain ⟨o,rfl,own⟩ := host_inside g
  obtain ⟨q,J,dq,rfl,rfl⟩ := pull_entry e
  obtain ⟨r,K,dr,rfl,rfl⟩ := pull_entry b
  have eq := ColAddr.resolve_num f
  rw [spot_eq h] at eq
  have eq' := (ren_ord A).injective eq
  have no : 0 < o.num 0 := by
    by_contra! l
    have w := (first_entry u.block dr (Nat.eq_zero_of_le_zero l)).2
    obtain ⟨π,g⟩ := ((ColAddr.container_spec _ _ _).mp own).2
    rw [Tree.entryAt,Tree.colAt,← g,Tree.forestAt_append,Tree.forestAt_heightPath,
      Tree.heightAt,dr,Option.map_some,Option.bind_some,w] at dq
    cases π with
    | nil => contradiction
    | cons y π => obtain ⟨_,_⟩ := y;contradiction
  have na := no.trans (ColAddr.num_lt_of_onStack 0 (onStack_of_container own))
  have h0 : (loc z o).container (loc z a) = some ⟨loc z o,i⟩ := by rw [loc,loc,container_underCol,own];rfl
  have cont := ((ColAddr.container_spec _ _ _).mp h0).2
  have res : (loc z a).resolve 0 (inc z q) = some (loc z o) := by
    rw [← eq',← u.num_eq];exact EntryAddr.resolve_host (e:=⟨loc z o,i⟩) cont
  have w := (std_inL x.val.property).2.2.2.2 _ (entry_mem (u.at_entry dr no)) _ (entry_mem (u.at_entry dq na))
    ⟨cont,_,_,u.at_entry dq na,res⟩
  simp only [u.at_key dq na,u.at_key dr no] at w
  simp only [spot_key h dq,spot_key h dr]
  exact kappa_strictMono _ _ _ ((kappa_strictMono _ _ _).lt_iff_lt.mp w)
end Site
end R5ZTreeBT
