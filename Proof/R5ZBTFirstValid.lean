import R5ZBTFirstSlice
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

theorem Slice.I (s : Slice E T r) : CondI (sub r T) := by
  rintro ⟨c,i⟩ _ p F e _ a m
  obtain ⟨q,G,t,rfl,rfl⟩ := sub_entry e
  rw [sub,ker_map_cols] at m
  obtain ⟨b,l,rfl⟩ := List.mem_map.mp m
  have v := (s.entry t).1
  obtain ⟨j,H,y,rfl,w⟩ := s.legal.2.1 _ (mem_entry v) _ _ v (by intro g;rw [g] at l;contradiction) _ l
  change (loc r c).num 0 ≤ j at w;rw [loc_num] at w
  exact ⟨j-r,_,_,rfl,show c.num 0 ≤ j-r by omega⟩

theorem prior_fresh (h : Final r (LC a)) (l : k < a.length) : Fresh r (LL (a.take k)) := by
  rw [LC_eq (List.ne_nil_of_length_pos (by omega))] at h
  apply h _ (LL (a.drop k)) (by rw [← LL_app,List.take_append_drop])
  exact LL_ne.mpr (by simp;omega)

theorem clean_slot (h : Fresh r (LL a)) (m : (p,F) ∈ a) : r ≤ p ∧ Fresh r (labels F) := by
  obtain ⟨l,t,e⟩ := List.append_of_mem m
  rw [e,LL_app,LL_cons] at h
  exact ⟨h _ (List.mem_append_right _ (.head _)),fun q b => h _
    (List.mem_append_right _ (.tail _ (List.mem_append_left _ b)))⟩

theorem no_body (h : Final r (LC a)) (m : (p,F) ∈ a) (l : p < r) : F = Tree.empty := by
  obtain ⟨b,t,e⟩ := List.append_of_mem m
  rw [LC_eq (List.ne_nil_of_mem m),e,LL_app,LL_cons] at h
  by_contra z;have y : labels F ≠ [] := labels_ne.mpr (by intro e;apply z;rw [← node_cols F,e];rfl)
  exact l.not_ge (h.right [↑p] (labels F ++ LL t) rfl (by simp [y]) _ (.head _))

theorem Slice.H (s : Slice E T r) : CondH (sub r T) := by
  intro c hc i x y g u
  rw [← R5Z.Phys.raw,sub_raw,treeMapCol_eq_map,List.getElem?_map] at g u
  obtain ⟨⟨p,F⟩,e,rfl⟩ := Option.map_eq_some_iff.mp g
  obtain ⟨⟨q,G⟩,t,rfl⟩ := Option.map_eq_some_iff.mp u
  have m := (sub_mem _ _ _).mp hc
  have v := s.pos (List.ne_nil_of_mem (List.mem_of_getElem? e))
  have y := s.col m v
  have a := (s.last.atCol m).left
  have j := s.legal.2.2.1 _ ((Tree.mem_colAddrs_iff _ _).mpr (by rw [y];exact (Tree.mem_colAddrs_iff _ _).mp m))
    i (p,F) (q,G) (by rw [y];exact e) (by rw [y];exact t)
  rcases j with l|⟨rfl,l⟩
  · by_cases f : r ≤ q
    · left;change q-r < p-r;omega
    have b := no_body a (List.mem_of_getElem? t) (by omega)
    by_cases z : r < p
    · left;change q-r < p-r;omega
    right;refine ⟨show q-r = p-r by omega,?_⟩
    rw [b];exact empty_le_forest _
  right;refine ⟨rfl,?_⟩
  exact (a.height (List.mem_of_getElem? t)).pull (l.trans (a.height (List.mem_of_getElem? e)).le)

theorem interior (h : T.entryAt ⟨o,i⟩ = some (p,F)) (g : T.entryAt ⟨c,j⟩ = some (q,G))
    (t : (EntryAddr.mk o i).heightPath <+: c.path) : mu G < mu F := by
  obtain ⟨ρ,k⟩ := t
  obtain ⟨π,u⟩ := c;change _ = π at k;subst π
  rw [spx_entryAt_inside,Tree.heightAt,h,Option.map_some,Option.bind_some] at g
  obtain ⟨a,e,b⟩ := Tree.colAt_of_entryAt g
  exact mu_lt_of_colAt_E2 _ _ _ e (List.mem_of_getElem? b)

theorem Slice.S (s : Slice E T r) : CondS (sub r T) := by
  rintro ⟨o,i⟩ ho ⟨c,j⟩ _ ⟨t,p,G,e,z⟩
  obtain ⟨⟨u,H⟩,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_entryAddrs_iff _ _).mp ho)
  obtain ⟨q,J,dq,rfl,rfl⟩ := sub_entry e
  obtain ⟨a,F,da,rfl,rfl⟩ := sub_entry b
  obtain ⟨g,l,m⟩ := s.entry dq
  obtain ⟨h,v,_⟩ := s.entry da
  have ri : c.resolve 0 (q-r) = some o := z
  have n := ColAddr.resolve_num ri
  have eq : q-r+r = q := by omega
  have res := lifted_res r ri;rw [eq] at res
  have con : o.container c = some ⟨o,i⟩ := (ColAddr.container_spec _ _ _).mpr ⟨rfl,t⟩
  have co : (loc r o).container (loc r c) = some ⟨loc r o,i⟩ := by rw [loc,container_underCol,con];rfl
  have u := s.legal.2.2.2.2 _ (mem_entry h) _ (mem_entry g) ⟨((ColAddr.container_spec _ _ _).mp co).2,_,_,g,res⟩
  simp only [Tree.heightAt,g,h,Option.map_some,Option.getD_some,loc_num] at u
  rw [Tree.heightAt,Tree.heightAt,e,b];exact m.key u l v (interior da dq t)
end R5ZBTFirst
