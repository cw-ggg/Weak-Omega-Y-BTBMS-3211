import R5ZBTAdmitVisit
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

variable {b : R5ZSupportBT.Stack}

theorem chain_walk (h : Present A) (l : InL (adjoin A d)) (m : a ∈ d.colAddrs)
    (k0 : k ≤ (parents d a).length) (len : b.length = a.num 0)
    (z : R5ZSupportBT.Covers d a 0 b) (v : Chain d a (due d a k) p 0)
    (path : Along (adjoin A d) (spot A a) k (ren A p)) :
    Walk 1 b (due d a k) p := by
  induction v using Relation.ReflTransGen.head_induction_on with
  | refl => exact .done
  | @head x y e _ ih =>
    obtain ⟨i,o,rfl,w,f⟩ := e
    have i0 := ColAddr.resolve_lt w
    have ix : i < b.length := by omega
    have g := List.getElem?_eq_getElem ix
    have seen := z i _ g
    rw [zero_add] at seen
    have u : k ≤ (parents (adjoin A d) (spot A a)).length := by
      rw [spot_parents,List.length_map];exact k0
    rw [ren_pos h] at path
    obtain ⟨o',r,t⟩ := visible_read l ((spot_mem _ _ _).mpr m) u path (visible_spot A seen)
    obtain rfl := Option.some.inj (r.symm.trans (spot_resolve A w))
    rw [spot_query h,spot_g h,f,show A.cols.length+i = i+1+off A by unfold off;unfold Present at h;omega,
      respond_shift _ (by omega : 1 ≤ i+1)] at t
    have eq : respond (i+1) b[i] (due d a k) = some y := Option.map_injective (ren_ord A).injective t
    have next := (to_along path (spot_query h _ _ _)).tail
      ((read_edge _ _ _ _ _).mpr ⟨_,spot_resolve A w,by rw [spot_g h,f];rfl⟩)
    rw [Nat.add_comm i 1]
    exact .next g (by rw [Nat.add_comm 1 i];exact eq) (ih (of_along (spot_query h _ _ _) next))

theorem inside_col (s : Strong x.val.val) (t : Supplied d) (m : a ∈ d.colAddrs) :
    (R5Z.Phys.raw d a) ≠ [] := by
  intro z
  have col : (adjoin x.val.val d).colAt (spot x.val.val a) = some [] := by
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
    rw [R5Z.Phys.raw,e,Option.getD_some] at z;subst u;rw [spot_col,e];rfl
  cases ha : a with
  | mk π j =>
    cases π with
    | nil =>
      have f : d.cols[j]? = some [] := by
        obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
        rw [R5Z.Phys.raw,e,Option.getD_some] at z;subst u;rw [ha] at e;exact e
      cases j with
      | zero => obtain ⟨_,e⟩ := t.1.start;simp [e,doubleRoot,lowRoot] at f
      | succ j =>
        have b : d.cols.tail[j]? = some [] := by rw [List.getElem?_tail];exact f
        exact Bool.false_ne_true (t.1.2 [] (List.mem_of_getElem? b))
    | cons v π =>
      rw [ha] at col
      obtain ⟨i,k⟩ := v
      simp only [spot,underCol,List.nil_append] at col
      generalize hπ : (x.val.val.cols.length + i,k)::π = σ at col
      rcases σ.eq_nil_or_concat with rfl|⟨ρ,v,w⟩
      · contradiction
      obtain ⟨i,k⟩ := v
      rw [w,List.concat_eq_append] at col
      obtain ⟨p,G,e,b⟩ := entry_of_heightCol_D7 (e:=⟨⟨ρ,i⟩,k⟩) col
      have ne : G ≠ Tree.empty := by intro r;rw [r] at b;simp [Tree.empty,Tree.cols] at b
      obtain ⟨_,_,_,f,_⟩ := (valid s t).2.1 _ (entry_mem e) _ _ e ne _ (List.mem_of_getElem? b)
      contradiction

theorem paid (s : Strong x.val.val) (t : Supplied d) (u : Up x.val.val d a k 0)
    (path : Along (adjoin x.val.val d) (spot x.val.val a) k 0) :
    material (a.num 0+1) (after d a) ≤ best d := by
  by_cases r : follow d a = []
  · rw [after,r];exact (best_le.mp (le_refl (best d))).1
  obtain ⟨m,l,b⟩ := isUpward_iff_parents_D7.mp u
  rw [spot_mem] at m
  rw [spot_parents,List.length_map] at l
  have eq : k = (parents d a).length := l.eq_or_lt.resolve_right (by
    intro h
    have v := b _ (by rw [spot_parents,List.getElem?_map,List.getElem?_eq_getElem h];rfl)
    exact Nat.not_lt_zero _ v)
  obtain ⟨c,f⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  have ne := inside_col s t m
  rw [parents,f,Option.getD_some,List.length_map] at eq
  rw [R5Z.Phys.raw,f,Option.getD_some] at ne
  have nz : k ≠ 0 := by rw [eq];exact (List.length_pos_of_ne_nil ne).ne'
  obtain ⟨n,b,z,e,v⟩ := find_mark (π:=[]) (ρ:=a.path) (E:=d) rfl rfl f r
  change 0 + b.length = _ at e
  rw [zero_add] at e
  obtain ⟨j,h,g⟩ := lower_along (positive s) (valid s t).1 (fun _ => nz) path
  obtain rfl := (ren_ord x.val.val).injective (a₁:=0) h
  have walk := chain_walk (positive s) (valid s t) m l e v g
    (by rw [← spot_start (positive s) d a (fun _ => nz)];exact .refl)
  have pay : (Mark.mk b c (after d a)).pays = true := by
    obtain ⟨y,j⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
    apply (pays_iff _).mpr
    refine ⟨y,j,?_⟩
    change Walk 1 b (amount (priceRow (b.length+1) c)) y.1
    rw [e]
    rw [start,if_neg nz,parents,f,Option.getD_some,List.getElem?_map,eq,
      ← List.getLast?_eq_getElem?,j,Option.map_some,Option.getD_some,due,cutQuery,
      localRow,R5Z.Phys.raw,f,Option.getD_some,List.take_of_length_le (by simp [keys,priceRow])] at walk
    exact walk
  have z0 := best_ge (fuel_enough (Nat.lt_succ_self _) z) pay
  rw [← e];exact z0
end R5ZBTAdmit
