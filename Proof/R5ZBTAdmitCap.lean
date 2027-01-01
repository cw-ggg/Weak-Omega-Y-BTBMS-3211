import R5ZBTAdmitValid
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

abbrev hat (A d : Forest) (a : ColAddr) (k p : ℕ) := litCap (adjoin A d) (spot A a) k (ren A p)
abbrev tail (A d : Forest) (a : ColAddr) := localSuffix (adjoin A d) (spot A a)
abbrev Up (A d : Forest) (a : ColAddr) (k p : ℕ) := IsUpward (adjoin A d) (spot A a) k (ren A p)

theorem up_transfer (B : Forest) (h : Up A d a k p) : Up B d a k p := by
  rw [Up,isUpward_iff_parents_D7,spot_mem,spot_parents,List.length_map,List.getElem?_map] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  intro r f
  obtain ⟨q,m,rfl⟩ := Option.map_eq_some_iff.mp f
  exact (ren_ord B) ((ren_ord A).lt_iff_lt.mp (h.2.2 _ (by rw [m];rfl)))

theorem level_transfer (h : Present A) (g : Present B) (u : Up A d a k p)
    (l : CondI (hat A d a k p)) : InLevel (spot B a) k (ren B p) := by
  rintro rfl π i j e
  let o : ColAddr := ⟨π,i⟩
  have f : o.container (spot B a) = some ⟨o,j⟩ :=
    (ColAddr.container_spec _ _ _).mpr ⟨rfl,⟨[],by rw [List.append_nil];exact e.symm⟩⟩
  obtain ⟨b,b0,m⟩ := host_inside f
  have t : (spot A b).container (spot A a) = some ⟨spot A b,j⟩ := by
    rw [spot,container_underCol,m];rfl
  have z := litCap_host_F7 u l t
  rw [spot_eq h] at z
  change o.num 0 ≤ _
  rw [b0,spot_eq g];exact (ren_ord B).monotone ((ren_ord A).le_iff_le.mp z)

theorem ren_more (l : off A = off B + n) : ren A = shiftVal 1 n ∘ ren B := by
  funext p;cases p with
  | zero => rfl
  | succ p => simp only [ren,Function.comp_apply,shiftVal,l];split_ifs <;> omega

theorem tail_more (l : off A = off B + n) (d : Forest) (a : ColAddr) :
    tail A d a = shift 1 n (tail B d a) := by
  rw [tail,tail,spot_suffix,spot_suffix,shift,shift,shift,treeMap_map,← show ren A = _ from ren_more l]

theorem col_more (l : off A = off B + n) (d : Forest) (a : ColAddr) (k : ℕ) :
    (R5Z.Phys.raw (adjoin A d) (spot A a)).take k =
    Tree.mapCol (shiftVal 1 n) ((R5Z.Phys.raw (adjoin B d) (spot B a)).take k) := by
  simp only [spot_raw,treeMapCol_eq_map,List.map_take,List.map_map,Function.comp_def,treeMap_map,ren_more l]

theorem hat_region (l : off A = off B + n)
    (m : a ∈ d.colAddrs) (t : a.resolve 0 i = some o) (k : ℕ) :
    localSuffix (hat A d a k (i+1)) (spot A o) =
    shift 1 n (localSuffix (hat B d a k (i+1)) (spot B o)) := by
  have f (X : Forest) : localSuffix (hat X d a k (i+1)) (spot X o) =
      litCap (tail X d o) (relAddr_G7 o a) k (ren X (i+1)) := by
    have c := (Tree.mem_colAddrs_iff _ _).mp ((spot_mem X _ _).mpr m)
    have b := ((ColAddr.resolve_spec _ _ _ _).mp (spot_resolve X t)).1
    have r := path_prefix_of_onStack_G7 ((ColAddr.resolve_spec _ _ _ _).mp t).1
    rw [hat,localSuffix_litCap_G7 c (.inl b),spot,relAddr_underCol_G7 _ r]
  rw [f,f,shift_litCap_G7,tail_more l,ren_more l];rfl

abbrev Predict (A d : Forest) (a : ColAddr) (k p : ℕ) := Success (hat A d a k p) (tail A d a)
abbrev Ready (K : Forest) := ∃ rd, rootData K = some rd ∧ KernelDefined K rd

theorem success_iff {K Y : Forest} {s : StopData} {r : RootData}
    (e : stopData K = some s) (f : rootData K = some r) (u : KernelDefined K r) :
    Success K Y ↔ Y < kernel K s r Y := by
  refine ⟨?_,fun t => ⟨_,_,e,f,u,t⟩⟩
  rintro ⟨a,b,v,w,_,t⟩
  obtain rfl := Option.some.inj (e.symm.trans v)
  obtain rfl := Option.some.inj (f.symm.trans w);exact t

theorem cap_equiv (h : Present A) (g : Present B) (l : off A = off B + n)
    (u : Up A d a k (i+1)) (t : a.resolve 0 i = some o)
    (v : Ready (hat A d a k (i+1))) (w : Ready (hat B d a k (i+1))) :
    Predict A d a k (i+1) ↔ Predict B d a k (i+1) := by
  obtain ⟨r,f,fr⟩ := v
  obtain ⟨s,e,es⟩ := w
  have m := (spot_mem _ _ _).mp (isUpward_iff_parents_D7.mp u).1
  have a1 := spot_resolve A t
  have b1 := spot_resolve B t
  rw [← ren_pos h] at a1
  rw [← ren_pos g] at b1
  have q := up_transfer B u
  have z := kernel_conj_litCap_G7 u q a1 b1 (r:=1) (δ:=n)
    (by rw [ren_pos g];unfold Present at g;omega)
    (by simp only [ren,shiftVal,l];split_ifs <;> omega)
    (by rw [pos_num h,pos_num g,l];omega) (col_more l d a k)
    (by simp only [spot,underCol_path_length_G6]) (hat_region l m t k) f e (tail B d a)
  rw [Predict,Predict,success_iff (stopData_litCap u) f fr,success_iff (stopData_litCap q) e es,
    tail_more l,z,shift_lt_shift]

theorem cap_inner (s : Strong x.val.val) (t : Supplied d) (u : Up x.val.val d a k (i+1))
    (r : a.num 0 = 0 → k ≠ 0) (l : InL (hat x.val.val d a k (i+1)))
    (path : Along (adjoin x.val.val d) (spot x.val.val a) k (ren x.val.val (i+1))) :
    Predict x.val.val d a k (i+1) := by
  have h := positive s
  have b := valid s t
  have f := litCap_ordinary b.2.1 u l.1 l.2.1
  obtain ⟨rd,z⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary f)
  have v : Ready (hat x.val.val d a k (i+1)) := ⟨_,z,ker_kernelDefined l (stopData_litCap u) z⟩
  have lt := lt_num_of_litCap_D7 u l.1
  rw [spot_eq h,(ren_ord _).lt_iff_lt] at lt
  obtain ⟨o,wo⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨by omega,by omega⟩)
  obtain ⟨_,y,Z,e⟩ := supplied_iff.mp t
  have g := positive e.1
  obtain ⟨j,eq,tr⟩ := lower_along h b.1 r path
  obtain rfl := (ren_ord _).injective eq
  have y0 := up_transfer y.val.val u
  have w := success (original e) y0 (by rw [spot_eq g];exact ren_ord _ lt)
    (level_transfer h g u l.2.1) (raise_along g r tr)
  have w0 : Ready (hat y.val.val d a k (i+1)) := by
    obtain ⟨_,_,_,b,c,_⟩ := w;exact ⟨_,b,c⟩
  rcases le_total (off y.val.val) (off x.val.val) with k|k
  · exact (cap_equiv h g (Nat.add_sub_of_le k).symm u wo v w0).mpr w
  exact (cap_equiv g h (Nat.add_sub_of_le k).symm y0 wo w0 v).mp w
end R5ZBTAdmit
