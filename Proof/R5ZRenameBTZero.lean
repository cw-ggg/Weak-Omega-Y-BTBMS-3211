import R5ZRenameBTTrial

/-! 改用局部合法性重新推导归零付款。沿用 R5ZBTAdmitPaid 和 R5ZBTAdmitStrict 的栈归纳。 -/
set_option maxHeartbeats 1900000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTAdmit
open R5ZPaste (node_cols)
open R5WReselectReview (Cut)
variable {A d E : Forest} {a o c : ColAddr} {k p i : ℕ} {x y : Cut}

theorem legal_col (t : DoubleBlock d) (ok : InL (adjoin x.val.val d)) (m : a ∈ d.colAddrs) :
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
      | zero => obtain ⟨_,e⟩ := t.start;simp [e,doubleRoot,lowRoot] at f
      | succ j =>
        have b : d.cols.tail[j]? = some [] := by rw [List.getElem?_tail];exact f
        exact Bool.false_ne_true (t.2 [] (List.mem_of_getElem? b))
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
      obtain ⟨_,_,_,f,_⟩ := ok.2.1 _ (entry_mem e) _ _ e ne _ (List.mem_of_getElem? b)
      contradiction

theorem legal_paid (s : Strong x.val.val) (t : DoubleBlock d) (ok : InL (adjoin x.val.val d)) (u : Up x.val.val d a k 0)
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
  have ne := legal_col t ok m
  rw [parents,f,Option.getD_some,List.length_map] at eq
  rw [R5Z.Phys.raw,f,Option.getD_some] at ne
  have nz : k ≠ 0 := by rw [eq];exact (List.length_pos_of_ne_nil ne).ne'
  obtain ⟨n,b,z,e,v⟩ := find_mark (π:=[]) (ρ:=a.path) (E:=d) rfl rfl f r
  change 0 + b.length = _ at e
  rw [zero_add] at e
  obtain ⟨j,h,g⟩ := lower_along (positive s) ok.1 (fun _ => nz) path
  obtain rfl := (ren_ord x.val.val).injective (a₁:=0) h
  have walk := chain_walk (positive s) ok m l e v g
    (by rw [← spot_start (positive s) d a (fun _ => nz)];exact .refl)
  have pay : (Mark.mk b c (after d a)).pays = true := by
    obtain ⟨y,j⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
    apply (pays_iff _).mpr
    refine ⟨y,j,?_⟩
    change Walk 1 b (amount (priceRow (b.length+1) c)) y.1
    rw [e]
    rw [R5ZBTAdmit.start,if_neg nz,parents,f,Option.getD_some,List.getElem?_map,eq,
      ← List.getLast?_eq_getElem?,j,Option.map_some,Option.getD_some,R5ZBTAdmit.due,cutQuery,
      localRow,R5Z.Phys.raw,f,Option.getD_some,List.take_of_length_le (by simp [keys,priceRow])] at walk
    exact walk
  have z0 := best_ge (fuel_enough (Nat.lt_succ_self _) z) pay
  rw [← e];exact z0

theorem legal_bound (s : Strong x.val.val) (t : DoubleBlock d) (ok : InL (adjoin x.val.val d))
    (u : Up x.val.val d a k 0) (path : Along (adjoin x.val.val d) (spot x.val.val a) k 0)
    (r : best d < adjoin x.val.val d) :
    let T := adjoin x.val.val d
    let c := spot x.val.val a
    let U := safePrefix T (bound T c)
    U.cols.head? = some [] ∧ after T c < shift 0 (c.num 0) (.node U.cols.tail) := by
  let T := adjoin x.val.val d
  let c := spot x.val.val a
  have m := (isUpward_iff_parents_D7.mp u).1
  have l := (spot_mem _ _ _).mp m
  have ne : R5Z.Phys.raw T c ≠ [] := by
    rw [show T = adjoin x.val.val d from rfl,show c = spot x.val.val a from rfl,spot_raw,treeMapCol_eq_map,ne_eq,List.map_eq_nil_iff]
    exact legal_col t ok l
  have v := cap_positive (empty_head s d) m ne
  have b := rest_smaller l
  have y : mu (material (a.num 0+1) (after d a)) < bound T c := by
    unfold bound T c;rw [spot_suffix,shift,mu_map];omega
  have h := short_prefix (lt_of_le_of_lt (legal_paid s t ok u path) r) y
  have e := first_empty (empty_head s d) (show 0 < bound T c by omega)
  refine ⟨e,?_⟩
  have z := (shift_lt_shift 1 (off x.val.val)).mpr (material_lt e h)
  have eq := gap_comp (x:=0) (u:=1) (z:=a.num 0 + 1) (off x.val.val) (by decide) (by omega)
    (.node (safePrefix T (bound T c)).cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero] at eq
  rw [eq,← after_spot _ l,← pos_num (positive s)] at z
  exact z
end R5ZRenameBT
