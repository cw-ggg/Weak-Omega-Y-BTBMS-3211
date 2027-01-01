import R5ZRaiseJointBTPrice
/-! 对任意合法上层表补双裸首列，沿普通片安装换名后的价。 -/
set_option maxHeartbeats 2300000
namespace R5ZRaiseJointBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseImageBT
open R5WReselectReview (Cut)
open R5WEqualityWindow (term forest earlier)
open R5Z.Cantor (B Named)
variable {d y z : Forest} {x : Cut} {R : Layer → Forest → Prop} {b c : Book}
  {ls : List Layer} {xs ys : List Forest}

/-- 与 Raised.bound 同一条共尾表，无需原候选满足供应。 -/
theorem native (u : RealHead d) (st : y = fullHead (dropBase y)) (a : AtRoot R d y)
    (o : Preserves R) (small : ∀ ⦃w z⦄, R w z → ∃ x : Cut, z = x.val.val ∧ ∃ i, z < R5ZFan.finite i) :
    ∃ x : Cut, y = x.val.val ∧ Strong x.val.val := by
  have sy := (strong u st a).1
  suffices R5ZSupportBT.Native y by
    obtain ⟨x,rfl⟩ := this;exact ⟨x,rfl,sy⟩
  by_cases rich : ∀ i, R5ZFan.finite i < y
  · have v : R5ZRaiseNativeBT.Prices R y := by
      intro w z g;obtain ⟨x,e,i,h⟩ := small g;exact ⟨x,e,h.trans (rich i)⟩
    have h := R5ZRaiseNativeBT.installed_interior u.1 st a o v sy
    let t : Cut := ⟨term (mu d+1),earlier _⟩
    have eq : limitAt (mu d+1) = t.val.val := (forest _).symm
    have s : Strong t.val.val := by rw [← eq];exact limit_clean _
    have k := ((strong_raw _).mp s).1
    have l : d < lift t.val.val := by
      obtain ⟨j,g⟩ := R5ZBTFirst.best_native u.1
      have m := best_size u.1.1;rw [g] at m
      have r := R5ZRaisedBT.bound m;rw [← g,eq] at r
      exact lt_of_not_ge fun e => r.not_ge ((primary_lower k u.1.1 e).trans (best_primary u.1.1))
    have m := (R5ZTreeBT.tails_lt u.1.1 (lift_block k)).mp l
    rw [← eq] at m
    have j := (compare_all o a start_link (limit_align _)).lt.mp m
    apply R5ZBTMaterial.native_of_order (x:=t) h.1 h.2
    rw [← eq];conv_lhs => rw [st]
    rw [fullHead,limitAt,board_le];exact List.cons_le_cons _ j.le
  push Not at rich
  obtain ⟨i,k⟩ := rich
  have h := a.outer start_link ⟨0,rfl⟩ rfl (R5ZRaisedBT.outer u)
  conv_lhs at k => rw [st]
  rw [fullHead,dropBase,Tree.cols,R5ZFan.finite,board_le] at k
  obtain ⟨m,h⟩ := R5ZRaiseNativeBT.finite_or_above h (i+1) ((cons_cases k).resolve_left (lt_irrefl _)).2
  rw [st,fullHead,dropBase,Tree.cols,h]
  cases m with
  | zero => obtain ⟨x,g,_⟩ := R5ZBTAdmit.root_exists;exact ⟨x,g.symm⟩
  | succ m => obtain ⟨x,g,_⟩ := finite_rank m;exact ⟨x,g⟩

theorem source_table (s : Strong x.val.val) : Regular (dropBase x.val.val) ∧
    (lifted (rebuildHead x.val.val)).1 = (extractZones false x.val.val).1 ∧
    (lifted (rebuildHead x.val.val)).2 = (vals x.val.val).map plain := by
  have st : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
    rfl
  have u := (real s).1
  have a := layers u (clear_body _)
  obtain ⟨g,_,_,j⟩ := original_run u (clear_body _)
  rw [decode_encode st] at g j
  have l : (values (rebuildHead x.val.val)).length = (lifted (rebuildHead x.val.val)).2.length := by rw [a,List.length_map]
  obtain ⟨cs,h,_,e⟩ := (promo_safe u).replay _ _ start_link _ (positive _) l
  have r : Regular (.node cs) := h
  have f : zones (.node cs) = ((lifted (rebuildHead x.val.val)).1,(values (rebuildHead x.val.val)).map plain) := by
    rw [zones_eq];rw [Tree.cols,e];rfl
  rw [pack,← f,r.install] at g
  refine ⟨?_,?_,?_⟩
  · rw [← Option.some.inj g];exact r
  · exact (congrArg Prod.fst f).symm.trans (congrArg (fun t => (extractZones false t).1) (Option.some.inj g))
  rw [a,vals,j,List.map_map,List.map_map];rfl

def Repriced (b c : Book) (w : Layer) (y : Forest) :=
  R5ZTreeBT.Ready w ∧ ∃ x l, w = plain x ∧ Charged b l x ∧ Charged c l y

theorem repriced (h : Extension b c) : Preserves (Repriced b c) := by
  refine ⟨fun _ _ p => p.1,?_⟩
  rintro _ _ _ _ ⟨_,x,l,rfl,p,q⟩ ⟨_,y,r,rfl,t,j⟩
  change Named.Before (.tail x : R5ZTreeBT.T) (.tail y) ↔ _
  rw [← (price_order h.dst).order q j,(price_order h.src).order p t]
  exact ⟨by intro g;cases g;assumption,.low⟩

theorem reprice (p : Paired (Charged b) ls xs) (q : Paired (Charged c) ls ys)
    (u : ∀ l ∈ xs.map plain, R5ZTreeBT.Ready l) : Paired (Repriced b c) (xs.map plain) ys := by
  induction p generalizing ys with
  | nil => cases q;exact .nil
  | cons k _ ih =>
    cases q with
    | cons j a => exact .cons ⟨⟨u _ (.head _),_,_,rfl,k.1,j.1⟩,j.2⟩ (ih a (fun _ m => u _ (.tail _ m)))

theorem table (s : Strong x.val.val) (h : Extension b c) (p : Paired (Charged b) ls (vals x.val.val))
    (q : Paired (Charged c) ls ys) : ∃ t : Cut,
    install false ((extractZones false x.val.val).1,ys.map plain) = some t.val.val ∧
    Strong t.val.val ∧ R5ZRenameBT.Align (R5ZRenameBT.Related (tags b) (relabel b c))
      [some 0] [some 0] id 1 x.val.val.cols.tail t.val.val.cols.tail := by
  obtain ⟨r,g,k⟩ := source_table s
  have u := real s
  have a : Paired (Repriced b c) (lifted (rebuildHead x.val.val)).2 ys := by
    rw [k];exact reprice p q (by rw [← k];exact fun _ m => R5ZTreeBT.prepared u.1 m)
  obtain ⟨y,j,_,_,_,_⟩ := lift_again u.1 q.good a.length_eq.symm
  obtain ⟨st,l⟩ := installed u.1 a j
  obtain ⟨t,rfl,z⟩ := native u st l (repriced h) (by
    rintro _ _ ⟨_,_,_,_,_,g⟩;exact R5ZRaiseNativeBT.price_bound g)
  rw [pack,g] at j
  have stx : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
    rfl
  have rel := h.values p q
  have vx : vals x.val.val = values (dropBase x.val.val) := by unfold vals;rw [stx];rfl
  rw [vx] at rel
  obtain ⟨w,m⟩ := r.again q.good rel.length_eq.symm
  have e := m.run
  have ex : zones (dropBase x.val.val) = extractZones false x.val.val := congrArg (extractZones false) stx.symm
  rw [R5ZZoneBTRun.replace,ex,j,Option.map_some] at e
  obtain rfl := Option.some.inj e
  exact ⟨t,j,z,R5ZRenameBT.align_changed r m rel⟩
end R5ZRaiseJointBT
