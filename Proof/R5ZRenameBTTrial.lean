import R5ZRenameBTFinite

/-! 相对试验只看单空根下的合法性和向保留正父付款的局部后缀。 -/
set_option maxHeartbeats 1900000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTAdmit
open R5WReselectReview (Cut)
variable {A d E : Forest} {a o c : ColAddr} {k p i : ℕ} {x y : Cut}

theorem move_suffix (A : Forest) (m : a ∈ d.colAddrs) (k : ℕ) :
    suffix (adjoin A d) (spot A a) k = shift 1 (off A) (suffix d a k) := by
  have g := after_spot A m
  rw [after,after,ker_shift_node] at g
  rw [suffix,spot_raw,treeMapCol_eq_map,← List.map_drop,← treeMapCol_eq_map,suffix,ker_shift_node,
    List.map_cons,Tree.node.inj g]

theorem moved_cursor (h : Present A) (d : Forest) (a o : ColAddr) (k : ℕ) :
    pos (row (adjoin A d) (spot A o)) (query (adjoin A d) (spot A a) k) =
    pos (localRow d o) (due d a k) := by
  rw [pos,spot_keys h,spot_query h,changeQ,changeQ,cursor_map (kappa_strictMono _ _ _)]
  rfl

def TestAt (d : Forest) (a o : ColAddr) (k i : ℕ) :=
  suffix d a k < shift (i+1) (a.num 0-i) (suffix d o (pos (localRow d o) (due d a k)))

theorem test_at (h : Present A) (m : a ∈ d.colAddrs) (e : a.resolve 0 i = some o) :
    TestAt d a o k i ↔
    suffix (adjoin A d) (spot A a) k < shift (ren A (i+1)) ((spot A a).num 0-ren A (i+1))
      (suffix (adjoin A d) (spot A o) (pos (row (adjoin A d) (spot A o))
        (query (adjoin A d) (spot A a) k))) := by
  have u := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp e).1
  have g (G : Forest) : shift (ren A (i+1)) ((spot A a).num 0-ren A (i+1)) (shift 1 (off A) G) =
      shift 1 (off A) (shift (i+1) (a.num 0-i) G) := by
    rw [pos_num h,show ren A (i+1) = i+1+off A from rfl,shift,shift,shift,shift,treeMap_map,treeMap_map]
    congr 1;funext n;simp only [shiftVal,Function.comp_apply];split_ifs <;> omega
  rw [moved_cursor h,move_suffix A m,move_suffix A u,g,shift_lt_shift];rfl

def Interior (d : Forest) := ∀ {a o : ColAddr} {k i : ℕ},
  Up rootBT d a k (i+1) → InLevel (spot rootBT a) k (ren rootBT (i+1)) →
  Chain d a (due d a k) (R5ZBTAdmit.start d a k) (i+1) → a.resolve 0 i = some o → TestAt d a o k i

theorem start_legal (u : Supplied d) : InL (adjoin rootBT d) := by
  obtain ⟨a,e,s⟩ := root_exists
  rw [← e];exact valid s u

theorem interior (u : Supplied d) : Interior d := by
  intro a o k i b l t r
  obtain ⟨_,x,y,e⟩ := R5ZPaste.supplied_iff.mp u
  have h := positive e.1
  obtain ⟨m,w,_⟩ := isUpward_iff_parents_D7.mp b
  have q := (spot_mem _ _ _).mp m
  have g := level_transfer (A:=rootBT) (by decide) h b (condI_litCap_D7 (start_legal u).2.1 m w l)
  have z : a.num 0 = 0 → k ≠ 0 := by have := ColAddr.resolve_lt r;omega
  apply (test_at h q r).mpr
  exact native_cut (original e) (up_transfer _ b) g (raise_along h z t) (by rw [ren_pos h];exact spot_resolve _ r)

theorem moved_legal (s : Strong x.val.val) (p : DoubleBlock d) (b : InL (adjoin rootBT d)) :
    InL (adjoin x.val.val d) := by
  have v := std_inL x.val.property
  have h := positive s
  have g : Present rootBT := by decide
  exact ⟨transferV h g v.1 b.1,transferI h g v.2.1 b.2.1,transferH _ v.2.2.1 b.2.2.1,
    transferA s p g b,transferS h g v.2.2.2.2 b.2.2.2.2⟩
end R5ZRenameBT
