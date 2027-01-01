import R5ZRaiseNativeBTKeep
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (cursorAt past past_num past_cols next_cols)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

open R5WReselectReview (Cut)

/-- 各个新单裸所在的独立分量都受同一份实际价控制。 -/
theorem zone_material {x : Cut} (s : Strong F) (lt : x.val.val < F)
    (l : p < r) (pre : paintAll r p x.val.val.cols = bs ++ bare p :: cs) (exit : Exit p ds) :
    material (r+bs.length) (.node (cs ++ ds)) ≤ F := by
  obtain ⟨a,k,v,t,e,h⟩ := component l pre
  rw [e,List.append_assoc]
  have low : t ++ ds = [] ∨ ∃ c us, t ++ ds = c::us ∧ stays (r+bs.length) c = false := by
    rcases h with rfl|⟨z,rfl⟩
    · rw [List.nil_append]
      cases ds with
      | nil => exact .inl rfl
      | cons C ds =>
        refine .inr ⟨C,ds,rfl,?_⟩
        cases C with
        | nil => rfl
        | cons e =>
          have j := exit e.1 rfl
          exact decide_eq_false (by omega : ¬ r+bs.length ≤ e.1)
    exact .inr ⟨bare p,_,rfl,decide_eq_false (by omega : ¬ r+bs.length ≤ p)⟩
  have z := (piece_bounds k low).2
  have g : a.val.val < F := lt_of_le_of_lt (le_of_not_gt (fun t => v.not_gt ((R5TriProbe.compare _ _).mpr t))) lt
  apply z.trans
  apply le_of_not_gt
  intro b
  exact g.not_ge (R5ZPaste.prefix_le (prefix_sandwich k g.le b.le (List.prefix_refl _) s))

theorem zone_bound {x : Cut} (s : Strong F) (lt : x.val.val < F)
    (l : p < z.num 0) (y : (localSuffix F z).cols = paintAll (z.num 0) p x.val.val.cols ++ ds)
    (exit : Exit p ds) (m : x.val.val.cols[j]? = some []) :
    material ((past z j).num 0) (.node (follow F (past z j))) ≤ F := by
  let xs := paintAll (z.num 0) p x.val.val.cols
  have u : xs[j]? = some (bare p) := by unfold xs;rw [paintAll,List.getElem?_map,m];rfl
  obtain ⟨a,b⟩ := List.getElem?_eq_some_iff.mp u
  have eq : xs = xs.take j ++ bare p :: xs.drop (j+1) := by
    conv_lhs => rw [← List.take_append_drop j xs,List.drop_eq_getElem_cons a,b]
  have q := zone_material s lt l eq exit
  rw [List.length_take,min_eq_left a.le] at q
  have f : follow F (past z j) = xs.drop (j+1) ++ ds := by
    apply next_cols (C:=bare p)
    rw [past_cols,y,List.drop_append_of_le_length (show j ≤ xs.length from a.le),List.drop_eq_getElem_cons a,b];rfl
  rw [past_num,f];exact q

theorem bare_bound (first : F.colAt (outer 0) = some [])
    (e : F.colAt z = some (bare p)) (q : material (z.num 0) (.node (follow F z)) ≤ F)
    (up : IsUpward F z k 0) (r : z.resolve 0 0 = some w) :
    suffix F z k ≤ shift 0 (z.num 0-0) (suffix F w (cursorAt F z w k)) := by
  obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
  have h := up_end up;rw [parents,e] at h
  obtain rfl : k = 1 := h
  have x : F.cols.head? = some [] := by rw [List.head?_eq_getElem?];exact first
  have b := (material_le x).mp q
  have g : follow F (outer 0) = F.cols.tail := by rw [← List.drop_one];rfl
  rw [suffix,suffix,R5Z.Phys.raw,R5Z.Phys.raw,e,first,Option.getD_some,Option.getD_some,
    List.drop_nil,g,Nat.sub_zero,ker_shift_node,List.map_cons,board_le]
  rw [ker_shift_node,board_le] at b
  exact List.cons_le_cons _ b
end R5ZRaiseNativeBT
