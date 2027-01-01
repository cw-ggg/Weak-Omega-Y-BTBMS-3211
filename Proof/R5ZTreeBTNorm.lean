import R5ZTreeBTStrip
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

variable {x : Cut} {o z : ColAddr} {i j k q : ℕ}

theorem shift_put (l : 0 < r) (b p : ℕ) (w : Layer) :
    putLayer (r+b) (raised b p) w = moved b (putLayer r p w) := by
  obtain ⟨es,v⟩ := w
  induction es generalizing r with
  | nil =>
    rw [put_nil,put_nil,moved,paintAll,paintAll,List.map_map]
    apply List.map_congr_left
    intro a _
    by_cases g : a = []
    · subst a;rfl
    rw [Function.comp_apply,paint_ne g,paint_ne g,raiseCol,movedCol,raiseCol,treeMapCol_map]
    congr 1;funext i;simp only [push,raised,shiftVal,Function.comp_apply];split_ifs <;> omega
  | cons d es ih =>
    have t : shiftVal 1 (r+b-1) = raised b ∘ shiftVal 1 (r-1) := by
      funext i;simp only [raised,shiftVal,Function.comp_apply];split_ifs <;> omega
    rw [put_cons,put_cons,show r+b+d.cols.length = r+d.cols.length+b by omega,ih (by omega),
      moved,moved,List.map_append,List.map_cons,shift,t,← treeMap_map,ker_map_cols]
    rfl

theorem moved_inj (b : ℕ) : Function.Injective (moved b) := by
  intro cs ds h
  apply Tree.node.inj (shift_inj b ?_)
  rw [ker_shift_node,ker_shift_node];exact congrArg Tree.node h

theorem moved_first (g : ∀ c ds, cs = c::ds → trigger true c = some 1) (b : ℕ) :
    ∀ c ds, moved b cs = c::ds → trigger true c = some (1+b) := by
  cases cs with
  | nil => intro _ _ e;contradiction
  | cons c cs =>
    intro a ds e;obtain rfl := (List.cons.inj e).1
    rcases trigger_iff.mp (g c cs rfl) with rfl|⟨_,rfl⟩ <;> rfl

theorem moved_high (g : ∀ a ∈ cs, stays 1 a = true) (b : ℕ) :
    ∀ a ∈ moved b cs, stays (1+b) a = true := by
  intro a m;obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
  have t := g _ k
  cases c with
  | nil => contradiction
  | cons a cs => exact decide_eq_true ((raised_mono b).monotone (show 1 ≤ a.1 from of_decide_eq_true t))

theorem Locs.blocks (u : Locs x z p w) : Blocks w := by
  refine ⟨u.1,fun e m => ?_⟩;obtain ⟨_,v,_⟩ := u.2.2.2.1 e m;exact v.block

theorem Site.read (u : Site x o p d) : join (head d) (layer d) = d ∧
    ∃ z, o.path = z.path ∧ Locs x z (o.num 0) (layer d) := by
  let b := o.num 0-1
  let z := advance o (width (head d))
  have l := u.lt
  have k : o.num 0 = 1+b := by unfold b;omega
  let ts := (follow x.val.val o).dropWhile (stays (o.num 0))
  have exit : Exit (o.num 0) ts := exit_drop _ _
  have a : follow x.val.val o = moved b d.cols.tail ++ ts := by
    have y := congrArg Tree.cols u.body
    rw [R5Z.Phys.body,Tree.cols,rem,ker_shift_node,Tree.cols] at y
    change segment _ _ = moved b d.cols.tail at y
    rw [← y,segment,List.takeWhile_append_dropWhile]
  obtain ⟨hs,e⟩ := (block_head u.block).start
  have len : width (head d) = hs.length+1 := by rw [width,e,List.length_cons]
  have h := split d;rw [e,List.cons_append] at h
  rw [← h,List.tail_cons,moved,List.map_append,List.append_assoc] at a
  have eq : (localSuffix x.val.val z).cols = moved b (low d) ++ ts := by
    rw [show z = advance (advance o 1) (moved b hs).length by
      simp [z,advance,atCol,moved,len];omega]
    exact adv_tail (bs:=moved b hs) a
  have hi := moved_high (low_high u.block) b
  have t := moved_first (cs:=low d) (fun _ _ g => low_start g) b
  rw [← k] at hi t
  obtain ⟨back,w⟩ := strip exit hi eq t
  have n : z.num 0 = width (head d)+1+b := by rw [show z = _ from rfl,num_adv];omega
  generalize peel (z.num 0) (o.num 0) (moved b (low d)) = v at back w
  rw [n,k] at back
  change putLayer _ (raised b 1) _ = _ at back
  rw [shift_put (Nat.succ_pos _) b] at back
  have a := moved_inj b back
  have f : layer d = v := by rw [layer,← a,peel_put (Nat.succ_lt_succ (pos (block_head u.block))) w.blocks]
  rw [f,join,a,split,node_cols];exact ⟨rfl,z,rfl,w⟩

theorem resolve_same (h : o.path = z.path) (l : o.num 0 < z.num 0) :
    z.resolve 0 (o.num 0) = some o :=
  (ColAddr.resolve_spec _ _ _ _).mpr ⟨.inr ⟨h,by simp [ColAddr.num,h] at l;exact l⟩,rfl⟩

theorem Site.kids (u : Site x o p d) (m : e ∈ (layer d).kids) : Found x e ∧ e < d := by
  obtain ⟨_,z,a,v⟩ := u.read
  obtain ⟨q,k,r⟩ := v.2.2.2.1 _ m
  exact ⟨⟨_,_,k⟩,u.cap k (resolve_same (a.trans r) k.lt)⟩

theorem zero_native : Native .empty := by obtain ⟨x,e⟩ := zero_exists;exact ⟨x,e.symm⟩

theorem Site.last (u : Site x o p d) (h : Strong x.val.val) : Native (layer d).val := by
  obtain ⟨_,w,g,v⟩ := u.read
  rcases v.2.1 with e|⟨z,k,t,e⟩
  · rw [e];exact zero_native
  rw [e]
  have c := ((strong_raw _).mp h).1
  have r : o.num 0 < z.num 0 := parent_lt (std_inL x.val.property).1 (k:=0) (by rw [parents,t];rfl)
  have a : R5ZSupportBT.Covers x.val.val z (o.num 0) [R5ZSupportBT.whole (pair p)] := by
    intro i b j
    cases i with
    | succ i => simp at j
    | zero =>
      obtain rfl := Option.some.inj j
      refine ⟨o,resolve_same (g.trans k) r,?_⟩
      change R5Z.Phys.raw x.val.val o = _;rw [R5Z.Phys.raw,u.col];rfl
  have y := native_bound c a ((Nat.zero_le _).trans_lt r) t (e:=(o.num 0,.empty)) rfl
    (Walk.next (i:=0) (v:=R5ZSupportBT.whole (pair p)) rfl (by
      change respond _ _ [Tree.empty] = _
      have y : R5Z.BT.pos (priceRow (o.num 0) (pair p)) [Tree.empty] = 1 := by
        change cursor ([Tree.empty,Tree.empty] : List Key) [Tree.empty] = 1;simp [cursor]
      rw [respond,R5ZSupportBT.whole];dsimp only;rw [Nat.add_zero,y];rfl) .done)
  apply (detached x.val.property t).native (x:=x) x.val.property
  have l : material (z.num 0) (after x.val.val z) ≤ x.val.val := (material_le (head_empty c)).mpr y.le
  apply le_trans _ l
  rw [value_eq,material,rooted_le,← not_lt,← shift_lt_shift 0 (z.num 0),not_lt]
  apply le_trans _ (remove_le.mp le_rfl)
  rw [shift,treeMap_map]
  have f := fix_after x.val.property (f:=shiftVal 0 (z.num 0) ∘ (· - z.num 0))
    (by intro i l;simp [shiftVal,Nat.sub_add_cancel l]) t
  unfold unport;rw [f]
  exact unport_le _ _
end R5ZTreeBT
