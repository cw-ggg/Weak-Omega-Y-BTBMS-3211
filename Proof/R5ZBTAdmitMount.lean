import R5ZBTAdmitRead
import R5ZBTZoneRead
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

open R5ZBTZone R5Series.Figure.Gate
open R5Series.Figure.Gate.Fall (powerB)
open R5TriProbe (R)
open R5Global.Ordinary (Clean)

theorem root_exists : ∃ a : Cut, a.val.val = rootBT ∧ Strong a.val.val := by
  obtain ⟨a,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
  exact ⟨a,unit.mpr e,(strong_raw _).mpr ((strong a).mpr (.inl e))⟩

theorem primary_mount (F : Forest) : primary (R5ZBTZone.mount F) = powerB rootBT F := by
  have t : Tree.node (embed 2 F) = shift 0 1 (.node ((shift 0 1 F).cols.map (fill 0))) := by
    rw [embed,ker_shift_node,← node_cols F,ker_shift_node,ker_shift_node,Tree.cols,Tree.cols,
      List.map_map,List.map_map,List.map_map]
    congr 2
    funext c
    cases c with
    | nil => rfl
    | cons e cs =>
      rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,fill,
        if_neg (by simp [treeMapCol_eq_map]),fill,if_neg (by simp [treeMapCol_eq_map]),treeMapCol_map];rfl
  change rooted (removeBase 1 (.node (embed 2 F))) = _
  rw [t,remove_shift];rfl

theorem power_low (p : 0 < R x) : powerB rootBT x.val.val < double rootBT := by
  obtain ⟨cs,e⟩ := R5ZFan.start p
  change (Tree.node ([] :: (shift 0 1 x.val.val).cols.map (fill 0)) : Forest) < .node [[],doubleRoot]
  rw [← node_cols x.val.val,e,ker_shift_node,Tree.cols,List.map_cons,List.map_cons,board_lt]
  exact List.Lex.cons (List.Lex.rel (List.Lex.cons List.Lex.nil))

theorem native_primary (p : 0 < R x) (l : x.val.val ≤ primary (R5ZBTZone.mount x.val.val)) :
    Native (primary (R5ZBTZone.mount x.val.val)) := by
  obtain ⟨a,e,s⟩ := root_exists
  obtain ⟨y,f,g,_⟩ := successor s
  rw [primary_mount] at l ⊢
  have t := (R5TriProbe.compare x y).mpr (l.trans_lt (by rw [← f,e];exact power_low p))
  rw [g] at t
  obtain ⟨v,h,_⟩ := attach ((strong_raw _).mp s) t
  exact ⟨v,by rw [← e];exact h⟩

theorem extra_native (h : Clean x) : Native (extra x.val.val) := by
  obtain ⟨a,t⟩ := R5Global.Ordinary.clean_room h
  refine ⟨a,R4Validity.enc_injective ?_⟩
  rw [extra,R4Validity.enc_snoc,node_cols,(col_low _).mpr rfl]
  exact t.extra.symm

theorem old_last {cs rs : List Column} (l : 2 ≤ n) :
    removeBase n (.node ((shift 0 n (.node cs)).cols ++ bare 1 :: rs)) = .node (cs ++ [lowRoot]) := by
  apply le_antisymm
  · rw [remove_le,ker_shift_node,ker_shift_node,Tree.cols,List.map_append,board_le,List.map_singleton]
    apply le_of_lt;apply prepend_columns
    apply List.Lex.rel;apply List.Lex.rel;apply Prod.Lex.lt_iff.mpr
    left;change 1 < shiftVal 0 n 0;simp [shiftVal];omega
  let F := Tree.node ((shift 0 n (.node cs)).cols ++ bare 1 :: rs)
  let T := removeBase n F
  have b : F ≤ shift 0 n T := remove_le.mp (le_refl T)
  by_contra! r
  have y : T < Tree.node (cs ++ [lowRoot]) := r
  have z := (shift_lt_shift 0 n).mpr y
  rw [← node_cols T,ker_shift_node,ker_shift_node,board_lt,List.map_append] at z
  unfold F at b
  rw [← node_cols T,ker_shift_node,ker_shift_node,Tree.cols,board_le] at b
  have e := (show board (cs.map (Tree.mapCol (shiftVal 0 n))) ≤ _ from
    le_of_not_gt ((List.prefix_append _ (bare 1::rs)).map tokens).le).trans b
  obtain ⟨us,w,v⟩ := board_interval e z
  rw [w,← board_le,app_le] at b
  have t : cs <+: T.cols := by
    have k (X Y : Forest) (h : shift 0 n X = shift 0 n Y) : X = Y :=
      StrictMono.injective (f:=shift 0 n) (fun _ _ z => (shift_lt_shift _ _).mpr z) h
    refine ⟨T.cols.drop cs.length,?_⟩
    apply Tree.node.inj;apply k
    rw [ker_shift_node,ker_shift_node,List.map_append,List.map_drop,w]
    have f : (cs.map (Tree.mapCol (shiftVal 0 n))).length = cs.length := by simp
    rw [List.drop_left' f]
  obtain ⟨us',e'⟩ := t
  rw [← e',List.map_append] at w
  obtain rfl := List.append_cancel_left w
  rw [← node_cols T,← e',← not_le,app_le,not_le,board_lt] at y
  rw [board_le] at b
  cases us' with
  | nil => exact (List.nil_lt_cons _ _).not_ge b
  | cons c cs =>
    have lt : tokens c < tokens lowRoot := (List.cons_lt_cons_iff.mp
      (show tokens c :: board cs < tokens lowRoot :: [] from y)).resolve_right
        fun k => List.not_lt_nil _ k.2
    have sm : tokens lowRoot < tokens doubleRoot := List.Lex.cons List.Lex.nil
    rcases shortest (lt.trans sm).le with rfl|rfl|rfl
    · exact b.not_gt (List.Lex.rel List.Lex.nil)
    · exact lt_irrefl _ lt
    exact lt_asymm sm lt

theorem interior_native {rs : List Column} (h : Clean x) (l : 2 ≤ n)
    (t : rs = [] ∨ ∃ u, rs = bare 1 :: u) :
    Native (material n (.node (interior n x.val.val ++ rs))) := by
  rcases t with rfl|⟨u,rfl⟩
  · rw [interior,List.append_nil,node_cols,material,remove_shift,root_tail (head_empty h)]
    exact ⟨x,rfl⟩
  rw [material,interior,old_last l,rooted,Tree.cols,← List.cons_append]
  have e := root_tail (head_empty h)
  change Tree.node ([] :: x.val.val.cols.tail) = _ at e
  rw [show [] :: x.val.val.cols.tail = x.val.val.cols from congrArg Tree.cols e]
  exact extra_native h

theorem mount_best (x : Cut) : Native (best (R5ZBTZone.mount x.val.val)) := by
  obtain ⟨a,e,_⟩ := root_exists
  rcases (show 0 ≤ R x from bot_le).eq_or_lt with f|p
  · rw [empty.mpr f.symm];exact ⟨a,e.symm⟩
  let d := R5ZBTZone.mount x.val.val
  rcases best_cases d with h|⟨m,b,paid,h⟩
  · exact ⟨a,h.trans e.symm⟩
  rcases peel (G:=.node (embed 2 x.val.val)) (c:=doubleRoot) b
      (by simp [doubleRoot,lowRoot]) with rfl|⟨w,k,rfl⟩
  · change best (R5ZBTZone.mount x.val.val) = primary (R5ZBTZone.mount x.val.val) at h
    rw [h];exact native_primary p ((mounted_best p).trans_eq h)
  obtain ⟨bs,cs,g,rfl⟩ := paid_root k (mount_protected _) paid
  obtain ⟨v,c,_,t,r,j⟩ := at_root (x:=x) (r:=2) le_rfl g
  change best d = material (([whole doubleRoot] ++ bs.map whole).length+1) (.node cs) at h
  rw [List.length_append,List.length_map,show [whole doubleRoot].length + bs.length+1 =
    2+bs.length by simp;omega,r] at h
  change Native (best d)
  rw [h];exact interior_native c (by omega) j

theorem mount_image {ws : List Forest} (n : ws ≠ []) (h : ∀ d ∈ ws, Mounted d) :
    Image ws ↔ Desc ws ∧ LeafTest Occurs ws := by
  apply mounted_image n h
  intro d m
  obtain ⟨a,_,l,rfl⟩ := h d m
  exact pasting (mounted_supplied l)
end R5ZBTAdmit
