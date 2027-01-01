import R5ZFrontBTWindowGuard

/-! 最高口的匹配冠只向外根发出高于两裸的询问。 -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableProtectBT
open R5ZStableCrownBT R5ZStableInflate
open R5ZFrontBTGate (Provisional Shape)
open R5ZStableBT (decodeHead)
variable {D W J K V H E F : Forest} {P R T A : Stack} {s : List Key} {b : Column} {o : ColAddr}

/-- 有实际见证时，最高遍的唯一性不再需要证明每个余段都能退号。 -/
theorem shift_unique (a : RootShift s D E) (b : RootShift s D F) : E = F := by
  unfold RootShift at a b;dsimp only at a b
  split at a <;> rename_i h
  · rw [if_pos h] at b;exact a.trans b.symm
  rw [if_neg h] at b
  obtain ⟨W,V,w,v,r⟩ := a
  obtain ⟨X,U,x,u,t⟩ := b
  obtain rfl := shift_inj _ _ (w.trans x.symm)
  obtain rfl := (drop_unique _ _ _ _).unique v u
  exact (replace_unique _ _ _).unique r t

theorem top_unique (a : RootTop D E) (b : RootTop D F) : E = F := by
  have p := a.2.2
  have q := b.2.2
  cases g : pureTop 0 [] (forest D.cols.tail) <;> rw [g] at p q
  · exact p.trans q.symm
  obtain ⟨_,r,rfl⟩ := p
  obtain ⟨_,t,rfl⟩ := q
  rw [shift_unique r t]

theorem undo_closed (a : RootTop (decodeHead H) K) (off : gate H = none) :
    UndoRoot K (decodeHead H) := by
  have eq := a.2.2
  unfold gate at off
  rw [off] at eq
  change K = decodeHead H at eq
  subst K
  exact ⟨rfl,rfl,by rw [off]⟩

abbrev restBody (H : Forest) := forest (decodeHead H).cols.tail

theorem root_eq (p : Shape H) : Phys.body (decodeHead H) (R5ZFan.outer 0) = restBody H := by
  have k : ∀ c ∈ (decodeHead H).cols.tail, stays 0 c = true := by
    intro c m
    have t := p.tall c m
    cases c with
    | nil => contradiction
    | cons a c => exact decide_eq_true (Nat.zero_le a.1)
  change forest ((decodeHead H).cols.tail.takeWhile (stays 0)) = _
  have w := List.takeWhile_append_of_pos k (l₂:=[])
  rw [List.append_nil] at w
  exact congrArg forest (by simpa using w)

theorem root_fit (p : Provisional H) : Fit 1 (restBody H) := by
  rw [← root_eq p.toShape]
  refine ⟨Protect.native_body_formed p.legal.2.1 _,?_⟩
  intro P c G v
  obtain ⟨y,u,g,_⟩ := actual_place (root_stack H) (root_get H) (List.prefix_refl _) v
  have m := u.sound p.legal.1 g ([] ++ [[]] ++ P).length (by simp)
  have n := sorted_row p.legal.2.2.1 y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at m
  exact ⟨m,n⟩

/-- HistStart.native_clear 的证明只用 InL。 -/
theorem legal_clear {p x : ℕ} {a : Column} (legal : InL E) (st : StackAt E o A) (get : E.colAt o = some b)
    (eq : (Phys.body E o).cols = P ++ a::T) (first : paysFirst a p) (small : p ≤ x) :
    Clear x (A.length+1+P.length) (a::T) := by
  let S := A ++ [b] ++ P
  have sz : S.length = A.length+1+P.length := by simp [S];omega
  rw [← sz]
  intro B c H v q F m
  have sub : P ++ (forest (a::T)).cols <+: (Phys.body E o).cols := by rw [eq];exact List.prefix_refl _
  have v' := v
  rw [show S.length=(A ++ [b]).length+P.length from List.length_append] at v'
  obtain ⟨K,k,_⟩ := in_segment sub v'
  obtain ⟨y,u,g,_⟩ := actual_place st get (List.prefix_refl _) k
  rw [← List.append_assoc] at u
  obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp m
  have paid : (parents E y)[i]? = some q := by
    rw [← parent_row,same_native g rfl,PhysBT.parent,priceRow,List.getElem?_map,r];rfl
  have hd : (B ++ [c]).head? = some a := by
    rcases v.cases' with ⟨R,f,_⟩|⟨R,d,U,z,G,W,f,_,_,rfl⟩
    · cases B <;> exact congrArg List.head? f.symm
    cases R <;> exact congrArg List.head? f.symm
  by_cases le : S.length ≤ q
  · exact .inr le
  left
  cases B with
  | nil =>
    obtain rfl := Option.some.inj hd
    have h : (parents E y)[0]? = some p := by rw [← parent_row,same_native g rfl];exact (first_parent _).mpr first
    exact (parent_order legal h paid (Nat.zero_le _)).trans small
  | cons d B =>
    obtain rfl := Option.some.inj hd
    obtain ⟨w,res,t⟩ := u.slot S.length (by change S.length < (S ++ _).length;simp)
    change (S ++ _)[S.length]? = _ at t
    rw [List.getElem?_append_right le_rfl,Nat.sub_self] at t
    have z : cutStart E y (i+1) = q := by simp [cutStart,paid]
    obtain ⟨j,f,l⟩ := Phys.span (W := []) legal (Nat.succ_pos i)
      (List.getElem?_eq_some_iff.mp paid).1 (by rw [z]) (lt_of_not_ge le) res
    rw [← parent_row,same_native t.symm rfl,first_parent] at f
    exact l.trans ((Option.some.inj (f.symm.trans first)).trans_le small)

theorem root_top (p : Provisional H) : ∃! E, RootTop (decodeHead H) E := by
  have b : Borders 0 (restBody H) := by
    rw [←root_eq p.toShape]
    exact fun _ _ _ e _ f l => legal_clear p.legal (root_stack H) (root_get H) e f l
  cases m : gate H with
  | none =>
    exact ⟨_,⟨rfl,rfl,by unfold gate at m;rw [m]⟩,fun _ y => by
      have u := y.2.2;unfold gate at m;rw [m] at u;exact u⟩
  | some s =>
    obtain ⟨J,q,_⟩ := root_shift_unique b (root_fit p).1 s
    have t : RootTop (decodeHead H) (forest ([]::J.cols)) :=
      ⟨rfl,rfl,by unfold gate at m;rw [m];exact ⟨_,q,rfl⟩⟩
    exact ⟨_,t,fun _ a => top_unique a t⟩

theorem bill_exit (p : Provisional H) (k : KeyOK 0 s)
    (r : o.resolve 0 0 = some (R5ZFan.outer 0)) (v : Phys.row (decodeHead H) o = bill 0 s) :
    Phys.body (decodeHead H) o ≤ shift 0 (o.num 0-0) (restBody H) := by
  let E := decodeHead H
  have pos : 0 < s.length := List.length_pos_iff.mpr (fun e => List.not_lt_nil _ (e ▸ k.2.1))
  have y : (raw E o).length = s.length := by
    simpa only [Phys.row,priceRow,bill,List.length_map] using congrArg List.length v
  have par : (parents E o).length = s.length := by
    simp only [parents,List.length_map];exact y
  have pay : (parents E o)[s.length-1]? = some 0 := by
    rw [← parent_row,v]
    simpa [PhysBT.parent] using bill_at 0 s [] (i:=s.length-1) (by omega)
  have q : query E o s.length = s := by
    unfold query;rw [v,keys_bill,cutQuery,List.take_length,nu_of_noninc k.1]
  have up : IsUpward E o s.length 0 := by
    apply isUpward_iff_parents_D7.mpr
    refine ⟨mem_colAddrs_of_parents pay,par.ge,?_⟩
    intro j e;rw [List.getElem?_eq_none par.le] at e;contradiction
  have a : Along E o s.length 0 := by
    have z : cutStart E o s.length = 0 := by
      rw [←Nat.sub_add_cancel pos]
      simp [cutStart,pay]
    unfold Along;rw [z];exact .refl
  have nl : ¬ R5ZFrontBTGate.Low 0 (query E o s.length) := by
    rw [q];rintro ⟨_,eq|eq⟩
    · exact k.2.1.not_ge (eq.le.trans (List.cons_le_cons _ (nil_le_list _)))
    exact k.2.1.not_ge eq.le
  have b := p.checked up (fun e => (pos.ne' e).elim) a r nl
  have z : after E o ≤ shift 0 (o.num 0-0) (after E (R5ZFan.outer 0)) := by
    rw [suffix,suffix,List.drop_of_length_le y.le,ker_shift_node,List.map_cons] at b
    rw [show raw (decodeHead H) (R5ZFan.outer 0) = [] by rfl,List.drop_nil] at b
    rw [after,after,ker_shift_node];exact R5ZSupportBT.rooted_le.mp b
  rw [←root_eq p.toShape,Phys.body,Phys.body,ker_shift_node,board_le,show (R5ZFan.outer 0).num 0 = 0 from rfl,←segment_shift (show 0 ≤ o.num 0 by omega)]
  rw [after,after,ker_shift_node,board_le] at z
  exact segment_mono _ z

theorem crown_bound (p : Provisional H) (k : KeyOK 0 s)
    (lay : (decodeHead H).cols.tail = P ++ History.crown 0 [] s P :: R) :
    forest (top (1+P.length) s R) ≤ shift 0 (1+P.length) (forest P) := by
  have v : Place 1 (Phys.body (decodeHead H) (R5ZFan.outer 0)) P (History.crown 0 [] s P)
      (PhysBT.body (1+P.length) R) := by rw [root_eq p.toShape,restBody,lay];exact here _ _ _ _
  obtain ⟨o,u,g,r,l⟩ := actual_place (root_stack H) (root_get H) (List.prefix_refl _) v
  have line : Phys.row (decodeHead H) o = bill 0 s := by
    rw [←u.equation g,List.length_append];exact root_price k P
  have b := l.trans (bill_exit p k r line)
  rw [←u.len,List.length_append,Nat.sub_zero] at b
  exact cut_raw (by simp [Earlier]) (by simp [priceRow,tokens,Noninc]) k (root_fit p).2 lay
    ((forest_prefix (D:=forest (top _ _ _)) (high_prefix _ _ _)).trans b)

theorem open_key (g : gate H = some s) : KeyOK 0 s := by
  obtain ⟨_,l,a,n,_,rfl,y,_⟩ := pure_data g
  refine ⟨?_,l,?_⟩
  · exact List.pairwise_replicate.mpr (.inr le_rfl)
  intro v m
  rw [(List.mem_replicate.mp m).2,(of_decide_eq_true (show decide _ = true from y)).2,
    ←early_represented,early,decide_eq_true_eq]
  exact moved_pure _ _ _

/- 沿 StableCrownBT 的 Bound 和 Undo 退号，用 crown_bound 替代标准原件出口。 -/
theorem match_bound (p : Provisional H)
    (k : KeyOK 0 s) (lay : (decodeHead H).cols.tail = P ++ (shift 1 P.length W).cols)
    (head : W.cols = headColumn 0 1 [] s :: T) :
    forest (top 1 s T) ≤ shift 0 1 (forest P) := by
  rw [PhysBT.shift_cols,head,List.map_cons,crown_shift (by simp [Earlier]) k.2.2] at lay
  have b := crown_bound p k lay
  have y := high_part (scanShift (w:=1) (by
    intro a m; obtain ⟨X,t⟩ := k.2.2 a m
    exact ⟨shift 0 1 X,by rw [t,relKey_shift 0 1 1 0 le_rfl,kappa_fix _ _ _ _ le_rfl]⟩)
    le_rfl (scanned 1 s T) P.length) ((show top 1 s T <+: T from (read_high _ _ _ _).1).map (move 1 P.length))
  have g := gap_comp (x:=0) (u:=1) (z:=1) P.length (by decide) le_rfl (forest P)
  rw [Nat.sub_zero,Nat.sub_zero] at g
  rw [← g] at b
  apply le_of_not_gt
  intro gt
  have r := (shift_lt_shift 1 P.length).mpr gt
  rw [Phys.shift_cols 1 P.length] at r
  exact r.not_ge ((forest_prefix (D:=forest (List.map (move 1 P.length) (top 1 s T))) (H:=forest (top (1+P.length) s (T.map (move 1 P.length)))) y).trans b)

theorem match_read (p : Provisional H)
    (k : KeyOK 0 s) (e : P = top 0 s (decodeHead H).cols.tail)
    (lay : (decodeHead H).cols.tail = P ++ (shift 1 P.length W).cols)
    (drop : Drops 0 s 2 (shift 0 1 (forest P)) V) (sup : Suppressed s V W) :
    ∃ T, W.cols = headColumn 0 1 [] s :: T ∧ V < PhysBT.body 1 T ∧
      V ≤ forest (top 1 s T) ∧ forest (top 1 s T) ≤ shift 0 1 (forest P) ∧
      project 0 (forest (top 1 s T)) = forest P := by
  obtain ⟨c,T,head,_,gt⟩ := sup
  have ft := root_fit p
  unfold restBody at ft
  have low := first_low (D:=forest (decodeHead H).cols.tail) k ft e lay head
  rw [compare_rows 1] at gt
  obtain ⟨eq,r⟩ := gt.resolve_left ((price_le 1 _ _).mp low).not_gt
  obtain rfl := (price_eq _ _ _).mp eq
  have y := match_bound p k lay head
  obtain ⟨fit,tail⟩ := suffix_fit (D:=forest (decodeHead H).cols.tail) ft lay
  have sc : Scanned 0 s P := by rw [e];exact scanned _ _ _
  obtain ⟨n,b⟩ := trial k fit sc drop
  rw [← unpack W,head] at tail
  change forest V.cols < forest (PhysBT.body 1 T).cols at r
  rw [unpack,unpack] at r
  have m := trim_trial (fit_cons.mp tail).2 (rows_band n.2 b) r.le
  exact ⟨_,head,r,m,y,le_antisymm ((project_le _ _ _).mpr y)
    (drop.landing.cancel.symm.trans_le (project_mono _ m))⟩

theorem idle_back (p : Provisional H)
    (gate : pureTop 0 [] (forest (decodeHead H).cols.tail) = some s)
    (e : top 0 s (decodeHead H).cols.tail = []) :
    UndoShift s (forest (decodeHead H).cols.tail) (forest (decodeHead H).cols.tail) := by
  refine ⟨e,?_⟩
  split
  · rename_i hit
    obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp hit
    have y := crown_bound p (open_key gate) (P:=[]) (R:=T) t
    have r := (project_le 0 _ (forest [])).mpr y
    have off : project 0 (forest (top 1 s T)) = Tree.empty := le_antisymm r (empty_le_D3 _)
    dsimp only
    rw [t,List.tail_cons,if_pos off]
  rfl

theorem shift_inverse (p : Provisional H) (g : gate H = some s)
    (step : RootShift s (restBody H) J) :
    pureTop 0 [] J = some s ∧ UndoShift s J (restBody H) := by
  have k := open_key g
  have fit := root_fit p
  simp only [RootShift,restBody,show (forest (decodeHead H).cols.tail).cols = (decodeHead H).cols.tail from rfl] at step
  split at step
  · rename_i e;subst J;exact ⟨g,idle_back p g e⟩
  rename_i ne
  obtain ⟨W,V,w,drop,v⟩ := step
  let P := top 0 s (decodeHead H).cols.tail
  have lay : (decodeHead H).cols.tail = P ++ (shift 1 P.length W).cols := by
    rw [w];exact (divide _ _ _).symm
  obtain ⟨pre,tail⟩ := suffix_fit (D:=restBody H) fit lay
  have empty : rest (priceRow 0 []) s = [] := by simp [rest,priceRow]
  rcases v with ⟨sup,rfl⟩|⟨_,rfl⟩
  · obtain ⟨T,t,lt,_,_,pr⟩ := match_read p k rfl lay drop sup
    refine ⟨pure_crown g empty k t,by rw [t,stop_root k],?_⟩
    dsimp only
    rw [t,List.head?_cons,if_pos rfl,List.tail_cons,pr,
      if_neg (show forest P ≠ Tree.empty from fun y => ne (Tree.node.inj y))]
    exact ⟨V,J,drop,by rw [if_neg lt.ne],congrArg forest lay⟩
  obtain ⟨_,sc⟩ := trial k pre (scanned _ _ _) drop
  exact ⟨pure_crown g empty k rfl,insert_undo k tail sc drop ne lay rfl⟩

theorem root_inverse (p : Provisional H) (step : RootTop (decodeHead H) J) :
    UndoRoot J (decodeHead H) := by
  cases g : gate H with
  | none => exact undo_closed step g
  | some s =>
    have act := step.2.2
    unfold gate at g
    rw [g] at act
    obtain ⟨G,v,rfl⟩ := act
    obtain ⟨a,b⟩ := shift_inverse p g v
    refine ⟨rfl,rfl,?_⟩
    rw [show (forest ([] :: G.cols)).cols.tail = G.cols from rfl,unpack,a]
    exact ⟨_,b,rfl⟩

theorem root_roundtrip (p : Provisional H) : ∃! J, RootTop (decodeHead H) J ∧
    ∀ E, UndoRoot J E ↔ E = decodeHead H := by
  obtain ⟨J,t,u⟩ := root_top p
  have b := root_inverse p t
  exact ⟨_,⟨t,fun _ => ⟨fun a => undo_unique a b,by rintro rfl;exact b⟩⟩,fun _ a => u _ a.1⟩
end R5ZFrontBTWindow
