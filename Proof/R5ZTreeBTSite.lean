import R5ZTreeBTSyntax
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

variable {E F : Forest} {x y : Cut} {o z : ColAddr} {q i j : ℕ} {π : List (ℕ × ℕ)}

abbrev rem (r : ℕ) (d : Forest) := shift 1 (r-1) (.node d.cols.tail)

structure Site (x : Cut) (o : ColAddr) (p : ℕ) (d : Forest) : Prop where
  block : DoubleBlock d
  col : x.val.val.colAt o = some (pair p)
  body : R5Z.Phys.body x.val.val o = rem (o.num 0) d

abbrev Found (x : Cut) (d : Forest) := ∃ o p, Site x o p d

theorem Site.lt (v : Site x o p d) : p < o.num 0 :=
  parent_lt (std_inL x.val.property).1 (k:=0) (by rw [parents,v.col];rfl)

theorem rem_lt {j : ℕ} (g : 0 < r) (l : r ≤ j) (u : DoubleBlock d) (w : DoubleBlock e) :
    rem j d < shift r (j-r) (rem r e) ↔ d < e := by
  have f : shiftVal r (j-r) ∘ shiftVal 1 (r-1) = shiftVal 1 (j-1) := by
    funext a;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
  have k : shift r (j-r) (rem r e) = rem j e := by unfold rem shift;rw [treeMap_map,f]
  obtain ⟨cs,t⟩ := u.start
  obtain ⟨ds,a⟩ := w.start
  rw [k,rem,rem,shift_lt_shift,← node_cols d,← node_cols e,Tree.cols,Tree.cols,t,a,
    List.tail_cons,List.tail_cons,board_lt,board_lt]
  simp [board]

theorem Site.cap (u : Site x o p d) (v : Site x z (o.num 0) e)
    (g : z.resolve 0 (o.num 0) = some o) : e < d := by
  let E := x.val.val
  have a : parents E z = [o.num 0,0] := by rw [parents,v.col];rfl
  have w : IsUpward E z 1 (o.num 0) := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents (k:=0) (q:=o.num 0) (by rw [a];rfl),by rw [a];simp,
      fun k h => (Option.some.inj (show some k = some 0 by rw [a] at h;exact h.symm)).trans_lt
        ((Nat.zero_le _).trans_lt u.lt)⟩
  have q : query E z 1 = unitQ := by rw [query,R5Z.Phys.row,R5Z.Phys.raw,v.col];rfl
  have b := native_body x.val.property (by rw [q];exact List.cons_ne_nil _ _) w
    (by rw [cutStart,if_neg (by decide),a];exact .refl) g (by
      rw [q,rest,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,v.col,R5Z.Phys.raw,u.col]
      change [(0,Tree.empty)] = ([(p,Tree.empty),(0,Tree.empty)] : Row Key).drop
        (cursor [Tree.empty,Tree.empty] unitQ)
      simp [cursor,unitQ,cursor_nil_right])
  rw [v.body,u.body] at b
  exact (rem_lt ((Nat.zero_le _).trans_lt u.lt) v.lt.le v.block u.block).mp b

theorem Site.le (u : Site x o p d) (v : Site x z p e) (g : z.resolve 0 (o.num 0) = some o)
    (path : R5Z.Phys.Base x.val.val z (z.num 0-1) (o.num 0)) : e ≤ d := by
  let E := x.val.val
  have a : parents E z = [p,0] := by rw [parents,v.col];rfl
  have first : (parents E z)[0]? = some p := by rw [a];rfl
  have w : IsUpward E z 0 (o.num 0) := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents first,Nat.zero_le _,fun _ h => (Option.some.inj (h.symm.trans first)).trans_lt u.lt⟩
  have t := strict_exit x.val.property w (first_level (std_inL x.val.property).2.1 first u.lt.le)
    (by simpa [Along,cutStart,cutQuery_zero] using path) g
  have eq : (R5Z.Phys.row E z).drop 0 = rest (R5Z.Phys.row E o) (query E z 0) := by
    simp only [rest,query,cutQuery_zero,R5Z.BT.pos,cursor_nil_right,List.drop_zero]
    rw [R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,v.col,R5Z.Phys.raw,u.col];rfl
  have l := (ColAddr.resolve_lt g).le
  have k := body_mono l (t.resolve_left (congrArg tokens eq).ge.not_gt).2
  rw [v.body,u.body] at k
  rcases k.eq_or_lt with eq|k
  · have y : shift (o.num 0) (z.num 0-o.num 0) (rem (o.num 0) d) = rem (z.num 0) d := by
      have h := u.lt
      unfold rem shift;rw [treeMap_map];congr 1
      funext i;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
    rw [y] at eq
    apply le_of_not_gt;intro w
    have f := (rem_lt ((Nat.zero_le _).trans_lt u.lt) l u.block v.block).mpr w
    rw [← eq] at f
    exact (lt_irrefl _ ((rem_lt ((Nat.zero_le _).trans_lt u.lt) l v.block v.block).mp f))
  exact ((rem_lt ((Nat.zero_le _).trans_lt u.lt) l v.block u.block).mp k).le

theorem found (u : Supplied d) : ∃ x, Strong x.val.val ∧ Found x d := by
  obtain ⟨b,x,y,g⟩ := R5ZPaste.supplied_iff.mp u
  let r := x.val.val.cols.length
  have t : 0 < r := R5ZBTAdmit.positive g.1
  refine ⟨y,g.2.1.1,outer r,0,b,(installed_stripe g b).2.1,?_⟩
  obtain ⟨cs,a⟩ := b.start
  have eq : follow y.val.val (outer r) = (rem r d).cols := by
    change y.val.val.cols.drop (r+1) = _
    rw [g.2.2,adjoin,Tree.cols,← node_cols d,a,ker_shift_node,Tree.cols,List.map_cons,← List.drop_drop,
      List.drop_left,List.drop_succ_cons,List.drop_zero,rem,Tree.cols,List.tail_cons,ker_shift_node];rfl
  have a := high_shift (p:=r-1) (r:=r) (by omega) b
  rw [Nat.sub_add_cancel t] at a
  rw [R5Z.Phys.body,eq,outer_num,complete a,node_cols]

theorem previous (std : IsStd E) (m : z ∈ E.colAddrs) (g : o.path = z.path) (h : o.col < z.col)
    (high : ∀ a ∈ (follow E o).take (z.col-(o.col+1)), stays (o.num 0) a = true) :
    R5Z.Phys.Base E z (z.num 0-1) (o.num 0) := by
  have l : o.num 0 < z.num 0 := ColAddr.resolve_lt ((ColAddr.resolve_spec 0 z o (o.num 0)).mpr
    ⟨.inr ⟨g,h⟩,rfl⟩)
  have e : z.num 0-1 = o.num 0 + (z.col-(o.col+1)) := by simp [ColAddr.num,g];omega
  have ok := std_inL std
  have a : ∀ k ≤ z.col-(o.col+1), R5Z.Phys.Base E z (o.num 0+k) (o.num 0) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v
      cases k with
      | zero => exact .refl
      | succ k =>
        let c := atCol o.path (o.col+1+k)
        have y : z.resolve 0 (o.num 0+(k+1)) = some c :=
          (ColAddr.resolve_spec _ _ _ _).mpr ⟨.inr ⟨g,by change o.col+1+k < z.col;omega⟩,
            by simp [ColAddr.num,c];omega⟩
        have t : c ∈ E.colAddrs → ∃ q, (parents E c)[0]? = some q ∧ o.num 0 ≤ q := by
          intro m
          obtain ⟨b,f⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
          have u : b ∈ (follow E o).take (z.col-(o.col+1)) := by
            apply List.mem_of_getElem? (i:=k)
            rw [List.getElem?_take_of_lt v,follow,List.getElem?_drop]
            rw [Tree.colAt] at f;obtain ⟨F,j,a⟩ := Option.bind_eq_some_iff.mp f
            change E.forestAt o.path = some F at j;rw [j];exact a
          have w := high _ u
          cases b with
          | nil => contradiction
          | cons t bs => exact ⟨t.1,by rw [parents,f];rfl,of_decide_eq_true w⟩
        obtain ⟨q,j,w⟩ := t (mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp y).1)
        have low := (parent_lt ok.1 j).trans_eq (ColAddr.resolve_num y)
        apply (g_base ok y j).trans
        exact (Nat.add_sub_of_le w) ▸ ih (q-o.num 0) (by omega) (by omega)
  rw [e];exact a _ le_rfl
end R5ZTreeBT
