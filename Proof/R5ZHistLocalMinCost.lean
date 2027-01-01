import R5ZHistLocalLimit
/-! 最低列在供价者以前的累计上限。只新增双裸价和给紧前根的首段。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem each_next (lt : x < z) (u : Each x z c Q) (f : two ≤ Q) (n : nextMin z c = some a) :
    Each x (z+1) a Q := by
  intro i pay
  let W := due (priceRow (z+1) a) i
  by_contra! big
  have b : two < W := f.trans_lt big
  obtain ⟨v,m,_⟩ := Option.map_eq_some_iff.mp pay
  have k := (List.getElem?_eq_some_iff.mp m).1
  have g : PhysBT.send (priceRow (z+1) a) W = some x := by
    rw [index_eq,index_range (Q := W) (cutQuery_noninc _ _) k]
    · exact pay
    · rw [reaches,if_pos b]
      exact (cutQuery_lt_succ _ (by rw [keys_length];exact k)).not_ge
    rw [reaches,if_pos b]
  obtain ⟨j,o,e⟩ := send_witness (cutQuery_noninc _ _) ((next_back n (cutQuery_noninc _ _) g).resolve_left lt.ne)
  exact big.not_ge (e.trans (u _ o))

theorem fee_fixed (h : Early z Q) : fees z 1 Q = Q := early_fixed _ le_rfl h

theorem floor_limit (eq : relKey z H = floorFee j p) (x : ℕ) : Limit x (z+1) H two := by
  have e : H = mount z (floorFee j p) := by
    rw [← eq];exact ((mount_relative _ 0 H).trans (shift_zero _ H)).symm
  rw [← unpack H,limit_iff]
  intro P c T k
  have m : c ∈ H.cols := by rw [k];simp
  rw [e,floor_cols] at m
  obtain ⟨q,rfl⟩ : ∃ q, c = pair z q := by
    rcases List.mem_append.mp m with m|m
    · exact ⟨_,(List.mem_replicate.mp m).2⟩
    exact ⟨_,List.mem_singleton.mp m⟩
  refine ⟨?_,by simp [pair,limit_empty]⟩
  intro i h
  obtain ⟨v,g,_⟩ := Option.map_eq_some_iff.mp h
  have t := (List.getElem?_eq_some_iff.mp g).1
  change i < 2 at t
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact le_of_lt (show ([Tree.empty] : List Key) < two from List.cons_lt_cons_iff.mpr (.inr ⟨rfl,List.nil_lt_cons _ _⟩))
  exact le_rfl

theorem next_charge (lt : x < z) (u : Charge x z c Q) (lo : two ≤ Q)
    (early : fees z 1 Q = Q) (e : nextMin z c = some a) : Charge x (z+1) a Q := by
  have m : (closeLevel z c)[0]? = some a := by rw [close_eq,e];rfl
  refine ⟨each_next lt u.1 lo e,?_⟩
  rintro ⟨p,F⟩ v
  rcases chain_height m v with ⟨_,_,k,rfl⟩|⟨_,_,_,_,f⟩
  · have y := (limit_move (d := 1) (Nat.le_succ z)).mpr (u.2 _ k)
    rw [shiftVal,if_neg lt.not_ge,early] at y
    exact y
  exact limit_mono (floor_limit f x) lo

theorem min_limit (lt : x < z) (u : Charge x z c Q) (lo : two ≤ Q)
    (early : ∀ y, z ≤ y → fees y 1 Q = Q) : Limit x z (forest (c :: closeLevel z c)) Q := by
  induction m : debt (priceRow z c) using Nat.strongRecOn generalizing z c with
  | ind i ih =>
    rw [close_eq,limit_cons]
    refine ⟨u,?_⟩
    cases e : nextMin z c with
    | none => exact limit_empty _ _ _
    | some a =>
      exact ih _ ((debt_min e).trans_eq m) (by omega : x < z+1)
        (next_charge lt u lo (early _ le_rfl) e) (fun _ k => early _ (by omega)) rfl

theorem gap_absent (l : w ≤ z) (G : Forest) (Q : List Key) :
    Limit w (z+1) (shift w 1 G) Q := by
  induction n : sizeOf G using Nat.strongRecOn generalizing z G with
  | ind n0 ih =>
    cases G with
    | node R =>
      rw [← unpack (shift w 1 _),PhysBT.shift_cols,limit_iff]
      intro P c T e
      obtain ⟨U,a,V,k,rfl,rfl,rfl⟩ := split_map e
      rw [List.length_map,show z+1+U.length=z+U.length+1 by omega]
      constructor
      · intro i m
        have y := moved_inner 1 (show w ≤ z+U.length by omega) a
        unfold PhysBT.row at y
        rw [y,moved_parent] at m
        obtain ⟨p,_,u⟩ := Option.map_eq_some_iff.mp m
        rw [shiftVal] at u;split at u <;> omega
      intro v m
      rw [move,mapCol_eq_map] at m
      obtain ⟨b,g,rfl⟩ := List.mem_map.mp m
      have small : sizeOf b.2 < n0 := by
        have y := List.sizeOf_lt_of_mem (show a ∈ R by change R = _ at k;rw [k];simp)
        have h := List.sizeOf_lt_of_mem g
        cases b;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at h;simp;omega
      exact ih _ small (by omega) _ rfl

theorem direct_bound (f : Line (z+1) a) : Each z (z+1) a (firstBill z a) := by
  intro i m
  by_contra! bad
  have e : Over (priceRow (z+1) a) z (firstBill z a) := by
    refine ⟨i,?_,bad⟩
    intro j h
    obtain ⟨_,t,_⟩ := Option.map_eq_some_iff.mp m
    have u := h.trans_lt (List.getElem?_eq_some_iff.mp t).1
    have y : PhysBT.parent (priceRow (z+1) a) j = some ((priceRow (z+1) a)[j]).1 := by
      rw [PhysBT.parent,List.getElem?_eq_getElem u];rfl
    rw [y,le_antisymm (first_parents f.ear _ (List.getElem_mem u)) (ordered f.ord y m h)]
  obtain ⟨W,p,k⟩ := over_bill f.ord e
  exact k.not_ge (le_first ⟨_,p,le_rfl⟩)

end R5Z.HistLocal
