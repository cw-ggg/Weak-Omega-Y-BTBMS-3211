import R5ZRaiseGridYPredict
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Thin (Prediction prediction)
variable {s t a b c : Expr} {i j k r d : ℕ} {g : Addr} {v w x u : Word} {ys xs : Blocks}
local notation "μ" => push 2 1

theorem cut_gap (e : t.val = R5ZRaisedY.base (v ++ 7 :: u)) (h : Above 6 v) :
    ∃ a : Expr, (code a).Ins (code t) 3 v.length ∧ a.val = R5ZRaisedY.base (7 :: u) := by
  have f : t.val = (anchor ++ v) ++ 7 :: u := by rw [e,R5ZRaisedY.base,List.append_assoc]
  have l : (anchor ++ v).length < len t := by simp [len,f]
  have y : 3 ≤ (anchor ++ v).length := by simp [anchor]
  apply Exists.imp (fun a p => ?_) (excise y l (by
    apply closed (code_order _)
    intro g i k m
    have t₀ := lt m
    have z := larger (touch m);rw [at_append f] at z
    have r : anchor.length ≤ i := k
    rw [f,num,List.getElem?_append_left t₀,List.getElem?_append_right r,
      List.getElem?_eq_getElem (by rw [List.length_append] at t₀;omega)] at z
    exact (h _ (List.getElem_mem (by rw [List.length_append] at t₀;omega : i-anchor.length < v.length))).not_ge
      (Nat.le_of_lt_succ z)))
  rw [show (anchor ++ v).length-3=v.length by simp [anchor],f,List.drop_left] at p
  exact p

theorem gap_comp (d : ℕ) : push 3 d ∘ (μ) = push 2 (d+1) := by
  funext i;simp only [Function.comp_apply,push];split_ifs <;> omega

theorem project_gap (a : Prediction (code s) (code b) 2 (d+1)) (u : (code c).Ins (code b) 3 d) :
    Projection s c := by
  have l := u.width;have m := a.width
  rw [code_n,code_n] at l m
  refine ⟨by omega,?_⟩
  intro h i j
  rw [←u.rel,Addr.map_map,gap_comp,show push 3 d (μ i) = push 2 (d+1) i from congrFun (gap_comp d) i,
    show push 3 d (μ j) = push 2 (d+1) j from congrFun (gap_comp d) j]
  by_cases w : j < (code s).n
  · exact ⟨a.slide.carry w,a.slide.reflect w⟩
  rw [code_n] at w
  exact iff_of_false (fun e => w ((bound e).trans_eq (code_n _))) (fun e => by
    have := (bound e).trans_eq (code_n _);have := u.size;rw [code_n] at this;unfold push at *;split_ifs at * <;> omega)

theorem gap_prediction (a : Prediction (code s) (code b) 2 (d+1)) (u : (code t).Ins (code s) 3 d)
    : ∃ c, (code c).Ins (code b) 3 d ∧ Same (code c) (code t) 4 ∧ Projection s c := by
  have l := a.inside;have m := a.width
  have f : (code b).Free 3 d := by
    apply closed (code_order _)
    intro g i k y
    have h := lt y
    exact u.free k h le_rfl ((a.pre (by omega : 3+d < 2+(d+1)+1)).mp y)
  obtain ⟨C,q⟩ := f.omit (by omega)
  obtain ⟨c,rfl⟩ := (q.ordered (code_order _)).represent
  refine ⟨c,q,?_,project_gap a q⟩
  intro g i j z
  rw [←q.rel,←u.rel,a.pre (by unfold push;split <;> omega : push 3 d j < 2+(d+1)+1)]

theorem gap_twin (p : Twin t) (h : Input s) (z : Projection s c) (k : Same (code c) (code t) 4)
    (sec : ∀ ⦃j⦄, 2 < j → j < len s → (code s) second 1 j → (code s) second 2 j) : Twin c := by
  have m := z.1
  have a := p.input
  have b := slot_four a.strong a.first
  have hit : (code c) second 2 3 := (k (by decide : 3 < 4)).mpr p.peak
  have af : AnchorFour (code c) := by
    refine ⟨(k.restrict (by decide)).trans a.strong.pre,(k (by decide : 2 < 4)).mpr b.1,
      fun y => b.2 _ ((k (by decide : 2 < 4)).mp y),?_⟩
    intro j y w
    rcases (show 3 ≤ j from y).eq_or_lt with rfl|y
    · exact touch hit
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have r : 2 < i := by omega
    rw [code_n] at w
    have t := z.2.mp (linked h r (by omega));rw [push_right r.le] at t
    exact (touch hit).trans (touch t)
  have start : c.val = 1 :: 2 :: c.val.drop 2 := by
    have eq := congrArg (List.take 2) af.first
    rw [List.take_take,min_eq_left (by decide : 2 ≤ 3)] at eq
    conv => lhs;rw [←List.take_append_drop 2 c.val,eq]
    rfl
  have ic := input_raw start af.double
  have cap : ∀ ⦃g j⦄, (code c) g 2 j → g ≤ second := by
    intro g j u
    rcases (show 3 ≤ j from lt u).eq_or_lt with rfl|r
    · exact p.cap ((k (by decide : 3 < 4)).mp u)
    by_contra n
    obtain ⟨_,_,l,r,_⟩ := code_order c r (by decide : 2 < 3) u (fun f => n (p.cap ((k (by decide : 3 < 4)).mp f)))
    omega
  refine ⟨ic,hit,cap,?_⟩
  intro g j r
  constructor
  · intro v
    have l := (bound v).trans_eq (code_n _)
    rcases early ic (by decide : 1 < 2) v with rfl|rfl
    · exact linked ic r l
    rcases r.eq_or_lt with rfl|r
    · exact hit
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have y : 2 < i := by omega
    have f := z.2.mp (sec y (by omega) (z.2.mpr (by rw [push_right y.le];exact v)))
    rw [push_right y.le] at f
    exact Table.trans hit f
  intro v
  rcases only_B ic.strong.toThin (slot_four ic.strong ic.first) v ((cap v).trans_lt next_gap) with rfl|rfl
  · exact one_link ic.strong.upper ((ic.strong.pre (by decide : 1 < 2)).mpr (base_peak 0).bit) (by omega) (bound v)
  exact Table.trans af.mark v
end R5ZRaiseGridY
