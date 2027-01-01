import R5ZYFirstSpread
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 在前段后暂写整个原块，再将此词按根 1 到位置 2 作直接像。 -/
theorem project (h : Strong u) (k : Input t) : ∃ v, SupportY.Direct u t v := by
  have a : (code u).Anchor (code t) 1 1 := Anchor.basic (code_order _)
    (h.pre.trans k.strong.pre.symm) (R5Z.Thin.root_agree h.toThin k.strong.toThin (by decide)
      (by rw [code_n];exact k.strong.wide))
  have b := h.wide
  obtain ⟨B,w,p,f,o⟩ := a.extend (by omega : 1 ≤ len u-1)
  obtain ⟨v,rfl⟩ := (o (code_order _) (code_order _)).represent
  rw [Nat.sub_add_cancel (by omega : 1 ≤ len u)] at f
  rw [code_n] at w
  exact ⟨_,.inr h,f,by omega,p⟩

/-- 原块的内部返回预报给出暂写词足以覆盖的下界。 -/
theorem enough (k : Input t) (q : Failure.Local (code t) 2)
    (h : SupportY.Direct u t v) (p : (code t).Ins (code u) 2 m)
    (e : Same (code v) (code t) (2+(m+1)+1)) (b : Slot (code t) 2 (2+(m+1)) (some third)) :
    t.val ≤ v.val := by
  have w := p.width;rw [code_n,code_n] at w
  have n := h.width
  have z := Table.trans (slot_four k.strong k.first).1 b.1 next_gap.le
  have f : t.val[2]'k.strong.wide = 4 := (val_num k.strong.wide).symm.trans k.four
  have r := new_return k.strong (by decide : 1 < 2) k.strong.wide f (by omega) z
  obtain ⟨a,x⟩ := prediction (code_order _) (by omega : 0 < m+1) (bound b.1) r
  have y : t.val ≤ a.val := le_of_not_gt (fun z => by
    obtain ⟨_,d⟩ := x.fails.mpr z;exact q le_rfl d)
  exact y.trans (spread_le k x ((p.restricts _).join h.slide
    (by intro i l;unfold push;split <;> omega)) (by omega) e b)

/-- 最小覆盖中任意 4 后的余串（含该 4）都严格小于原块。 -/
theorem suffix (d₀ : Double w) (raw : t.val = 1 :: 2 :: w) (q : Failure.Local (code t) 2)
    (f : Minimum t s) (k : Strong s) (b : BaseStrong u)
    (eq : s.val = u.val ++ 4 :: l) : 4 :: l < w := by
  have h := input_raw raw d₀
  have n := f.1.1
  have z := b.wide
  have l₀ : len s = len u + (l.length+1) := by rw [len,eq,List.length_append,List.length_cons]
  have lt : len s < len u + w.length := by
    have v : len t = w.length+2 := by rw [len,raw];simp
    omega
  rcases Nat.eq_zero_or_pos l.length with y|y
  · obtain rfl := List.eq_nil_of_length_eq_zero y
    obtain ⟨v,rfl,_⟩ := d₀
    exact prefix_strict (show [4] <+: 4 :: v from ⟨v,rfl⟩) (by simp at *;omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le z
  have hs : 2+m < len s := by omega
  have a : s.val[2+m] = 4 := by
    rw [←val_num,←hm];exact at_append eq
  obtain ⟨r,rw',g,_,_⟩ := append_word b d₀
  obtain ⟨v,hv⟩ := project g h
  obtain ⟨_,x,o,c⟩ := f.1
  have p : Same (code r) (code s) (2+m+1) := by
    obtain ⟨w',hw',_⟩ := d₀
    rw [←hm,show len u+1 = (u.val ++ [4]).length by simp [len]]
    exact code_front (front:=u.val ++ [4]) (tail:=w') (tail':=l)
      (by rw [rw',hw',List.append_assoc];rfl) (by rw [eq,List.append_assoc];rfl)
  have n₀ := hv.width
  have r₀ : len r = len u + w.length := by rw [len,rw',List.length_append]
  have f₀ := o.slide.restrict (by omega : 2+m+1 ≤ len s)
  have n₁ : 2+(m+1) = 2+m+1 := by omega
  have ex : Same (code v) (code t) (2+(m+1)+1) := by
    rw [n₁]
    exact (slide_same (hv.slide.restrict (by omega)) (f₀.source p) (by omega)
      (hv.start.trans o.start.symm)).trans ((f.pre o c).restrict (by omega))
  have slot : Slot (code t) 2 (2+(m+1)) (some third) := by
    have peak := (four_at k (by omega) hs a).1
    have j : Slot (code s) 1 (2+m) (some second) := ⟨peak.bit,fun _ z => (peak.high z).1⟩
    rw [n₁];exact changed_slot ((f.pre o c).restrict (by omega)) (slot_map f₀ (Nat.lt_succ_self _) le_rfl (by omega) j)
  have ins := offset g d₀ b rw' raw
  rw [hm,Nat.add_sub_cancel_left] at ins
  obtain ⟨_,c',p'⟩ := smaller_cover hv (enough h q hv ins ex slot) (.refl _ _) h.strong.wide
  have bound₀ : s.val < r.val := ((f.2 _ c').trans p').lt_of_ne (by
    intro e;have : len s = len r := congrArg List.length e;omega)
  rw [eq,rw'] at bound₀
  exact (append_iff _).mp bound₀

end R5ZYFirst
