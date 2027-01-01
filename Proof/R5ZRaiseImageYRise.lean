import R5ZRaiseImageYColumns
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
variable {s t : Expr} {i j k : ℕ} {g h : Addr}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1
open R5Series.Figure.Affine (num num_take)
open R5ZZoneYRun R5ZYZone

theorem duplicate (v : Input s) : ∃ t : Expr, Twin t ∧ Projection s t := by
  obtain ⟨t,e,b⟩ := represent v
  have z : Projection s t := ⟨e.symm,by intro h i j;rw [b,correspondence]⟩
  have sm : Same (code t) (code s) 3 := by intro h i j w;rw [b,first v (by omega)]
  have sec := slot_four v.strong v.first
  have y : (code t) second 2 3 := by rw [b];exact ⟨by decide,second,rfl,sec.1⟩
  have w := v.strong.wide
  have a : AnchorFour (code t) := by
    refine ⟨(sm.restrict (by decide)).trans v.strong.pre,(sm (by decide : 2 < 3)).mpr sec.1,
      fun h => sec.2 _ ((sm (by decide : 2 < 3)).mp h),?_⟩
    intro i l h
    rcases (show 3 ≤ i from l).eq_or_lt with rfl|k
    · exact touch y
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [code_n] at h
    have u := z.2.mp (linked v (by omega : 2 < i) (by omega))
    rw [push_right (by omega : 2 ≤ i)] at u
    exact (touch y).trans (touch u)
  have f : t.val = 1 :: 2 :: t.val.drop 2 := by
    conv => lhs;rw [←List.take_append_drop 2 t.val]
    have l := congrArg (List.take 2) a.first
    rw [List.take_take,min_eq_left (by decide : 2 ≤ 3)] at l;rw [l];rfl
  refine ⟨t,⟨input_raw f a.double,y,?_,?_⟩,z⟩
  · intro g j u
    rw [b] at u
    obtain ⟨_,h,rfl,k⟩ := u
    obtain ⟨_,r,q⟩ := small v k;rwa [r]
  intro g j k
  rw [b,copy,copy,and_iff_right (by omega : 1 < j),and_iff_right (by omega : 2 < j)];rfl

theorem seven (p : Twin t) (q : Projection s t) (v : Input s) :
    ∃ x, t.val = R5ZRaisedY.base x ∧ Seven x := by
  have b := p.input
  have w : 3 < len t := (bound p.peak).trans_eq (code_n _)
  have pk : (code t).Peak 3 second 2 := by
    refine ⟨p.peak,?_⟩
    intro g i a
    have l := lt a
    rcases lt_or_ge i 2 with z|z
    · rcases R5ZTreeY.early b z a with rfl|rfl
      · exact ⟨gap.le,fun _ => z.le⟩
      exact ⟨le_rfl,fun _ => z.le⟩
    obtain rfl : i = 2 := by omega
    exact ⟨p.cap a,fun _ => le_rfl⟩
  let u := Dynamics.take t 4
  have e : Same (code u) (code t) 4 := by unfold u;rw [code_take];exact take_same _ _
  have y : len u = 4 := List.length_take.trans (min_eq_left w)
  have c : (code t).Child 2 3 := ⟨touch p.peak,fun h a => by have := a.lt;omega⟩
  have f : (code t).Child 1 2 := ⟨touch (slot_four b.strong b.first).1,fun h a => by have := a.lt;omega⟩
  have k := bad_digit y (b.strong.take (by decide) w) (pk.transport (e.symm (by decide)))
    (c.change e (by decide)) (f.change e (by decide))
  rw [same_num e y.ge w (by decide : 3 < 4),same_num e y.ge w (by decide : 2 < 4),
    same_num e y.ge w (by decide : 1 < 4),b.four,←num_take _ (by decide : 1 < 3),b.first] at k
  have h : num t.val 3 = 7 := k
  refine ⟨7 :: t.val.drop 4,?_,_,rfl,?_⟩
  · have a := List.take_append_drop 4 t.val
    rw [List.take_succ_eq_append_getElem w,b.first,←val_num w,h] at a
    exact a.symm
  intro x m
  obtain ⟨i,l,r⟩ := List.mem_drop_iff_getElem.mp m
  have n := q.1
  rw [Nat.add_comm] at l
  have a := q.2.mp (linked v (by omega : 2 < 3+i) (by change 4+i < len t at l;omega))
  rw [push_right (by omega : 2 ≤ 3+i),show 3+i+1=4+i by omega] at a
  have j := larger (touch a)
  change num t.val 3 < _ at j
  rwa [h,val_num l,r] at j

variable {d : Word} {ds : Blocks}

theorem raw (a : Double d) : Seven (raiseY d) ∧ ReadBlock (raiseY d) d ∧
    ∃ s t : Expr, s.val = fullHead d ∧ t.val = R5ZRaisedY.base (raiseY d) ∧ Twin t ∧ Projection s t := by
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr a
  have b := input_raw e a
  obtain ⟨t,p,z⟩ := duplicate b
  obtain ⟨x,r,k⟩ := seven p z b
  obtain ⟨c,l,rfl,y⟩ := raw_pair k r p z e a
  exact ⟨k,⟨a,c,l,rfl,y⟩,s,t,e,r,p,z⟩

theorem rise (a : Internal d) : CanRise d :=
  ⟨a,(raw a.1).1,(raw a.1).2.1.2.1.2.2⟩

theorem native_iff : R5ZYFirst.Native d ↔ CanRise d :=
  R5ZYFirst.native_iff.trans ⟨rise,fun h => h.1⟩

theorem restore (k : Sorted ds) (a : ∀ d ∈ ds, Internal d) :
    raisedLetters (raisedRestore ds) = some ds := inverse k (fun _ m => rise (a _ m))
end R5ZRaiseImageY
