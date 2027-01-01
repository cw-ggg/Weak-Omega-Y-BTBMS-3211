import R5ZRaiseGridYRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY
open R5Z.Thin (Prediction prediction)
variable {s t u v x : Expr} {i j k r d : ℕ} {g : Addr}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

theorem Projection.foot (z : Projection s t) :
    (code s).Foot g i j ↔ (code t).Foot (g.map (μ)) (μ i) (μ j) := by
  have e : (code s).bit = (code t).collect (μ) := by funext h a b;exact propext (@z.2 h a b)
  rw [Foot,Foot,(pushMono 2 1).injective.eq_iff,←collect_loc (pushMono 2 1),←e,z.2]

theorem Projection.back (p : Twin t) (z : Projection s t) (a : i ≠ 2) (h : (code t) g i (μ j)) :
    (code s) (g.map (ν)) (ν i) j := z.2.mpr (by rw [unshift a,p.inv h];exact h)

theorem Projection.returns (p : Twin t) (z : Projection s t) (l : 2 ≤ r)
    (h : (code s).Return r (r+d)) : (code t).Return (r+1) (r+1+d) := by
  rw [show r+1+d = r+d+1 by omega,←push_right l,←push_right (by omega : 2 ≤ r+d)]
  intro g i a
  have aux (b : i < μ r) (n : i ≠ 2) : (code t) g i (μ r) ↔ (code t) g i (μ (r+d)) := by
    have y : ν i < r := (pushMono 2 1).lt_iff_lt.mp (by rwa [unshift n])
    constructor <;> intro u
    · have v := z.2.mp ((h y).mp (z.back p n u));rwa [p.inv u,unshift n] at v
    have v := z.2.mp ((h y).mpr (z.back p n u));rwa [p.inv u,unshift n] at v
  by_cases n : i = 2
  · subst i
    unfold col
    simp only [push_right l,push_right (by omega : 2 ≤ r+d)]
    rw [←p.same (by omega : 3 ≤ r+1),←p.same (by omega : 3 ≤ r+d+1)]
    rw [←push_right l,←push_right (by omega : 2 ≤ r+d)]
    constructor <;> intro u
    · have v := z.2.mp ((h (by omega : 1 < r)).mp (z.back p (by decide) u));rwa [p.inv u] at v
    have v := z.2.mp ((h (by omega : 1 < r)).mpr (z.back p (by decide) u));rwa [p.inv u] at v
  exact aux a n

theorem twin_prediction (p : Twin t) (l : 2 ≤ r) (q : Prediction (code t) (code v) (r+1) d) : Twin v := by
  have y := q.width
  have c := q.pre.restrict (by omega : 4 ≤ r+1+d+1)
  have a := p.input
  have h := slot_four a.strong a.first
  have a' : AnchorFour (code v) := by
    refine ⟨(c.restrict (by decide)).trans a.strong.pre,(c (by decide : 2 < 4)).mpr h.1,
      fun u => h.2 _ ((c (by decide : 2 < 4)).mp u),?_⟩
    intro j k w
    rcases lt_or_ge j (r+1+d) with i|i
    · exact touch ((q.pre (Nat.lt_succ_of_lt i)).mpr (linked a k ((i.trans q.inside).trans_eq (code_n _))))
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    exact touch ((q.slide.late (by omega : x < (code t).n) (by omega) (by omega : 2 < r+1)).mpr
      (linked a (by omega) (by rw [←code_n];omega)))
  have start : v.val = 1 :: 2 :: v.val.drop 2 := by
    have eq := congrArg (List.take 2) a'.first
    rw [List.take_take,min_eq_left (by decide : 2 ≤ 3)] at eq
    conv => lhs;rw [←List.take_append_drop 2 v.val,eq]
    rfl
  refine ⟨input_raw start a'.double,(c (by decide : 3 < 4)).mpr p.peak,?_,?_⟩
  · intro g j u
    rcases lt_or_ge j (r+1+d) with i|i
    · exact p.cap ((q.pre (Nat.lt_succ_of_lt i)).mp u)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have := bound u
    exact p.cap ((q.slide.late (by omega : x < (code t).n) (by omega) (by omega : 2 < r+1)).mp u)
  intro g j k
  by_cases e : j < (code v).n
  case neg => exact iff_of_false (fun h => e (bound h)) (fun h => e (bound h))
  rcases lt_or_ge j (r+1+d) with i|i
  · rw [q.pre (Nat.lt_succ_of_lt i),q.pre (Nat.lt_succ_of_lt i),p.same k]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
  rw [q.slide.late (by omega : x < (code t).n) (by omega) (by omega : 1 < r+1),
    q.slide.late (by omega : x < (code t).n) (by omega) (by omega : 2 < r+1),p.same (by omega)]

theorem Projection.covered (p : Twin t) (z : Projection s t) (l : 2 ≤ r) :
    (code s).Covered (push r d) i j g ↔ (code t).Covered (push (r+1) d) (μ i) (μ j) (g.map (μ)) := by
  constructor
  · rintro ⟨a,h,e⟩
    refine ⟨_,z.2.mp h,?_⟩
    have f := (Addr.strict (pushMono 2 1)).monotone e
    rwa [Addr.map_map,commute l,←Addr.map_map] at f
  rintro ⟨a,h,e⟩
  refine ⟨a.map (ν),z.2.mpr (by rw [p.inv h];exact h),?_⟩
  apply (Addr.strict (pushMono 2 1)).le_iff_le.mp
  rwa [Addr.map_map _ (push r d) (μ),commute l,←Addr.map_map,p.inv h]

theorem move_group (l : 2 ≤ r) (m : Scale.Group (push r d) i k) :
    Scale.Group (push (r+1) d) (μ i) (μ k) := by
  rcases m.push_cases with e|⟨rfl,b,c⟩
  · rw [e,show μ (push r d i) = push (r+1) d (μ i) from congrFun (commute l d 1) i]
    exact Scale.Group.last (pushMono _ _) _
  rw [push_right l,push_right (by omega : 2 ≤ k)]
  exact ⟨by rw [push_at];omega,fun _ z => (push_left z).trans_lt (by omega)⟩

theorem project_pre (z : Projection s t)
    (a : Prediction (code s) (code u) r d) (b : Prediction (code t) (code v) (r+1) d)
    (q : Projection x v) : Same (code u) (code x) (r+d+1) := by
  intro h i j k
  rw [a.pre k,q.2,b.pre (by unfold push;split <;> omega : μ j < r+1+d+1),z.2]

theorem project_prediction (p : Twin t) (z : Projection s t) (l : 2 ≤ r)
    (a : Prediction (code s) (code u) r d) (b : Prediction (code t) (code v) (r+1) d)
    (q : Projection x v) : u = x := by
  have n := z.1;have m := q.1;have y := a.width;have w := b.width
  rw [code_n,code_n] at y w
  apply code_injective
  apply Same.eq _ (code_n _) (by rw [code_n];omega)
  suffices ∀ j, j ≤ len u → Same (code u) (code x) j from this _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ => (project_pre z a b q).restrict (by omega)
  | succ j ih =>
    intro h
    rcases le_or_gt j (r+d) with k|k
    · exact (project_pre z a b q).restrict (by omega)
    have e := ih (by omega)
    apply e.column
    intro g i k'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have rc : r < c := by omega
    rw [←push_right rc.le] at k' e ⊢
    obtain ⟨a',f,g'⟩ := Span.push_range rc k'
    have cs : c < (code s).n := by rw [code_n];omega
    have ct : μ c < (code t).n := by rw [code_n,push_right (by omega : 2 ≤ c)];omega
    have eq : μ (push r d c) = push (r+1) d (μ c) := congrFun (commute l d 1) c
    unfold col
    rw [a.slide.member cs f g',q.2,eq,b.slide.member ct (pushMono 2 1 f) (move_group l g'),
      Foot.same e (pushMono r d f),q.foot,show μ (push r d a') = push (r+1) d (μ a') from congrFun (commute l d 1) a',z.covered p l]

theorem Projection.fails (p : Twin t) (z : Projection s t) (l : 2 ≤ r) :
    (∃ j, (code s).Over r d j) → ∃ j, (code t).Over (r+1) d j := by
  rintro ⟨i,h⟩
  have f := h.bound_end;have k := h.start;have y := z.1
  rw [code_n] at f
  have a := R5Z.Thin.over_return h
  obtain ⟨u,g⟩ := prediction (code_order _) h.width (by rw [code_n];omega) a
  obtain ⟨v,b⟩ := prediction (code_order _) h.width (by rw [code_n];omega) (z.returns p l a)
  have t' := twin_prediction p l b
  obtain ⟨x,q⟩ := t'.project
  obtain rfl := project_prediction p z l g b q
  exact b.fails.mpr (dup_lt (q.dup t') (z.dup p) (g.pre.restrict (by omega))
    (b.pre.restrict (by omega)) q.1.symm y.symm (g.fails.mp ⟨i,h⟩))

theorem Projection.locality (p : Twin t) (z : Projection s t) (q : Failure.Local (code t) 3) :
    Failure.Local (code s) 2 := by
  intro r d i l h
  obtain ⟨_,e⟩ := z.fails p l ⟨_,h⟩
  exact q (by omega) e
end R5ZRaiseGridY
