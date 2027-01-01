import R5ZRaiseGridYCollect
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZTreeY R5ZRaisedY R5Z.StrongRun R5Z.LetterRun
variable {s t : Expr} {i j : ℕ} {g : Addr} {v u w x : Word} {ys xs : Blocks}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

theorem Projection.same (p : Twin t) (z : Projection s t) : Same (code s) (code t) 3 := by
  intro h i j l
  rw [z.2]
  by_cases k : i < j
  case neg => exact iff_of_false (fun a => k ((pushMono 2 1).lt_iff_lt.mp (lt a))) (fun a => k (lt a))
  have g : μ i = i := push_left (by omega)
  rw [g]
  have sh (a : ℕ) (q : (code t) h i a) : h.map (μ) = h := by
    rcases early p.input (by omega : i < 2) q with rfl|rfl <;> rfl
  have sm : (code t) h i (μ j) ↔ (code t) h i j := by
    rcases lt_or_ge j 2 with r|r
    · rw [push_left r]
    obtain rfl : j = 2 := by omega
    have a := p.input.strong
    rcases lt_or_ge i 1 with b|b
    · exact (a.attached (Nat.zero_le _) b (by decide : 1 ≤ μ 2) (bound p.peak)).trans
        (a.attached (Nat.zero_le _) b (by decide) (by rw [code_n];exact a.wide)).symm
    obtain rfl : i = 1 := by omega
    have f {a : ℕ} (y : (code t) h 1 a) : h ≤ second := by
      rcases early p.input (by decide : 1 < 2) y with rfl|rfl;exact gap.le;exact le_rfl
    exact ⟨fun y => (branch p.peak Nat.one_lt_two (f y)).mp y,fun y => (branch p.peak Nat.one_lt_two (f y)).mpr y⟩
  refine Iff.trans ?_ sm
  constructor
  · intro a
    have e : h.map (μ) = h := (Addr.strict (pushMono 2 1)).injective (by
      rcases early p.input (by omega : i < 2) a with e|e <;> rw [e] <;> rfl)
    rwa [e] at a
  intro a;rwa [sh _ a]

theorem Projection.double (p : Twin t) (z : Projection s t) (e : t.val = R5ZRaisedY.base (7 :: v))
    (h : Above 7 v) : ∃ d, s.val = fullHead d ∧ Double d := by
  have l := z.1
  have b := bound p.peak;rw [code_n] at b
  have k : Dynamics.take s 3 = Dynamics.take t 3 := code_injective (by
    rw [code_take,code_take];exact (z.same p).cuts (by rw [code_n];omega) (by rw [code_n];omega))
  have eq : s.val.take 3 = [1,2,4] := (congrArg Subtype.val k).trans p.input.first
  refine ⟨4 :: s.val.drop 3,by rw [←List.take_append_drop 3 s.val,eq,List.drop_append_of_le_length (by decide)];rfl,
    _,rfl,?_⟩
  intro x m
  obtain ⟨i,w,r⟩ := List.mem_drop_iff_getElem.mp m
  rw [Nat.add_comm] at w
  have y : 3+i+1 < len t := by change 3+i < len s at w;omega
  have a : (code t).Touch 3 (3+i+1) := by
    apply under_digits (by omega) y
    intro j f k
    have q : j < len t := k.trans_lt y
    rw [e]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j from f)
    have g : n < v.length := by simp [len,e,R5ZRaisedY.base,anchor] at q;omega
    rw [Nat.add_comm 4 n]
    change 7 < (v[n]?).getD 0
    rw [List.getElem?_eq_getElem g];exact h _ (List.getElem_mem g)
  obtain ⟨g,f⟩ := a
  have u : (code s) (g.map (ν)) 2 (3+i) := z.2.mpr (by rw [p.inv f,push_right (by omega : 2 ≤ 3+i)];exact f)
  have j := larger (touch u)
  rw [val_num w,r,←num_take _ (by decide : 2 < 3),eq] at j;exact j

theorem Projection.mark_eq (p : Twin t) (z : Projection s t) (h : j < len s) :
    mark t (μ i) (μ j) = (mark s i j).map (Addr.map (μ)) := by
  have l := z.1
  have y := mark_ok s h i
  apply slot_unique (mark_ok t (by unfold push;split <;> omega) _)
  cases e : mark s i j with
  | none =>
    rw [e] at y
    exact fun g u => y (g.map (ν)) (z.2.mpr (by rw [p.inv u];exact u))
  | some g =>
    rw [e] at y
    refine ⟨z.2.mp y.1,?_⟩
    intro a u
    have f := (Addr.strict (pushMono 2 1)).monotone (y.2 (a.map (ν)) (z.2.mpr (by rw [p.inv u];exact u)))
    rwa [p.inv u] at f

theorem Projection.row (p : Twin t) (z : Projection s t) (l : 2 ≤ j) (h : j < len s) :
    row (Machine.quickInput t) (j+1) = upRow (row (Machine.quickInput s) j) := by
  have k := z.1
  have high (i : ℕ) (a : i < 2) : mark t i (j+1) = mark s i j := by
    have f := z.mark_eq (i:=i) p h
    rw [push_left a,push_right l] at f
    rw [f];have b := mark_ok s h i
    cases e : mark s i j with
    | none => rfl
    | some g => rw [e] at b;rcases early p.input a (i:=i) (by rw [←push_left (d:=1) a];exact z.2.mp b.1) with r|r <;> exact congrArg some r |>.trans (by
        have v : g.map (μ) = g := (Addr.strict (pushMono 2 1)).injective (by rw [r];rfl)
        rw [←r,v])
  have mid : mark t 2 (j+1) = mark t 1 (j+1) := by
    apply slot_unique (mark_ok t (by omega : j+1 < len t) 2)
    have y := mark_ok t (by omega : j+1 < len t) 1
    cases e : mark t 1 (j+1) with
    | none => rw [e] at y;exact fun g u => y g ((p.same (by omega)).mpr u)
    | some g => rw [e] at y;exact ⟨(p.same (by omega)).mp y.1,fun _ u => y.2 _ ((p.same (by omega)).mpr u)⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' l
  simp only [StrongRun.row,List.range_succ_eq_map,List.map_cons,List.map_map,upRow,List.cons.injEq]
  refine ⟨high _ (by decide),high _ (by decide),mid.trans (high _ (by decide)),List.map_congr_left ?_⟩
  intro i _
  have e := z.mark_eq (i:=i+2) p h
  rw [push_right l,push_right (by omega : 2 ≤ i+2)] at e;exact e

theorem Projection.dup (p : Twin t) (z : Projection s t) : Dup s t := by
  have l := z.1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop,List.getElem?_map,List.getElem?_drop,show 3+i=2+i+1 by omega]
  by_cases h : 2+i < len s
  · rw [row_at s h,row_at t (by omega),z.row p (by omega) h];rfl
  rw [List.getElem?_eq_none (by rw [length_grid];omega),List.getElem?_eq_none (by rw [length_grid];omega)];rfl

theorem raw_pair {d : Word} (a : Seven x) (e : t.val = R5ZRaisedY.base x) (p : Twin t)
    (z : Projection s t) (f : s.val = fullHead d) (k : Double d) :
    Copies x d ∧ lowerY x = some d ∧ raiseY d = x ∧ x.length = d.length := by
  have dup := z.dup p;rw [Dup,e,f] at dup
  obtain ⟨r,rfl,_⟩ := k
  obtain ⟨v,rfl,_⟩ := a
  have q := front_grid (x:=7::v) (v:=r) e f
  rw [e,f] at q
  have b := congrArg (List.take 2) q
  rw [List.take_take,List.take_take] at b
  change (grid (R5ZRaisedY.base (7::v))).take 2 = (grid (fullHead (4::r))).take 2 at b
  have h := decode_grid s;rw [f] at h
  have y := decode_grid t;rw [e] at y
  refine ⟨⟨⟨_,e⟩,q,dup⟩,?_,?_,?_⟩
  · simp only [lowerY,dup,undo_grid,b,List.take_append_drop,h,Option.map_some];rfl
  · simp only [raiseY,←q,←dup,List.take_append_drop,y];rfl
  have l := z.1
  simp [len,e,f,fullHead,R5ZRaisedY.base,anchor] at l; simp;omega

theorem block (q : Stage w u v ys xs) (m : x ∈ xs) :
    ∃ d, Double d ∧ Copies x d ∧ lowerY x = some d ∧ raiseY d = x ∧ x.length = d.length := by
  obtain ⟨t,e,p⟩ := twin_block q m
  obtain ⟨s,z⟩ := p.project
  have h := q.seven _ m
  obtain ⟨_,rfl,k⟩ := h
  obtain ⟨d,f,l⟩ := z.double p e k
  exact ⟨d,l,raw_pair (q.seven _ m) e p z f l⟩
end R5ZRaiseGridY
