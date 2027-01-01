import R5ZRaiseGridYAnchor
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
variable {s t : Expr} {i j x a m : ℕ} {g : Addr} {pre v w u z : Word}

theorem seven_cap (b : Input t) (e : t.val = base (7 :: u))
    (k : (code t) g 2 3) : g ≤ second := by
  by_contra! y
  let s := Dynamics.take t 4
  have w : s.val = [1,2,4,7] := by change t.val.take 4 = _;rw [e];rfl
  have l : len s = 3+1 := by rw [len,w];rfl
  have c : Same (code s) (code t) 4 := by unfold s;rw [code_take];exact take_same _ _
  have j := (c (by decide : 3 < 4)).mpr k
  obtain ⟨h,i,p⟩ := (split_last _ _).resolve_left (fun no => no j)
  have r := y.trans_le (p.high j).1
  have eq : i = 2 := by
    have z := p.left
    by_contra f
    rcases early b (by omega : i < 2) ((c (by decide : 3 < 4)).mp p.bit) with rfl|rfl
    · exact gap.not_ge r.le
    exact lt_irrefl _ r
  subst i
  have sec := p.edge_iff.mpr ⟨Loc.of_bit ((c (by decide : 2 < 4)).mpr (slot_four b.strong b.first).1),r⟩
  obtain ⟨v,m,f,d,q⟩ := R5Global.last_peak l p
  rw [w] at d q
  have a : m = 5 := by change [1,2,4,7] = [1,2,4,m+2] at q;simp at q;omega
  have v₀ : v.val = [1,2,4,6] := by rw [d,a];rfl
  have bv := input_raw (d:=[4,6]) v₀ ⟨_,rfl,by simp⟩
  have pk := plus_two_last bv (x:=3) (by rw [len,v₀];rfl) (a:=2) le_rfl (by decide)
    (by intro i a b;omega) (by intro i a t;have := t.lt;rw [show i = 2 by omega];exact (slot_four bv.strong bv.first).1)
    (by rw [v₀];rfl)
  rw [f] at sec
  exact lt_irrefl _ (pk.above sec (by decide))

structure Twin (t : Expr) : Prop where
  input : Input t
  peak : (code t) second 2 3
  cap : ∀ ⦃g j⦄, (code t) g 2 j → g ≤ second
  same : ∀ ⦃g j⦄, 3 ≤ j → ((code t) g 1 j ↔ (code t) g 2 j)

theorem twin (b : Input t) (e : t.val = base (7 :: u))
    (r : ∀ ⦃j⦄, 3 ≤ j → j < len t → (code t) second 1 j → (code t) second 2 j) : Twin t := by
  have c : ∀ ⦃g j⦄, (code t) g 2 j → g ≤ second := by
    intro g j k
    rcases (show 3 ≤ j from lt k).eq_or_lt with rfl|l
    · exact seven_cap b e k
    by_contra! y
    obtain ⟨_,_,a,b',_⟩ := code_order t l (by decide : 2 < 3) k (fun v => y.not_ge (seven_cap b e v))
    omega
  have l : 3 < len t := by simp [len,e,R5ZRaisedY.base,anchor]
  have h : Clean t 3 := by intro i _ k f;omega
  have pe := h.keep b (pre:=[4]) (v:=u) List.mem_cons_self (by decide : 4 < 7) (m:=4) rfl (by decide) e
  refine ⟨b,pe,c,?_⟩
  intro g j k
  constructor
  · intro v
    have a := (bound v).trans_eq (code_n _)
    rcases early b (by decide : 1 < 2) v with rfl|rfl
    · exact linked b k a
    exact r k a v
  intro v
  have a := one_link b.strong.upper ((b.strong.pre (by decide : 1 < 2)).mpr (base_peak 0).bit) (by omega : 1 < j) (bound v)
  rcases only_B b.strong.toThin (slot_four b.strong b.first) v ((c v).trans_lt next_gap) with rfl|rfl
  · exact a
  exact Table.trans (slot_four b.strong b.first).1 v

variable {ys xs : Blocks} {x₀ v₀ t₀ : Word}

theorem high_tail (h : Sevens xs) : Above 6 xs.flatten := by
  intro i k
  obtain ⟨x,m,q⟩ := List.mem_flatten.mp k
  obtain ⟨_,rfl,f⟩ := h _ m
  rcases List.mem_cons.mp q with rfl|q
  · decide
  exact (by decide : 6 < 7).trans (f _ q)

theorem twin_block (q : Stage w t₀ v₀ ys xs) (mem : x₀ ∈ xs) :
    ∃ t : Expr, t.val = R5ZRaisedY.base x₀ ∧ Twin t := by
  obtain ⟨a,ew,h⟩ := q.head.2
  obtain ⟨_,p⟩ := trace_stage q ew
  obtain ⟨l,r,g⟩ := List.append_of_mem mem
  obtain ⟨u,rfl,b⟩ := q.seven _ mem
  have f := q.eq
  rw [g,List.flatten_append,List.flatten_cons,←List.append_assoc,List.cons_append,List.append_assoc,←List.append_assoc] at f
  obtain ⟨c,v,e,d,_⟩ := p.cut f
  rw [e,above_append] at h
  have tip := d.change (agree_seven h.1)
  have hy := high_tail (xs:=r) (fun x m => q.seven _ (by rw [g];simp [m]))
  have ht : Above 4 (7 :: (u ++ r.flatten)) := List.forall_mem_cons.mpr ⟨by decide,
    above_append.mpr ⟨fun _ m => (by decide : 4 < 7).trans (b _ m),fun _ m => (by decide : 4 < 6).trans (hy _ m)⟩⟩
  obtain ⟨s,z,_⟩ := R5Z.Thin.head_of_high (l:=4 :: 7 :: (u ++ r.flatten))
    (List.forall_mem_cons.mpr ⟨le_rfl,fun _ m => (ht _ m).le⟩)
  have bs := input_raw z ⟨_,rfl,ht⟩
  let t := Dynamics.take s (R5ZRaisedY.base (7 :: u)).length
  have et : t.val = R5ZRaisedY.base (7 :: u) := by
    change s.val.take _ = _
    rw [z];exact List.take_left (l₁:=R5ZRaisedY.base (7 :: u)) (l₂:=r.flatten)
  have dt : Double (4 :: 7 :: u) := ⟨_,rfl,List.forall_mem_cons.mpr
    ⟨by decide,fun _ m => (by decide : 4 < 7).trans (b _ m)⟩⟩
  refine ⟨t,et,twin (input_raw et dt) et ?_⟩
  intro j k h v
  have l : j < (R5ZRaisedY.base (7 :: u)).length := by rwa [len,et] at h
  have y : j < len s := by simp [len,z];simp [R5ZRaisedY.base,anchor] at l;omega
  have m : Same (code t) (code s) (R5ZRaisedY.base (7 :: u)).length := by
    unfold t;rw [code_take];exact take_same _ _
  exact (m l).mpr (Trace.second (pre:=[4]) bs tip List.mem_cons_self ht
    (by intro i _ k f;change i < 3 at f;omega) z k y ((m l).mp v))
end R5ZRaiseGridY
