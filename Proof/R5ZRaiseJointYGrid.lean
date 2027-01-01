import R5ZRaiseImageY
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZRaiseJointY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZRenameYFull
variable {s t u v a b r : Expr} {i j n : ℕ} {f g : ℕ → ℕ}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

/-- 重复第三列后，在两张实表之间保留同一批位置。 -/
def insert (f : ℕ → ℕ) (i : ℕ) := if i < 3 then i else f (i-1)+1

theorem later (h : 2 ≤ i) : insert f (i+1) = f i+1 := by simp [insert,h]

theorem comm (a : StrictMono f) (h : f 0 = 0) (k : f 1 = 1) (k₂ : f 2 = 2) :
    insert f ∘ (μ) = (μ) ∘ f ∧ (ν) ∘ insert f = f ∘ (ν) := by
  constructor <;> funext i <;> simp only [Function.comp_apply,pull_eq,insert,push]
  · have : i ≤ f i := a.le_apply
    rcases i with _|_|i <;> simp [h,k];split_ifs <;> omega
  rcases i with _|_|_|i <;> simp [h,k,k₂]
  have : i+1+1 ≤ f (i+1+1) := a.le_apply
  split_ifs <;> omega

theorem rise_grid (q : Grid s n f) (p : Twin t) (z : Projection s t)
    (h : 2 ≤ n) (k : f 2 = 2) : Grid t (n+1) (insert f) := by
  refine ⟨strictMono_nat_of_lt_succ ?_,rfl,by rw [later h,q.size,z.1],?_,?_⟩
  · intro i
    have y : i ≤ f i := q.mono.le_apply
    by_cases l : 2 < i
    · rw [later l.le,insert,if_neg (by omega)];exact Nat.succ_lt_succ (q.mono (by omega))
    unfold insert;rw [Nat.add_sub_cancel];split_ifs <;> omega
  · rintro (_|i) l
    · omega
    rw [later (by omega),later (by omega),q.tail i (by omega)]
  intro i x j g l u v w bit
  have m : 2 < i := by
    by_contra! y
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [insert,k] at u v <;> omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [later (by omega)] at u
  rw [later (by omega)] at v w
  have y : i ≤ f i := q.mono.le_apply
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one,←push_right (d:=1) (by omega : 2 ≤ j)] at bit
  have d := z.back p (by omega) bit
  rw [pull_eq,if_neg (by omega)] at d
  exact q.free (by omega : i < n) (by omega) (by omega) (by omega) d

theorem undo_address (q : Grid s n f) (k : f 1 = 1) (k₂ : f 2 = 2) (p : Twin t) (a₀ : StrictMono (insert f))
    {h : Addr} (w : (code t) (h.map (insert f)) i j) : (h.map (ν)).map (μ) = h := by
  obtain ⟨a,b⟩ := comm q.mono q.zero k k₂
  apply (Addr.strict a₀).injective
  rw [Addr.map_map _ (μ),a,←Addr.map_map,Addr.map_map _ (ν),←b,←Addr.map_map];exact p.inv w

theorem projected (q : Grid s n f) (k : f 1 = 1) (k₂ : f 2 = 2) (p : Twin t)
    (z : Projection s t) (l : Reduced r s n f) (d : Reduced a t (n+1) (insert f))
    {h : Addr} (m : j < n) (v : 2 ≤ j) (w : i ≠ 2) :
    (code a) h i (j+1) ↔ (h.map (ν)).map (μ) = h ∧ (code r) (h.map (ν)) (ν i) j := by
  have u {g : Addr} {x : ℕ} : (code a) (g.map (μ)) (μ x) (j+1) ↔ (code r) g x j := by
    rw [←d.span.base (by omega : j+1 < n+1),←l.span.base m,←push_right (d:=1) v,
      Addr.map_map,(comm q.mono q.zero k k₂).1,←Addr.map_map,←Function.comp_apply (f:=insert f) (g:=(μ)),
      (comm q.mono q.zero k k₂).1,←Function.comp_apply (f:=insert f) (g:=(μ)),(comm q.mono q.zero k k₂).1]
    exact ((@z.2 (g.map f) (f x) (f j))).symm
  constructor
  · intro y
    have e := undo_address q k k₂ p d.span.strict (d.span.carry (by omega) y)
    exact ⟨e,u.mp (by rw [e,unshift w];exact y)⟩
  rintro ⟨e,b⟩;have y := u.mpr b;rwa [e,unshift w] at y

theorem front_three (q : Grid s n f) (k : f 1 = 1) (k₂ : f 2 = 2) (p : Twin t)
    (z : Projection s t) (l : Reduced r s n f) (d : Reduced a t (n+1) (insert f))
    (n₀ : 2 < n) : Same (code a) (code r) 3 := by
  intro h i j y
  by_cases b : i < j
  case neg => exact iff_of_false (fun g => b (lt g)) (fun g => b (lt g))
  have eq (u : ℕ) (g : u < 3) : insert f u = f u := by
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> simp [insert,q.zero,k,k₂]
  rw [←d.span.base (by omega : j < n+1),←l.span.base (by omega : j < n),z.same p (by
    rw [←eq _ y,insert,if_pos y];exact y : f j < 3),←eq i (by omega),←eq j y]
  have r (w : ℕ → ℕ) (a : StrictMono w) (c : w 0 = 0) (o : w 1 = 1)
      (m : (code t) (h.map w) (insert f i) (insert f j)) : h = G ∨ h = second := by
    have l : insert f i < 2 := by rw [insert,if_pos (by omega)];omega
    rcases early p.input l m with g|g
    · left;exact (Addr.strict a).injective (g.trans (by simp [G,Table.bare,Addr.map,c]))
    right;apply (Addr.strict a).injective;rw [g];simp [second,Table.bare,Addr.map,o]
  constructor
  · intro u;rcases r _ d.span.strict rfl rfl u with rfl|rfl <;> simpa [G,second,Table.bare,Addr.map,q.zero,k,insert] using u
  intro u;rcases r _ q.mono q.zero k u with rfl|rfl <;> simpa [G,second,Table.bare,Addr.map,q.zero,k,insert] using u

theorem projected_bit (q : Grid s n f) (k : f 1 = 1) (k₂ : f 2 = 2) (p : Twin t)
    (z : Projection s t) (l : Reduced r s n f) (d : Reduced a t (n+1) (insert f))
    {h : Addr} (m : j < n) (v : 2 ≤ j) :
    (code a) h i (j+1) ↔ (h.map (ν)).map (μ) = h ∧ (code r) (h.map (ν)) (ix i) j := by
  by_cases w : i = 2
  · subst i
    have y : 3 ≤ insert f (j+1) := by rw [later v];have : j ≤ f j := q.mono.le_apply;omega
    have e : (code a) h 2 (j+1) ↔ (code a) h 1 (j+1) := by
      rw [←d.span.base (by omega : j+1<n+1),←d.span.base (by omega : j+1<n+1)]
      exact (p.same y).symm
    rw [e];exact projected q k k₂ p z l d m v (by decide)
  rw [projected q k k₂ p z l d m v w,ix,pull_eq];split_ifs <;> first | rfl | omega

variable {R : Word → Word → Prop}
theorem rise_digits (q : Track R s u n f g) (p : Twin t) (z : Projection s t)
    (p' : Twin v) (z' : Projection u v) (l : Grid s n f) (l' : Grid u n g)
    (i₁ : f 1 = 1) (i₂ : f 2 = 2) (j₁ : g 1 = 1) (j₂ : g 2 = 2) (m : 2 < n) :
    ∀ i, i < n+1 → num t.val (insert f i) = num v.val (insert g i) := by
  obtain ⟨_,x,y⟩ := q.common l l'
  obtain ⟨a,d⟩ := (rise_grid l p z m.le i₂).reduce
  obtain ⟨b,e⟩ := (rise_grid l' p' z' m.le j₂).reduce
  have h : a = b := by
    apply code_injective;apply Table.ext (by rw [code_n,code_n,d.size,e.size])
    intro h i j w
    rw [code_n,d.size] at w
    rcases lt_or_ge j 3 with r|r
    · exact ((front_three l i₁ i₂ p z x d m) r).trans ((front_three l' j₁ j₂ p' z' y e m) r).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_eq_add_one,projected_bit l i₁ i₂ p z x d (by omega) (by omega),
      projected_bit l' j₁ j₂ p' z' y e (by omega) (by omega)]
  subst b
  exact fun i h => (d.digit i h).symm.trans (e.digit i h)

theorem grip_base {x k : ℕ} (a : Input s) (h : Grip s i x k) (l : 2 ≤ i) : 2 ≤ k := by
  rcases l.eq_or_lt with rfl|l
  · have b := (h.peak.high (slot_four a.strong a.first).1).1;exact (gap.not_ge b).elim
  exact (h.peak.high (linked a l (h.end_lt.trans_le h.size))).2 rfl

theorem rise_step {x y : ℕ} (p : Twin t) (z : Projection s t) (a : Input s)
    (p' : Twin v) (z' : Projection u v) (a' : Input u) (l : 2 ≤ i) (m : 2 ≤ j)
    (q : Step R s u i j x y) : Step R t v (i+1) (j+1) (x+1) (y+1) := by
  cases q with
  | keep b =>
    apply Step.keep;intro _ h;apply b l
    intro g x r
    have d := z.2.mp r;rw [push_right l] at d
    exact ((Failure.raised _ _ _).trans_eq (h d)).antisymm (minG r)
  | hole h b c y w =>
    exact .hole h (z.grip p b (grip_base a b l)) (z'.grip p' c (grip_base a' c m))
      (z.piece p a.strong.toThin b (grip_base a b l) y) (z'.piece p' a'.strong.toThin c (grip_base a' c m) w)

/-- 每个 7 块的重复行程序与区内逐叶换名相容。 -/
theorem rise_walk {d e : Word} (a : Double d) (b : Double e) (walk : R5ZRenameY.Walk R [1,2] d e) :
    R5ZRenameY.Walk R anchor (raiseY d) (raiseY e) := by
  obtain ⟨_,_,s,t,hs,ht,p,z⟩ := R5ZRaiseImageY.raw a
  obtain ⟨_,_,u,v,hu,hv,p',z'⟩ := R5ZRaiseImageY.raw b
  have i := input_raw hs a;have j := input_raw hu b
  have y : Above 2 d := by
    obtain ⟨_,rfl,h⟩ := a
    exact List.forall_mem_cons.mpr ⟨by decide,fun _ m => (by decide : 2 < 4).trans (h _ m)⟩
  have path : Path R s u 2 2 := path_of_walk i.strong.toThin j.strong.toThin walk (pre:=[2]) (post:=[2]) rfl
    List.mem_cons_self List.mem_cons_self (fun _ _ _ _ => rfl) y (walk.above y) hs hu
  obtain ⟨n,f,g,q,ef,eg⟩ := path
  have q₁ := q.cons (i:=1) (j:=1) (by rw [ef,eg];exact .keep (by omega)) (by rw [hs,hu];rfl)
  have q₀ := q₁.cons (i:=0) (j:=0) (.keep (by omega)) (by rw [hs,hu];rfl)
  obtain ⟨l,r⟩ := q₀.grids rfl rfl
  have m : 2 < n+1+1 := l.mono.lt_iff_lt.mp ((show extend 0 (extend 1 f) 2 = 2 from ef).trans_lt
    (i.strong.wide.trans_eq l.size.symm))
  have left := rise_grid l p z m.le ef
  have right := rise_grid r p' z' m.le eg
  have h : R5ZRenameY.Walk R (t.val.take 3) (t.val.drop 3) (v.val.drop 3) := by
    have lf : insert (extend 0 (extend 1 f)) 3 = 3 := congrArg Nat.succ ef
    have rg : insert (extend 0 (extend 1 g)) 3 = 3 := congrArg Nat.succ eg
    have t₀ := p.input.strong
    have w := suffix_walk (R:=R) t₀.toThin (link_one t₀) left right (i:=3) (by omega) (by omega)
      (fun i _ => rise_digits q₀ p z p' z' l r rfl ef rfl eg m i)
    rw [lf,rg] at w
    apply w
    intro i k h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_eq_add_one,later (by omega),later (by omega),later (by omega),later (by omega)]
    exact rise_step p z (input_raw hs a) p' z' j ((show 2 ≤ i by omega).trans l.mono.le_apply)
      ((show 2 ≤ i by omega).trans r.mono.le_apply) (q₀.steps i (by omega))
  rw [ht,hv] at h;exact h
end R5ZRaiseJointY
