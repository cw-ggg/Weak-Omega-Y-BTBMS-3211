import R5ZYFirstResult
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

/-- 只用原生词和相对返回描述可接入性，底词也允许。 -/
def Fits (w : Word) (s : Expr) := BaseStrong s ∧ Relative s ∧
  ∃ t : Expr, t.val = s.val ++ w ∧ Strong t ∧ Relative t

def Native (w : Word) := Double w ∧ ∃ s, Fits w s

theorem native_internal (p : Native w) : Internal w := by
  obtain ⟨d₀,s,h,_,t,eq,k,q⟩ := p
  have e : t.val.drop (2+(len s-2)) = w := by rw [Nat.add_sub_of_le h.wide,eq];exact List.drop_left
  obtain ⟨l,g,o⟩ := d₀
  have z : 2+(len s-2) < len t := by
    rw [Nat.add_sub_of_le h.wide,len,len,eq,g];simp
  have y : t.val[2+(len s-2)] = 4 := by
    rw [List.drop_eq_getElem_cons z,g] at e;exact (List.cons.inj e).1
  obtain ⟨u,_,v,a⟩ := four_suffix k q _ z y
  exact ⟨⟨_,g,o⟩,u,by rw [v,e],a⟩

theorem run_exists (p : Permitted w) : ∃ s, RunSupport w s := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨s,⟨r,_⟩,_⟩ := member_run h k
  exact ⟨_,r⟩

theorem support_fits (p : Permitted w) (h : RunSupport w t) : Fits w t := by
  obtain ⟨_,k,_⟩ := support_max p h
  have b := (domain.mp p).1
  have v : BaseStrong t ∧ Relative t ∧ TailBound w (t.val.drop 2) := by
    rcases k with ⟨e,_⟩|⟨u,q,_⟩
    · refine ⟨.inl e,?_,by rw [e];intro i;simp⟩
      intro r d j l y
      have a := y.bound_end;rw [code_n,len,e] at a
      have := y.width;have := y.start;simp at a;omega
    obtain ⟨_,m,a,_⟩ := decompose u
    obtain ⟨_,e,g⟩ := header u
    refine ⟨.inr u,q,?_⟩
    rw [a,e];exact tail_high b g (tail_chunks b m (fun _ f => (support_chunks p h _ f).le))
  obtain ⟨_,a,e⟩ := h
  exact ⟨v.1,v.2.1,attach p v.1 v.2.1 v.2.2 a (bound_best p a e v.2.2 le_rfl)⟩

theorem native_iff : Native w ↔ Internal w := by
  refine ⟨native_internal,fun k => ?_⟩
  have p := domain.mpr k
  obtain ⟨_,h⟩ := run_exists p
  exact ⟨k.1,_,support_fits p h⟩

theorem native_permitted : Native w ↔ Permitted w := native_iff.trans domain.symm

theorem large_high (b : Double w) (k : OverFour l)
    (p : ∀ i, z.drop i = [] ∨ w < z.drop i) : ∀ i, (l ++ z).drop i = [] ∨ w < (l ++ z).drop i := by
  induction l with
  | nil => exact p
  | cons a l ih =>
    intro i
    cases i with
    | zero => obtain ⟨_,rfl,_⟩ := b;exact .inr (List.Lex.rel (k _ List.mem_cons_self))
    | succ i => exact ih (fun _ m => k _ (List.mem_cons_of_mem _ m)) i

theorem large_chunks (b : Double w) (k : Pieces bs) (p : ∀ c ∈ bs, w < c) :
    ∀ i, bs.flatten.drop i = [] ∨ w < bs.flatten.drop i := by
  induction bs with
  | nil => simp
  | cons c bs ih =>
    have f := ih k.tail (fun _ m => p _ (List.mem_cons_of_mem _ m))
    intro i
    cases i with
    | zero => rw [List.drop_zero,List.flatten_cons];exact .inr ((p _ List.mem_cons_self).trans_le (pre_le (List.prefix_append _ _)))
    | succ i =>
      obtain ⟨_,rfl,a⟩ := k.head
      exact large_high b a f i

theorem support_le (p : Permitted w) (h : RunSupport w t) (f : Fits w s) : t.val ≤ s.val := by
  obtain ⟨b,_,u,e,k,q⟩ := f
  have d₀ := (domain.mp p).1
  obtain ⟨_,y⟩ := raw_witness k q d₀ e b.wide
  obtain ⟨v,m,z⟩ := y.minimum
  obtain ⟨v',a,o⟩ := h
  have same := a.unique (anchor_min y.input y.raw m)
  subst v'
  have len₀ : len v ≤ w.length+1 := by have := y.width;have := m.1.1;omega
  obtain ⟨_,g,_⟩ := best_bound y (v:=v.val) ⟨z,len₀⟩
  obtain ⟨c,r,_⟩ := best_tail_lt p a o
  rw [r,e] at g
  have v₀ : t.val ≤ s.val ++ w := (pre_le (List.prefix_append _ c)).trans g
  have l : t.val < s.val ++ w := v₀.lt_of_ne (by
    intro h
    obtain ⟨_,f,j⟩ := p
    obtain ⟨_,⟨n,_,w'⟩,_⟩ := member_run f j
    obtain rfl := RunSupport.unique (show RunSupport w t from ⟨_,a,o⟩) n
    have z' := b.wide
    rw [len,h,List.length_append] at w';unfold len at z';omega)
  by_contra! bad
  obtain ⟨l',eq⟩ := sandwich (c:=[]) (by rw [List.append_nil];exact bad.asymm) l
  rw [←eq] at l bad
  have v' := (append_iff _).mp l
  have bound₀ : ∀ i, (t.val.drop 2).drop i = [] ∨ w < (t.val.drop 2).drop i := by
    rcases (support_fits p ⟨_,a,o⟩).1 with g|g
    · simp [g]
    obtain ⟨_,sp,r',_⟩ := decompose g
    obtain ⟨_,a',j⟩ := header g
    rw [r',a'];exact large_high d₀ j (large_chunks d₀ sp (support_chunks p ⟨_,a,o⟩))
  have z' := bound₀ (len s-2)
  rw [List.drop_drop,Nat.add_sub_of_le b.wide,←eq,List.drop_left] at z'
  obtain rfl := z'.resolve_right (fun y => lt_asymm y v')
  exact bad.ne (List.append_nil _).symm

theorem least (p : Permitted w) (h : RunSupport w t) :
    IsLeast {v : Word | ∃ s : Expr, v = s.val ∧ Fits w s} t.val := by
  refine ⟨⟨_,rfl,support_fits p h⟩,?_⟩
  rintro _ ⟨_,rfl,f⟩;exact support_le p h f

end R5ZYFirst
