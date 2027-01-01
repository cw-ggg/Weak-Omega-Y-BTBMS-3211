import R5ZRenameBTFullBank
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

abbrev Head (E : Forest) (c : ColAddr) (p : ℕ) := (parents E c)[0]? = some p
abbrev Above (E : Forest) (c : ColAddr) (q : ℕ) := ∃ a, Head E c a ∧ q < a

/-- 紧前位置到活动挂点，或刚退出的弱区所造成的即时严格比较。 -/
structure Lead (E : Forest) (c : ColAddr) (p : ℕ) : Prop where
  path : Base E c (c.num 0-1) p
  split : ∀ i o, Base E c (c.num 0-1) i → c.resolve 0 i = some o →
    Base E c p i ∨ ∃ a, Head E o a ∧ p ≤ a

structure Entry (R : Forest → Forest → Prop) (E F : Forest) (c z : ColAddr) (u v : Forward) (g : ℕ → ℕ)
    : Prop where
  bank : Bank R E F c z u v g
  link : Link u v g
  old : c.num 0 = u.length
  new : z.num 0 = v.length
  zero : Live u 0
  fix : g 0 = 0
  start : ∃ p, Live u p ∧ Lead E c p ∧ Lead F z (g p) ∧
    (∀ q, Head E c q → q ≤ p) ∧ (∀ i o q, Head F z q → Base F z (z.num 0-1) i →
      z.resolve 0 i = some o → Base F z (g p) i ∨ Above F o q)

theorem base_step (r : z.resolve 0 p = some w) (h : Head F w q) :
    Edge F (actualKeys F) z [] p q := by
  refine ⟨w,r,?_⟩;rw [Scan.resp_eq_parents,cursor_nil_right];exact h

theorem base_forward (b : Bank R E F c z u v g) (l : Live u p) (j : Base E c p q) :
    Live u q ∧ Base F z (g p) (g q) := by
  induction j with
  | refl => exact ⟨l,.refl⟩
  | tail _ y ih =>
    obtain ⟨o,res,d⟩ := y
    rw [Scan.resp_eq_parents,cursor_nil_right] at d
    obtain ⟨w,v,s,t,f,n,es,x,z,b,h',_⟩ := b _ ih.1
    obtain rfl := Option.some.inj (res.symm.trans x)
    have m := h'.slot b 0
    exact ⟨m.2 _ d,ih.2.tail (base_step z (by rw [Head,m.1,d];rfl))⟩

theorem Entry.first (e : Entry R E F c z u v g) (h : Head E c q) (a : InL E) :
    Base F z (z.num 0-1) (g q) := by
  obtain ⟨p,l,r,t,k,_⟩ := e.start
  have j := base_interval a (previous_paid a h) (k _ h) (path_le a.1 r.path)
  exact t.path.trans (base_forward e.bank l j).2

theorem Entry.back (e : Entry R E F c z u v g) (h : Head F z q) (path : Base F z (z.num 0-1) i)
    (r : z.resolve 0 i = some w) :
    Above F w q ∨ ∃ j, Live u j ∧ Base E c (c.num 0-1) j ∧ g j = i := by
  obtain ⟨p,l,r',_,_,y⟩ := e.start
  rcases y i w q h path r with x|t
  · right;clear y r path
    induction x with
    | refl => exact ⟨p,l,r'.path,rfl⟩
    | tail _ b ih =>
      obtain ⟨j,r,k,rfl⟩ := ih
      obtain ⟨o,res,d⟩ := b
      rw [Scan.resp_eq_parents,cursor_nil_right] at d
      obtain ⟨w,v,s,t,f,n,es,x,z,b,h',_⟩ := e.bank _ r
      obtain rfl := Option.some.inj (res.symm.trans z)
      rw [(h'.slot b 0).1] at d
      obtain ⟨_,d₁,rfl⟩ := Option.map_eq_some_iff.mp d
      exact ⟨_,(h'.slot b 0).2 _ d₁,k.tail (base_step x d₁),rfl⟩
  exact .inl t
end R5ZRenameBTFull
