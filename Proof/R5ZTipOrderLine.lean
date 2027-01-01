import R5ZTipOrderCore

namespace R5ZTipOrder
open R5ZTipStruct
variable {X : Type} {S : Side X}

structure Domain (X : Type) where
  tip : Tip X → Prop
  tree : Tree X → Prop
  packet : Packet X → Prop

def Charge (D : Domain X) (c : List (ℕ × Packet X)) := All (fun x => D.packet x.2) c

noncomputable def next (S : Side X) (D : Domain X) : Domain X where
  tip
    | .dual => True
    | .odd _ c h => Charge D c ∧ All D.tree h
    | .even _ b w => Fits S b w.length ∧ All D.packet w
  tree | .mk t p => D.tip t ∧ D.packet p
  packet | .mk l _ => All D.tree l

noncomputable def depth (S : Side X) : ℕ → Domain X
  | 0 => ⟨fun _ => False,fun _ => False,fun _ => False⟩
  | n+1 => next S (depth S n)

noncomputable def Valid (S : Side X) : Domain X :=
  ⟨fun t => ∃ n, (depth S n).tip t,fun t => ∃ n, (depth S n).tree t,
    fun p => ∃ n, (depth S n).packet p⟩

structure Sub (A B : Domain X) : Prop where
  tip : ∀ {x}, A.tip x → B.tip x
  tree : ∀ {x}, A.tree x → B.tree x
  packet : ∀ {x}, A.packet x → B.packet x

theorem mono (S : Side X) {i j : ℕ} (h : i ≤ j) : Sub (depth S i) (depth S j) := by
  induction i generalizing j with
  | zero => exact ⟨fun a => False.elim a,fun a => False.elim a,fun a => False.elim a⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have d := ih (Nat.le_of_succ_le_succ h)
      constructor
      · rintro (_|⟨_,_,_⟩|⟨_,_,_⟩) a
        · trivial
        · exact ⟨fun _ u => d.packet (a.1 _ u),fun _ u => d.tree (a.2 _ u)⟩
        exact ⟨a.1,fun _ u => d.packet (a.2 _ u)⟩
      · rintro ⟨_,_⟩ a;exact ⟨d.tip a.1,d.packet a.2⟩
      rintro ⟨_,_⟩ a;exact fun _ u => d.tree (a _ u)

variable [LinearOrder X] [SizeOf X] {D : Domain X}
structure Lines (S : Side X) (D : Domain X) [LinearOrder X] [SizeOf X] : Prop where
  tip : Line D.tip (tips S)
  tree : Line D.tree (trees S)
  packet : Line D.packet (packets S)

omit [LinearOrder X] [SizeOf X] in
theorem same_kind {a b : Tip X} (h : a.k = b.k) :
    (a = .dual ∧ b = .dual) ∨
    (∃ i c d u v, a = .odd i c u ∧ b = .odd i d v) ∨
    (∃ k x y w z, a = .even k x w ∧ b = .even k y z) := by
  cases a with
  | dual =>
    cases b with
    | dual => exact .inl ⟨rfl,rfl⟩
    | odd => simp only [Tip.k,doubleHost] at h;omega
    | even k => exact (k.property.2 h.symm).elim
  | odd i c u =>
    cases b with
    | dual => simp only [Tip.k,doubleHost] at h;omega
    | odd j d v =>
      simp only [Tip.k] at h
      obtain rfl : i = j := by omega
      exact .inr (.inl ⟨_,_,_,_,_,rfl,rfl⟩)
    | even k => have := k.property.1;simp only [Tip.k] at h;omega
  | even k =>
    cases b with
    | dual => exact (k.property.2 h).elim
    | odd => have := k.property.1;simp only [Tip.k] at h;omega
    | even j =>
      obtain rfl : k = j := Subtype.ext h
      exact .inr (.inr ⟨_,_,_,_,_,rfl,rfl⟩)

theorem next_tip (k : Sound S) (d : Lines S D) : Line (next S D).tip (tips S) := by
  have o := ((raw (A:=ℕ)).pair d.packet).list.pair d.tree.list
  have e := k.line d.packet
  have odd {i c u} (a : (next S D).tip (.odd i c u)) :
      All (fun x : ℕ × Packet X => True ∧ D.packet x.2) c ∧ All D.tree u :=
    ⟨fun x m => ⟨trivial,a.1 x m⟩,a.2⟩
  constructor
  · intro x a
    rw [tip_eq,lt_self_iff_false,false_or,and_iff_right rfl]
    cases x with
    | dual => exact id
    | odd i c u => exact o.ir (a:=(c,u)) (odd a)
    | even i b w => exact e.ir (a:=(b,w)) a
  · intro x y a b
    rw [tip_eq,tip_eq]
    rcases lt_trichotomy x.k y.k with l|l|l
    · exact .inl (.inl l)
    · rcases same_kind l with ⟨rfl,rfl⟩|⟨i,c,f,u,v,rfl,rfl⟩|⟨i,x,y,w,z,rfl,rfl⟩
      · exact .inr (.inl rfl)
      · rcases o.tri (a:=(c,u)) (b:=(f,v)) (odd a) (odd b) with g|g|g
        · exact .inl (.inr ⟨rfl,g⟩)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g;exact .inr (.inl rfl)
        exact .inr (.inr (.inr ⟨rfl,g⟩))
      rcases e.tri (a:=(x,w)) (b:=(y,z)) a b with g|g|g
      · exact .inl (.inr ⟨rfl,g⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g;exact .inr (.inl rfl)
      exact .inr (.inr (.inr ⟨rfl,g⟩))
    exact .inr (.inr (.inl l))
  intro x y z a b c
  rw [tip_eq,tip_eq,tip_eq]
  rintro (l|⟨l,g⟩) (m|⟨m,s⟩)
  · exact .inl (l.trans m)
  · exact .inl (l.trans_eq m)
  · exact .inl (l.trans_lt m)
  refine .inr ⟨l.trans m,?_⟩
  rcases same_kind l with ⟨rfl,rfl⟩|⟨i,d₁,d₂,u,v,rfl,rfl⟩|⟨i,x,y,w,q,rfl,rfl⟩
  · exact False.elim g
  · rcases same_kind m with ⟨j,_⟩|⟨_,_,d₃,_,t,j,rfl⟩|⟨_,_,_,_,_,j,_⟩ <;> cases j
    exact o.tr (a:=(d₁,u)) (b:=(d₂,v)) (c:=(d₃,t)) (odd a) (odd b) (odd c) g s
  rcases same_kind m with ⟨j,_⟩|⟨_,_,_,_,_,j,_⟩|⟨_,_,z,_,r,j,rfl⟩ <;> cases j
  exact e.tr (a:=(x,w)) (b:=(y,q)) (c:=(z,r)) a b c g s

theorem lines (k : Sound S) (n : ℕ) : Lines S (depth S n) := by
  induction n with
  | zero => constructor <;> constructor <;> intro x a <;> intros <;> contradiction
  | succ n ih =>
    refine ⟨next_tip k ih,?_,?_⟩
    · apply (ih.tip.pair ih.packet).pull (f:=fun | .mk t p => (t,p))
      · rintro ⟨_,_⟩ h;exact h
      · rintro ⟨_,_⟩ ⟨_,_⟩ h;obtain ⟨rfl,rfl⟩ := Prod.mk.inj h;rfl
      rintro ⟨_,_⟩ ⟨_,_⟩;exact tree_eq S
    apply (ih.tree.list.pair raw).pull (f:=fun | .mk l x => (l,x))
    · rintro ⟨_,_⟩ h;exact ⟨h,trivial⟩
    · rintro ⟨_,_⟩ ⟨_,_⟩ h;obtain ⟨rfl,rfl⟩ := Prod.mk.inj h;rfl
    rintro ⟨_,_⟩ ⟨_,_⟩;exact packet_eq S

omit [LinearOrder X] [SizeOf X] in
theorem union {A : Type} {r : A → A → Prop} (P : ℕ → A → Prop)
    (h : ∀ i, Line (P i) r) (m : ∀ ⦃i j⦄, i ≤ j → ∀ ⦃x⦄, P i x → P j x) :
    Line (fun x => ∃ i, P i x) r := by
  constructor
  · rintro _ ⟨i,a⟩;exact (h i).ir a
  · rintro _ _ ⟨i,a⟩ ⟨j,b⟩;exact (h (max i j)).tri (m (by omega) a) (m (by omega) b)
  rintro _ _ _ ⟨i,a⟩ ⟨j,b⟩ ⟨l,c⟩
  exact (h (max i (max j l))).tr (m (by omega) a) (m (by omega) b) (m (by omega) c)

theorem Sound.lines (k : Sound S) : Lines S (Valid S) := by
  constructor
  · exact union (fun n => (depth S n).tip) (fun n => (R5ZTipOrder.lines k n).tip) (fun _ _ h _ => (mono S h).tip)
  · exact union (fun n => (depth S n).tree) (fun n => (R5ZTipOrder.lines k n).tree) (fun _ _ h _ => (mono S h).tree)
  exact union (fun n => (depth S n).packet) (fun n => (R5ZTipOrder.lines k n).packet) (fun _ _ h _ => (mono S h).packet)

theorem localOrder (k : Sound S) {pool : List (Tip X)} (a : All (Valid S).tip pool) :
    R5ZTipCompress.LocalOrder (less S) pool := by
  have o := k.lines.tip
  constructor
  · intro x i;simpa [less] using o.ir (a x i)
  · intro x i y j;simpa using o.tri (a x i) (a y j)
  intro x i y j z l;simpa using o.tr (a x i) (a y j) (a z l)
end R5ZTipOrder
