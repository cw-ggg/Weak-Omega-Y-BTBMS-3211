import R5ZHZYClockPack
/-! 用序列的相邻项分段。每段的最后一切占据固定的末列。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYClock.Sample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {P : O H → Prop} (s : Sample H P) (q : O H)

def segment (x : O H) (i : Num V) :=
  letI := numOrder H
  x ≤ s.seq i ∧ ∀ j, j < i → s.seq j < x

theorem upper_def {x : X → O H} {n : X → Num V}
    (a : Term Γ (mark ∘ x)) (b : Term Γ (nat ∘ n)) :
    Def V Γ (fun z => x z ≤ s.seq (n z)) := by
  have d := s.read.comp n (Θ:=Γ) (by rintro _ rfl;exact b)
  exact d.bind (bounded H) (S:=fun z => x z.1 ≤ z.2)
    (le_mark (x:=x ∘ Prod.fst) (y:=Prod.snd) (a.fst _) (Term.snd _ _))

theorem seg_def {x : X → O H} {n : X → Num V}
    (a : Term Γ (mark ∘ x)) (b : Term Γ (nat ∘ n)) :
    Def V Γ (fun z => s.segment (x z) (n z)) := by
  letI := numOrder H
  refine (s.upper_def (x:=x) (n:=n) a b).and (allNum H ?_)
  intro Y Δ π m j k
  exact (Def.mem k (m.term b)).imp (((s.upper_def (x:=x ∘ π) (n:=j) (m.term a) k).neg).congr
    fun _ => not_le)

theorem seg_exists {x : O H} (a : P x) : ∃ i, s.segment x i := by
  letI := numOrder H
  obtain ⟨i,h,l⟩ := leastNum H (s.upper_def (x:=fun _ => x) (n:=id) (Term.const _) (.inl rfl)) (s.covers x a)
  exact ⟨i,h,fun j u => lt_of_not_ge (l j u)⟩

theorem seg_mono {x y : O H} {i j : Num V} (l : x ≤ y) (a : s.segment x i) (b : s.segment y j) :
    letI := numOrder H; i ≤ j := by
  letI := numOrder H
  exact le_of_not_gt fun t => (a.2 j t).not_ge (l.trans b.1)

def code (x y : O H) := ∃ i, s.segment x i ∧
  ((s.seq i = x ∧ pos q i q le_rfl = y) ∨ (s.seq i ≠ x ∧ ∃ h, pos q i x h = y))

theorem code_def {x y : X → O H} (a : Term Γ (mark ∘ x)) (b : Term Γ (mark ∘ y)) :
    Def V Γ (fun z => s.code q (x z) (y z)) := by
  obtain ⟨g,t⟩ := matrix q
  refine Def.existsNum H ?_
  intro Y Δ π m i k
  have e : Def V Δ (fun z => s.seq (i z) = x (π z)) := by
    apply Def.comp s.read (fun z => (i z,x (π z)))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact m.term a
    obtain rfl : j = nat := hj
    exact k
  have r : Def V Δ (fun z => pos q (i z) q le_rfl = y (π z)) :=
    (t.read (n:=i) (x:=fun _ => q) (y:=y ∘ π) k (Term.const _) (m.term b)).congr
      fun _ => ⟨fun ⟨_,p⟩ => p,fun p => ⟨le_rfl,p⟩⟩
  exact (s.seg_def (x:=x ∘ π) (n:=i) (m.term a) k).and ((e.and r).or
    (e.neg.and (t.read (n:=i) (x:=x ∘ π) (y:=y ∘ π) k (m.term a) (m.term b))))

theorem unique {x y z : O H} (a : s.code q x y) (b : s.code q x z) : y = z := by
  letI := numOrder H
  obtain ⟨i,r,t⟩ := a
  obtain ⟨j,l,u⟩ := b
  obtain rfl := le_antisymm (s.seg_mono le_rfl r l) (s.seg_mono le_rfl l r)
  rcases t with ⟨e,rfl⟩|⟨e,_,rfl⟩ <;> rcases u with ⟨f,rfl⟩|⟨f,_,rfl⟩
  · rfl
  · exact (f e).elim
  · exact (e f).elim
  rfl

theorem anchor (i : Num V) : s.code q (s.seq i) (pos q i q le_rfl) :=
  ⟨i,⟨le_rfl,fun _ l => s.strict l⟩,.inl ⟨rfl,rfl⟩⟩

theorem total (bd : ∀ x, P x → x < q) {x : O H} (a : P x) : ∃ y, s.code q x y := by
  obtain ⟨i,l⟩ := s.seg_exists a
  by_cases e : s.seq i = x
  · exact ⟨_,i,l,.inl ⟨e,rfl⟩⟩
  exact ⟨_,i,l,.inr ⟨e,(bd x a).le,rfl⟩⟩

theorem ordered {x y u v : O H} (hx : x < q) (l : x < y)
    (a : s.code q x u) (b : s.code q y v) : u < v := by
  letI := numOrder H
  obtain ⟨i,r,t⟩ := a
  obtain ⟨j,k,w⟩ := b
  rcases (s.seg_mono l.le r k).eq_or_lt with rfl|h
  · rcases t with ⟨e,_⟩|⟨_,_,rfl⟩
    · exact (l.not_ge (k.1.trans_eq e)).elim
    rcases w with ⟨_,rfl⟩|⟨_,_,rfl⟩
    · exact pos_lt (.inr ⟨rfl,hx⟩)
    exact pos_lt (.inr ⟨rfl,l⟩)
  rcases t with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rcases w with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> exact pos_lt (.inl h)
/-- 向右留空不会使切退到旧时刻之前。 -/
theorem pos_ge (n : Num V) (x : O H) (h : x ≤ q) : x ≤ pos q n x h := by
  obtain ⟨g,t⟩ := matrix q
  let D := fun z => ∃ y, (∃ l, pos q n z l = y) ∧ y < z
  have p : Def V {mark} D := by
    have a : Term {mark} (mark (H:=H)) := .inl rfl
    refine exOrd ?_
    intro Y Δ π m y v
    exact (t.read (n:=fun _ => n) (x:=π) (y:=y) (Term.const _) (m.term a) v).and
      (lt_mark (x:=y) (y:=π) v (m.term a))
  apply le_of_not_gt
  intro l
  obtain ⟨z,⟨_,⟨a,rfl⟩,k⟩,low⟩ := least_ord p ⟨x,_,⟨h,rfl⟩,l⟩
  exact low _ k ⟨_,⟨k.le.trans a,rfl⟩,pos_lt (.inr ⟨rfl,k⟩)⟩

theorem code_ge {x y : O H} (hx : x ≤ q) (a : s.code q x y) : x ≤ y := by
  rcases a with ⟨n,_,⟨e,rfl⟩|⟨_,h,rfl⟩⟩
  · exact hx.trans (pos_ge q n _ le_rfl)
  exact pos_ge q n _ h

variable (f : O H)

def adjust (x y : O H) := x ≤ f ∧ x = y ∨ f < x ∧ s.code q x y

theorem adjust_def {x y : X → O H} (a : Term Γ (mark ∘ x)) (b : Term Γ (mark ∘ y)) :
    Def V Γ (fun z => s.adjust q f (x z) (y z)) :=
  ((le_mark (x:=x) (y:=fun _ => f) a (Term.const _)).and (eq_mark a b)).or
    ((lt_mark (x:=fun _ => f) (y:=x) (Term.const _) a).and (s.code_def q a b))

theorem single {x y z : O H} (a : s.adjust q f x y) (b : s.adjust q f x z) : y = z := by
  rcases a with ⟨h,rfl⟩|⟨h,l⟩ <;> rcases b with ⟨k,rfl⟩|⟨k,u⟩
  · rfl
  · exact (k.not_ge h).elim
  · exact (h.not_ge k).elim
  exact s.unique q l u

theorem inc {x y u v : O H} (hy : y < q) (l : x < y)
    (a : s.adjust q f x u) (b : s.adjust q f y v) : u < v := by
  rcases a with ⟨_,rfl⟩|⟨h,e⟩ <;> rcases b with ⟨k,rfl⟩|⟨_,g⟩
  · exact l
  · exact l.trans_le (s.code_ge q hy.le g)
  · exact ((h.trans l).not_ge k).elim
  exact s.ordered q (l.trans hy) l e g
end
end R5ZHZYClock.Sample
