import R5ZHZYClockShift
/-! 只改最后非空块的付费后段。保留初切、所有裸切和中切的地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace R5ZHZYClock
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose R5ZHZYScan R5ZHZYScan.Times
open R5ZHZYCore (Clock RawData address)
open R5ZHZYTrace (Tab)
open R5ZHZYPanel (Narrow LastBlock Cofinal Finish)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {M : Bare.Ground V}
  {X : Input M.toHeadData R d u (k+1) b} (D : Clock X) (i : Fin (k+1))
local notation "H₀" => M.toHeadData

def used (f x : O H₀) := f < x ∧ ∃ e, before X.code 0 e ∧ D.block e = i ∧ D.tick e = x

theorem used_def (f : O H₀) : Def V {mark} (used D i f) := by
  have t : Term {mark} (mark (H:=H₀)) := .inl rfl
  exact (lt_mark (x:=fun _ => f) (y:=id) (Term.const _) t).and
    ((D.read i Prod.snd Prod.fst (Term.snd _ _) (t.fst _)).ex X.layout.events.cover)

theorem in_last (last : LastBlock D i) {e t : X.E}
    (a : before X.code 0 e) (b : before X.code 0 t) (eq : D.block e = i) (l : e < t) :
    D.block t = i ∧ D.tick e < D.tick t := by
  have m := D.lt e t a b l
  rw [eq] at m
  rcases Prod.Lex.lt_iff.mp m with h|⟨h,k⟩
  · exact ((last t b).not_gt h).elim
  exact ⟨h.symm,k⟩

variable {D i} {f q : O M.toHeadData} (s : Sample M.toHeadData (used D i f))
  (bd : ∀ e, before X.code 0 e → D.block e = i → D.tick e < q)

include s bd in
theorem replacement : ∃ E : Clock X, E.block = D.block ∧
    (∀ e, before X.code 0 e → D.block e = i → s.adjust q f (D.tick e) (E.tick e)) ∧
    ∀ e, D.block e ≠ i → E.tick e = D.tick e := by
  classical
  have bound : ∀ x, used D i f x → x < q := by
    rintro _ ⟨_,e,a,l,rfl⟩
    exact bd e a l
  have all (e) : ∃ y, (before X.code 0 e → D.block e = i → s.adjust q f (D.tick e) y) ∧
      (D.block e ≠ i → y = D.tick e) := by
    by_cases h : before X.code 0 e ∧ D.block e = i ∧ f < D.tick e
    · obtain ⟨y,c⟩ := s.total q bound (x:=D.tick e) ⟨h.2.2,e,h.1,h.2.1,rfl⟩
      exact ⟨y,fun _ _ => .inr ⟨h.2.2,c⟩,fun u => (u h.2.1).elim⟩
    exact ⟨_,fun a b => .inl ⟨le_of_not_gt fun k => h ⟨a,b,k⟩,rfl⟩,fun _ => rfl⟩
  choose t v w using all
  refine ⟨⟨D.block,t,?_,?_⟩,rfl,v,w⟩
  · intro e r a b l
    apply Prod.Lex.lt_iff.mpr
    rcases Prod.Lex.lt_iff.mp (D.lt _ _ a b l) with k|⟨k,u⟩
    · exact .inl k
    refine .inr ⟨k,?_⟩
    change D.block e = D.block r at k
    by_cases h : D.block r = i
    · exact s.inc q f (bd r b h) u (v e a (k.trans h)) (v r b h)
    change t e < t r
    rw [w e (k ▸ h),w r h]
    exact u
  intro Y Δ j e y m n
  by_cases h : j = i
  · subst j
    have r : Def V Δ (fun z => ∃ x, (before X.code 0 (e z) ∧ D.block (e z) = i ∧ D.tick (e z) = x) ∧
        s.adjust q f x (y z)) := by
      refine exOrd ?_
      intro Z Θ π l x p
      exact (D.read i (e ∘ π) x (l.term m) p).and
        (s.adjust_def q f (x:=x) (y:=y ∘ π) p (l.term n))
    refine r.congr fun z => ⟨?_,?_⟩
    · rintro ⟨_,⟨a,b,rfl⟩,c⟩
      exact ⟨a,b,s.single q f (v _ a b) c⟩
    rintro ⟨a,b,c⟩
    exact ⟨_,⟨a,b,rfl⟩,c ▸ v _ a b⟩
  refine (D.read j e y m n).congr fun z => and_congr_right fun _ => and_congr_right fun b => ?_
  rw [w _ (b ▸ h)]

def Support (D : Clock X) := ∃ u : Old V,
    (∀ x, Mem (part V) x u → ∃ e, before X.code 0 e ∧ D.name e = x) ∧
    ∀ e, before X.code 0 e → ∃ t, before X.code 0 t ∧ e ≤ t ∧ Mem (part V) (D.name t) u

theorem Support.cofinal (a : Support D) (B : Tab H₀ (k+1)) : Cofinal D B := by
  obtain ⟨s,p,c⟩ := a
  exact ⟨fun x => Mem (part V) x s,⟨1,.mem 0 1,fun _ => s,fun _ => Iff.rfl⟩,p,c⟩

/-- 任意表都能读到全部标定末列。选取实切的序列本身只要求外层可读。 -/
theorem retime (n : Narrow D) : ∃ E : Clock X, E.block = D.block ∧
    (∀ e, e ≤ middle X.code → E.tick e = D.tick e) ∧
    Support E := by
  obtain ⟨i,last,⟨q,h⟩,⟨a,la,ia⟩,many⟩ := n
  obtain ⟨t,lt,it,mt⟩ : ∃ t, before X.code 0 t ∧ D.block t = i ∧ middle X.code ≤ t := by
    rcases le_or_gt (middle X.code) a with l|l
    · exact ⟨a,la,ia,l⟩
    exact ⟨_,by trivial,(in_last D i last la (by trivial : before X.code 0 (middle X.code)) ia l).1,le_rfl⟩
  let f := D.tick t
  let P := used D i f
  have ne : ∃ x, P x := by
    obtain ⟨e,b,l⟩ := many _ lt
    obtain ⟨r,u⟩ := in_last D i last lt b it l
    exact ⟨_,u,e,b,r,rfl⟩
  have move : ∀ x, P x → ∃ y, P y ∧ x < y := by
    rintro _ ⟨v,e,b,r,rfl⟩
    obtain ⟨e',b',l⟩ := many _ b
    obtain ⟨r',u⟩ := in_last D i last b b' r l
    exact ⟨_,⟨v.trans u,e',b',r',rfl⟩,u⟩
  obtain ⟨w⟩ := sample X.names X.h (used_def D i f) ne move q
    (by rintro _ ⟨_,e,b,r,rfl⟩;exact h e b r)
  obtain ⟨E,blocks,rel,same⟩ := replacement w h
  refine ⟨E,blocks,?_,?_⟩
  · intro e l
    by_cases r : D.block e = i
    case neg => exact same e r
    have b : before X.code 0 e := (l.trans mt).eq_or_lt.elim (fun eq => eq.symm ▸ lt)
      (fun k => earlier _ k (grows _ lt))
    have low : D.tick e ≤ f := (l.trans mt).eq_or_lt.elim (fun eq => eq.symm ▸ le_rfl)
      (fun k => (in_last D i last b lt r k).2.le)
    exact w.single q f (rel e b r) (.inl ⟨low,rfl⟩)
  obtain ⟨u,v⟩ := anchor_set q i
  have event (j) : ∃ e, before X.code 0 e ∧ D.block e = i ∧ D.tick e = w.seq j ∧
      E.name e = address i (pos q j q le_rfl) := by
    obtain ⟨l,e,b,r,eq⟩ := w.real j
    refine ⟨e,b,r,eq,?_⟩
    have m : E.tick e = pos q j q le_rfl := w.single q f (rel e b r) (by rw [eq];exact .inr ⟨l,w.anchor q j⟩)
    change address (E.block e) (E.tick e) = _
    rw [blocks,r,m]
  refine ⟨u,?_,?_⟩
  · intro y my
    obtain ⟨j,rfl⟩ := (v y).mp my
    obtain ⟨e,b,_,_,eq⟩ := event j
    exact ⟨e,b,eq⟩
  intro e b
  obtain ⟨j,m⟩ : ∃ j, D.block e = i → D.tick e ≤ w.seq j := by
    by_cases r : D.block e = i ∧ f < D.tick e
    · obtain ⟨j,m⟩ := w.covers _ ⟨r.2,e,b,r.1,rfl⟩
      exact ⟨j,fun _ => m⟩
    exact ⟨R.zero,fun u => (le_of_not_gt fun l => r ⟨u,l⟩).trans (w.real _).1.le⟩
  obtain ⟨e',b',r',eq,p⟩ := event j
  refine ⟨e',b',le_of_not_gt ?_,(v _).mpr ⟨j,p.symm⟩⟩
  intro l
  obtain ⟨r,g⟩ := in_last D i last b' b r' l
  exact g.not_ge ((m r).trans_eq eq.symm)

/-- 所有输入只要给出任一初步时钟，都能换成带 Finish 的时钟。 -/
theorem normalize (D : Clock X) : ∃ E : Clock X, E.block = D.block ∧
    (∀ e, e ≤ middle X.code → E.tick e = D.tick e) ∧ (Narrow E → Support E) := by
  by_cases n : Narrow D
  · obtain ⟨E,b,p,c⟩ := retime n
    exact ⟨E,b,p,fun _ => c⟩
  exact ⟨D,rfl,fun _ _ => rfl,fun m => (n m).elim⟩
end
end R5ZHZYClock
