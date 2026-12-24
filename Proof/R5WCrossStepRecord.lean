import R5WCrossStepCheck
import R5WGoodPartPool

/-! 沿用冻结记录的数码与对编码。只放宽到已核对的跨层步。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WCrossStep
open R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {x r s g f : Old V} {z y i j : Num V} {a b : O H}
def Child (H : HeadData V) (a : O H) (r x : Old V) :=
  ∃ z y, Step R z y ∧ ((a = zero H ∧ r = numeral H z ∧ x = numeral H y) ∨
    (zero H < a ∧ ∃ g, Load R H r z g ∧ pack H a r y (put H g (phys R z) a) = x))

theorem zero_load (h : Step R z y) :
    Load R H (numeral H y) y (put H (emptyLog H) (phys R z) (zero H)) := by
  refine ⟨?_,.inl ⟨rfl,_,h.2,rfl⟩⟩
  intro i b e
  obtain ⟨rfl,rfl⟩ := one_entry.mp e
  exact ⟨Below.lt R h.1,fun _ e => (one_entry.mp e).2.symm⟩

theorem push_load (p : Load R H r z g) (h : Step R z y) :
    Load R H (pack H a r y (put H g (phys R z) a)) y (put H g (phys R z) a) := by
  refine ⟨?_,.inr ⟨_,_,rfl⟩⟩
  intro i b e
  rcases put_entry.mp e with t|⟨rfl,rfl⟩
  · obtain ⟨l,u⟩ := p.1 _ _ t
    exact ⟨l.trans (Below.lt R h.1),fun c w => u _ ((put_entry.mp w).resolve_right fun v => l.ne v.1)⟩
  exact ⟨Below.lt R h.1,fun c w => ((put_entry.mp w).resolve_left fun v => lt_irrefl _ (p.1 _ _ v).1).2.symm⟩

theorem inherit_slots (p : Load R H r z g) (h : Step R z y) :
    Slot R H (pack H a r y (put H g (phys R z) a)) i b ↔
      Slot R H r i b ∨ i = phys R z ∧ b = a := by
  rw [Load.slot R (push_load R p h),put_entry,Load.slot R p]

theorem Child.read (c : Child R H a r x) :
    ∃ z y g, Step R z y ∧ Load R H x y g ∧ Entry H g (phys R z) a ∧
      (zero H < a → ∀ i b, Slot R H x i b ↔ Slot R H r i b ∨ i = phys R z ∧ b = a) := by
  obtain ⟨z,y,h,⟨rfl,rfl,rfl⟩|⟨_,g,p,rfl⟩⟩ := c
  · exact ⟨_,_,_,h,zero_load R h,one_entry.mpr ⟨rfl,rfl⟩,fun t => (lt_irrefl _ t).elim⟩
  exact ⟨_,_,_,h,push_load R p h,put_entry.mpr (.inr ⟨rfl,rfl⟩),fun _ _ _ => inherit_slots R p h⟩


theorem child_def {a : X → O H} {r x : X → Old V} (names : BareRun.Named H) (pa : Term Γ (mark ∘ a)) (pr : Term Γ (old ∘ r))
    (px : Term Γ (old ∘ x)) : Def V Γ (fun v => Child R H (a v) (r v) (x v)) := by
  refine exN H ?_
  intro Y Δ π n z t
  refine exN H ?_
  intro Z Θ ρ k y w
  let l := n.trans k
  have e := test_def R names step_pr (z := z ∘ ρ) (k.term t) w
  simp only [R.left_pair,R.right_pair,comp_apply] at e
  refine e.and (((eq_mark (x := a ∘ π ∘ ρ) (y := fun _ => zero H) (l.term pa) (Term.const _)).and
    ((eq_old_def (y := numeral H ∘ z ∘ ρ) (l.term pr) (k.term t)).and
      (eq_old_def (y := numeral H ∘ y) (l.term px) w))).or
    ((lt_mark (x := fun _ => zero H) (y := a ∘ π ∘ ρ) (Term.const _) (l.term pa)).and (exOld H ?_)))
  intro W Λ σ u g b
  let m := l.trans u
  exact (load_def R names (x := r ∘ π ∘ ρ ∘ σ) (z := z ∘ ρ ∘ σ) (m.term pr) ((k.trans u).term t) b).and
    (push_def R names (a := a ∘ π ∘ ρ ∘ σ) (r := r ∘ π ∘ ρ ∘ σ) (y := y ∘ σ) (z := z ∘ ρ ∘ σ)
      (x := x ∘ π ∘ ρ ∘ σ) (m.term pa) (m.term pr) (u.term w) b ((k.trans u).term t) (m.term px))

def origin (names : BareRun.Named H) {u : Num V → Old V} (adm : Admissible H u) : Origin H where
  seed r := ∃ i, u i = r
  child := Child R H
  seeds := by
    obtain ⟨g,r⟩ := adm
    refine exN H ?_
    intro Y Δ π n i t
    exact (at_def H (g := fun _ => g) (r := π) (j := i) (Term.const _) t (n.term (.inl rfl))).congr
      fun _ => r.2 _ _
  children := child_def R names (a := fun v : (O H × Old V) × Old V => v.1.1)
    (r := fun v => v.1.2) (x := Prod.snd) (((show Term {mark} (mark (H := H)) from .inl rfl).fst old).fst old)
    ((Term.snd _ _).fst _) (Term.snd _ _)

/-- 旧池中任何名、任何母都不能落在跨层旧出口这个地址上。 -/
theorem no_old_stock {u : Num V → Old V} (names : BareRun.Named H) (ad : Admissible H u)
    (q : Reply R (row R y) (phys R z)) (l : phys R z < R5WBranches.base R y)
    (load : Load R H x y g) : ¬ (R5WFreeze.origin R names ad).stock x := by
  rintro ⟨_,_,_,c⟩
  obtain ⟨w,t,_,st,h,_⟩ := R5WFreeze.Child.read R c
  obtain rfl := (Load.unique R h load).1
  exact no_old_step R q l w st

theorem valid_pool {m : ℕ} {A : R5WCode.Decoder m} {d : Num V → Num V}
    (s : Source R A d) (p : InPool R d z) : Valid R z := by
  obtain ⟨i,e,h⟩ := p
  apply of_occurs R _ h
  rw [e];exact ((s.marked i).2.1.1 _ le_rfl).1

theorem ticket {m : ℕ} {A : R5WCode.Decoder m} {d : Num V → Num V} {u : Num V → Old V}
    (s : Source R A d) (w : ∀ i, R5WBlocks.member H R d (u i))
    (t : Ticket R H u x) : ∃ i, Child R H (zero H) (u i) x := by
  obtain ⟨i,z,y,h,c⟩ := R5WFreeze.ticket s w t
  have e := (c.resolve_right fun p => lt_irrefl _ p.1).2.1
  have p := w i
  rw [e,← inPool_iff] at p
  have seen := (s.atRoot R p).listed
  have v := valid_pool R s p
  obtain ⟨j,f,_⟩ := p
  rw [f] at seen
  exact ⟨i,z,y,lift_step R v seen (s.inspect j) (s.simple j) h,c⟩

open R5WGoodPart (Packed packed_unique packed_def)
open R5WArrivals
variable {n : Nat} {M : Thin.Model true (n+1) V}
theorem pool_bound (names : BareRun.Named M.toHeadData) {u : Num V → Old V}
    (ad : Admissible M.toHeadData u) (a : O M.toHeadData) :
    ∃ b : Old V, (∀ i, Mem (part V) (OldInduction.old M.toHeadData i) b) ∧
      ∀ t, t ≤ a → ∀ x r, (origin R names ad).source t r → Child R M.toHeadData t r x → Mem (part V) x b := by
  let H := M.toHeadData
  have ctx' := ((ctx names (ords H)).extend (nums H)).extend (nums H)
  let T := (O H × Num V) × Num V
  let Q := fun z : T × Old V => Packed R z.1.1.1 z.1.1.2 z.1.2 z.2
  have t : Term {mark} (mark (H := H)) := .inl rfl
  have q : Def V (up (up (up {mark} nat) nat) old) Q :=
    packed_def R names (a := fun z : T × Old V => z.1.1.1) (i := fun z => z.1.1.2)
      (y := fun z => z.1.2) (x := Prod.snd) (((t.fst _).fst _).fst _) (((Term.snd _ _).fst _).fst _)
        ((Term.snd _ _).fst _) (Term.snd _ _)
  obtain ⟨d,f⟩ := Image.double H.model (obj H (next H a)) (NatPlus.wObj H)
  obtain ⟨s,h⟩ := PairLex.unionSet H.model d
  obtain ⟨c,g⟩ := ctx'.collect s Q q
  obtain ⟨v,w⟩ := Image.double H.model (NatPlus.wObj H) c
  obtain ⟨b,k⟩ := PairLex.unionSet H.model v
  have natB (i) : Mem (part V) (OldInduction.old H i) b := (k _).mpr ⟨_,(w _).mpr (.inl rfl),NatPlus.mem H i⟩
  have natS (i) : Mem (part V) (OldInduction.old H i) s := (h _).mpr ⟨_,(f _).mpr (.inr rfl),NatPlus.mem H i⟩
  refine ⟨b,natB,?_⟩
  rintro t' l x r src ⟨z,y,_,⟨_,_,rfl⟩|⟨pos,j,m,rfl⟩⟩
  · exact natB _
  obtain ⟨_,p,issue,dom,i,atR⟩ := src.resolve_left fun e => pos.ne' e.1
  have box : Box (up (up {mark (H := H)} nat) nat) s ((t',i),y) := by
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f',e⟩,rfl⟩⟩,rfl⟩)
    · exact natS y
    · exact natS i
    obtain rfl : f' = mark := e
    exact (h (obj H t')).mpr ⟨_,(f _).mpr (.inl rfl),(lt_iff H _ _).mp ((lt_next_iff H _ _).mpr l)⟩
  have hit : Q (((t',i),y),pack H t' r y (put H j (phys R z) t')) := ⟨_,issue,dom,_,atR,_,_,m,rfl⟩
  obtain ⟨x,mx,px⟩ := g _ box ⟨_,hit⟩
  have eq : x = pack H t' r y (put H j (phys R z) t') := packed_unique R px hit
  exact (k _).mpr ⟨_,(w _).mpr (.inr rfl),eq ▸ mx⟩
end
end R5WCrossStep
