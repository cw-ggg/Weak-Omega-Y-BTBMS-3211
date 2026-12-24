import R5WSelectionRun
import R5WLimits

/-! 相邻和极限测试沿同一张图转移。内部有限覆盖的原代表可能已经落选，
每个实际出现的来源名另取一名已选代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WLimits R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ}
  {P : Setup C H n K S} {g : U} {T : E → Fibre H K S}

theorem representatives (P : Setup C H n K S) (g : U) (e : E) {d : Num V → Old V}
    (r : Eval V {nat} old d) : ∃ v, Eval V {nat} old v ∧
    ∀ i x, P.picked (view V g) e x → (P.raw e).name x = (P.raw e).name (d i) →
      P.picked (view V g) e (v i) ∧ (P.raw e).name (v i) = (P.raw e).name (d i) := by
  let L := fun i x => P.picked (view V g) e x ∧ (P.raw e).name x = (P.raw e).name (d i)
  let Γ := up {nat (V := V)} (old (V := V))
  have q : Def V Γ (fun z => L z.1 z.2) := by
    refine (P.picked_def (known_view (Term.const g)) (e := fun _ => e) (x := Prod.snd)
      (Term.const _) (Term.snd _ _)).and ?_
    refine (r.fst old).bind (olds H) (S := fun z => (P.raw e).name z.1.2 = (P.raw e).name z.2) ?_
    have f := P.test (Γ := up Γ (old (V := V))) (W := fun _ => view V g)
      (known_view (Term.const g)) (e := fun _ => e) (Term.const _)
    have a := f.name (x := fun z => z.1.2) ((Term.snd _ _).fst _)
    have b := f.name (x := Prod.snd) (Term.snd _ _)
    exact (b.bind (bounded H) a).congr fun _ => (strict_tag H).injective.eq_iff
  have t : Term {nat} (nat (V := V)) := .inl rfl
  have lift {X : Type} {Δ : Set (X → U)} {j : X → Num V} {y : X → Old V}
      (u : Term Δ (nat ∘ j)) (v : Term Δ (old ∘ y)) : Def V Δ (fun z => L (j z) (y z)) := by
    apply q.comp (fun z => (j z,y z))
    rintro _ (rfl|⟨⟨a,h⟩,rfl⟩)
    · exact v
    obtain rfl : a = nat := h
    exact u
  let Q := fun i x => Opt P.p (L i) x ∨ (¬∃ y, L i y) ∧ NatPlus.wObj H = x
  have opt := opt_def P.p (Γ := Γ) (P := fun z => L z.1) (y := Prod.snd) (Term.snd _ _)
    (lift (j := fun z : (Num V × Old V) × Old V => z.1.1) (y := Prod.snd) ((t.fst old).fst old) (Term.snd _ _))
  have sm : Def V Γ (fun z => Q z.1 z.2) := opt.or (((q.ex (olds H)).neg.fst old).and
    (eq_old_def (x := fun _ => NatPlus.wObj H) (y := Prod.snd) (Term.const _) (Term.snd _ _)))
  have total (i) : ∃ v, ∀ x, Q i x ↔ v = x := by
    by_cases h : ∃ y, L i y
    · obtain ⟨v,o,k⟩ := opt_unique P.p (P := L i)
        (lift (j := fun _ => i) (y := id) (Term.const _) (.inl rfl)) h
      exact ⟨v,fun x => ⟨fun u => (k x (u.resolve_right (fun b => b.1 h))).symm,
        by rintro rfl;exact .inl o⟩⟩
    exact ⟨_,fun x => ⟨fun u => (u.resolve_left (fun b => h ⟨_,b.1⟩)).2,fun b => .inr ⟨h,b⟩⟩⟩
  choose v w using total
  exact ⟨v,sm.congr (fun _ => w _ _),fun i x h e =>
    (((w i _).mpr rfl).resolve_right (fun a => a.1 ⟨x,h,e⟩)).1⟩

namespace Covers
variable {M : Thin.Model true (n+1) V} {P : Setup C M.toHeadData n K S}
  {T : E → Fibre M.toHeadData K S} (w : Covers P g T) (d : TableData C T) (r : P.run g)
  {u e : E} {a : Label M.toHeadData}
include w r

theorem selected (u : E) (x : Old V) (h : P.picked (view V g) u x) :
    (P.raw u).name x = (T u).name x := by
  obtain ⟨_,c,rfl⟩ := P.picked_bad r h
  exact (w.val u _ (c.2.1 _).1.1).1

theorem incoming (l : Adjacent u e) (a : Label M.toHeadData) :
    Incoming P g u e a = Incoming (refill P T d) g u e a := by
  funext x
  unfold Incoming
  rw [← w.picked d]
  apply propext
  refine and_congr_right fun p => ?_
  have live := (P.inter r e ⟨⟨_,l.1⟩⟩ x).mpr fun j m => prior_pick M P r (l.2 j m) _ p
  rw [w.selected r _ _ p,(w.val e x live.1).1]
  rfl

theorem few (l : Adjacent u e) (b : Old V) (h : Few P g u e a b) :
    Few (refill P T d) g u e a b := by
  unfold Few
  rw [← w.incoming d r l]
  rcases h with ⟨v,k⟩|⟨v,i,q,k⟩
  · refine .inl ⟨v,fun y m h => ?_⟩
    exact (w.selected r u y h.1) ▸ (k y m h)
  obtain ⟨t,z,c⟩ := representatives P g u q
  refine .inr ⟨t,i,z,fun y m h => ?_⟩
  obtain ⟨j,s,v⟩ := k y m h
  obtain ⟨p,e⟩ := c j y h.1 v
  exact ⟨j,s,(w.selected r _ _ h.1).symm.trans (v.trans (e.symm.trans (w.selected r _ _ p)))⟩

theorem arrivals (h : Arrivals P g) : Arrivals (refill P T d) g := by
  intro u e l a
  rw [← w.incoming d r l]
  exact fun hit b no => h u e l a hit b (fun z => no (w.few d r l b z))

theorem bits (t : E) (a : Label M.toHeadData) (h : LocalBits M P g t a) :
    LocalBits M (refill P T d) g t a := by
  rcases h with h|⟨p,c,s⟩
  · have eq : (fun y => (P.actual (view V g) t).member y ∧ (P.raw t).name y = a) =
        fun y => ((refill P T d).actual (view V g) t).member y ∧ (T t).name y = a := by
      funext y
      apply propext
      rw [← ((w.actual d t).mem y)]
      exact and_congr_right fun m => iff_of_eq (congrArg (· = a) (w.val _ _ m.1).1)
    rw [eq] at h
    exact .inl h
  refine .inr ⟨p,c,?_⟩
  unfold Sample at s ⊢
  convert s using 1
  funext x y
  apply propext
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [← w.picked d]
  exact and_congr_right fun m => iff_of_eq (congrArg (· = a) (w.selected r _ _ m).symm)

omit r in
theorem falling (t : E) (a : Label M.toHeadData)
    (h : Falling ((refill P T d).actual (view V g) t) a) : Falling (P.actual (view V g) t) a := by
  obtain ⟨v,q,m,s⟩ := h
  have f := (w.actual d t).symm
  have z (i) := f.val _ (m i).1
  exact ⟨v,q,fun i => ⟨(f.mem _).mp (m i).1,(z i).1.symm.trans (m i).2⟩,
    (show ((refill P T d).actual (view V g) t).key ∘ v = (P.actual (view V g) t).key ∘ v
      from funext fun i => (z i).2) ▸ s⟩

omit w r in
theorem pairAt {X : Type} {Q : R5WChart.Source M.toHeadData n X} {F : Five M.toHeadData (n+2)}
    {P : Setup (R5WChart.events Q F) M.toHeadData n K S}
    {T : R5WChart.Event Q → Fibre M.toHeadData K S} (w : Covers P g T)
    (d : TableData (R5WChart.events Q F) T) (r : P.run g) {u e : R5WChart.Event Q}
    (l : Adjacent u e) (h : PairAt P g u e) : PairAt (refill P T d) g u e := by
  intro a
  rw [← w.incoming d r l]
  exact fun hit b no => h a hit b (fun z => no (w.few d r l b z))
end Covers
end
end R5WSelection
