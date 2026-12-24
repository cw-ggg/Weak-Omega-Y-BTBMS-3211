import R5WChooseRun
import R5WLogicRank

/-! Old replacement from a code for just the transition on the orbit.
The tests for admissible successors may be compressed on an old square. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}
open OneY.PairPTO.ACA.Second.Formula

/- Replacement in the head using individual backward certificates. -/
set_option maxHeartbeats 800000 in
theorem old_run (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (s g : Old V) (d : Num V → Old V) (read : ∀ i y,
      (Rule.mk (fun z => z = s) (Graph.Entry (part V) g)).Reach H A i y ↔ d i = y) :
    Admissible H d := by
  obtain ⟨u,q⟩ := RowMatrix.succ_graph names.frame h
  let a := Formula.ex 10 (.and (Graph.entry 10 0 5)
    (.all 11 (.imp (bel 11 6) (.all 12 (.imp (Graph.entry 10 11 12)
      (.and (.imp (.eq 11 7) (.eq 12 8))
        (.all 13 (.imp (bel 13 6) (.imp (Graph.entry 9 13 11)
          (.ex 14 (.and (Graph.entry 10 13 14) (Graph.entry 15 14 12))))))))))))
  have m : Matrix false a := .exists' _ rfl (.both (Pure.entry_matrix _ _ _)
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.all_matrix _
      (Val.imp_matrix (Pure.entry_matrix _ _ _) (.both (Val.imp_matrix (.eq _ _) (.eq _ _))
        (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.imp_matrix (Pure.entry_matrix _ _ _)
          (.exists' _ rfl (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _))))))))))))
  have fr : ∀ j, a.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j l
    have := Pure.entry_slots 10 0 5 j
    have h1 := Pure.entry_slots 10 11 12 j
    have h2 := Pure.entry_slots 9 13 11 j
    have h3 := Pure.entry_slots 10 13 14 j
    have h4 := Pure.entry_slots 15 14 12 j
    simp only [a,Formula.all,Formula.imp,bel,free,forall_const] at l
    grind
  let z := OldInduction.old H A.zero
  let σ := update (update (update (update (fun _ => NatPlus.wObj H) 7 z) 8 s) 9 u) 15 g
  let Q := fun i y => a.Real (part V) (fun _ => True)
    (update (update σ 0 i) 5 y) (fun _ _ => False)
  have spec (i : Num V) (y : Old V) : Q (OldInduction.old H i) y ↔ d i = y := by
    rw [← read]
    simp (disch := decide) only [Q,a,σ,real_all,real_imp,bel,Real,Graph.entry_real,
      update_self,update_of_ne]
    have succ (j k : Num V) : Graph.Entry (part V) u (OldInduction.old H j) (OldInduction.old H k) ↔
        A.S j = k := (Image.entry_part H _ _ _).trans ((q j k).trans eq_comm)
    constructor
    · rintro ⟨t,hit,b⟩
      refine ⟨t,fun n r v => ?_,hit⟩
      obtain ⟨l,m⟩ := b _ (NatPlus.mem H n) r v
      exact ⟨fun e => l (congrArg _ e),fun j e => m _ (NatPlus.mem H j) ((succ _ _).mpr e)⟩
    rintro ⟨t,b,hit⟩
    refine ⟨t,hit,fun n mn r v => ?_⟩
    obtain ⟨k,rfl⟩ := NatPlus.numbers H n mn
    obtain ⟨l,m⟩ := b k r v
    refine ⟨fun e => l (OldInduction.old_inj H e),fun j mj e => ?_⟩
    obtain ⟨o,rfl⟩ := NatPlus.numbers H j mj
    exact m o ((succ _ _).mp e)
  have fn (i) (mi : Mem (part V) i (NatPlus.wObj H)) : ∃ y, ∀ z, Q i z ↔ z = y := by
    obtain ⟨n,rfl⟩ := NatPlus.numbers H i mi
    exact ⟨_,fun t => (spec n t).trans eq_comm⟩
  obtain ⟨f,onD,b⟩ := Image.graph H.model a m fr σ _ Q (fun _ _ => Iff.rfl) fn
  exact ⟨f,onD,fun n y => (b _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (spec n y))⟩

/-- No totality or uniqueness is required off the actual orbit. -/
theorem of_edges (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    {d : Num V → Old V} (w : Eval V {nat} old d) (g : Old V)
    (edges : ∀ i y, Graph.Entry (part V) g (d i) y ↔ d (A.S i) = y) : Admissible H d := by
  letI := numOrder H
  let R := Rule.mk (fun z => z = d A.zero) (Graph.Entry (part V) g)
  have n : Term {nat} (nat (V := V)) := .inl rfl
  have query : Def V (up {nat} old) (fun z => R.Reach H A z.1 z.2) := by
    refine Rule.low (r := fun _ => R) ?_ names h (i := Prod.fst) (y := Prod.snd)
      (n.fst old) (Term.snd _ _)
    exact ⟨eq_old_def (x := Prod.snd) (y := fun _ => d A.zero) (Term.snd _ _) (Term.const _),
      entry_old_def (H := H) (z := fun _ => g) (x := fun z : ((Num V × Old V) × Old V) × Old V => z.1.2) (y := Prod.snd)
        (Term.const _) ((Term.snd _ _).fst _) (Term.snd _ _)⟩
  apply old_run names h (d A.zero) g d
  apply names.frame.induction _ (((query.iff w).all (olds H)).reals H)
  intro i ih y
  dsimp only at ih ⊢
  rcases h.pred i with rfl|⟨j,rfl⟩
  · constructor
    · rintro ⟨_,t,a⟩
      exact ((t _ _ a).1 rfl).symm
    rintro rfl
    exact R.base h rfl
  have prior := ih j ((h.agree _ _).mpr (h.step j))
  constructor
  · rintro ⟨t,q,r⟩
    obtain ⟨x,b,c⟩ := (q _ _ r).2 j rfl
    rw [← (prior x).mp ⟨t,q,b⟩] at c
    exact (edges _ _).mp c
  intro e
  exact R.tick h ((prior _).mpr rfl) ((edges _ _).mpr e)

/-- The graph may vary with the old square. There is no old set of all states. -/
def OnSquares {ex : Bool} {i : ℕ} (M : Thin.Model ex i V) (P : Old V → Old V → Prop) :=
  ∀ b : Old V, ∃ (N : Num V) (D : PacketTower.Data M.toHeadData (i+1) N) (j x : U),
    Levels.Through V D.c j ∧ Levels.Before V M.height j ∧ Mem V x (D.L j) ∧
      ∀ y z, Mem (part V) y b → Mem (part V) z b → (Graph.Entry V x y.val z.val ↔ P y z)

variable {ex : Bool} {i : ℕ} {M : Thin.Model ex i V} {P L : Old V → Old V → Prop}

theorem OnSquares.restrict (s : OnSquares M P) (b : Old V) :
    ∃ g : Old V, ∀ y z, Graph.Entry (part V) g y z ↔ Mem (part V) y b ∧ Mem (part V) z b ∧ P y z := by
  obtain ⟨_,D,_,_,mj,sj,mx,q⟩ := s b
  obtain ⟨g,e⟩ := R5WLogic.restrict_rel M D mj sj mx b
  exact ⟨g,fun y z => (e _ _).trans ⟨fun ⟨u,v,l⟩ => ⟨u,v,(q _ _ u v).mp l⟩,
    fun ⟨u,v,l⟩ => ⟨u,v,(q _ _ u v).mpr l⟩⟩⟩

theorem filter_min (H : HeadData V) (p l : Old V) :
    ∃ g : Old V, ∀ x y, Graph.Entry (part V) g x y ↔ Graph.Entry (part V) p x y ∧
      ∀ z, Graph.Entry (part V) p x z → Graph.Entry (part V) l y z := by
  let a := Formula.ex 8 (.ex 9 (.and (Graph.pair 0 8 9)
    (.all 10 (.imp (Graph.entry 6 8 10) (Graph.entry 7 9 10)))))
  have m : Matrix false a := .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (Val.all_matrix _ (Val.imp_matrix (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))))
  have fr : ¬ a.free false 2 := by
    have := Pure.pair_slots 0 8 9 2
    have i1 := Pure.entry_slots 6 8 10 2
    have i2 := Pure.entry_slots 7 9 10 2
    simp only [a,Formula.all,Formula.imp,free,forall_const]
    grind
  obtain ⟨g,k⟩ := H.model.separate a m fr (update (fun _ => p) 7 l) (fun _ _ => False)
  simp (disch := decide) only [a,real_all,real_imp,Graph.pair_real,Graph.entry_real,
    Real,update_self,update_of_ne] at k
  refine ⟨g,fun x y => ?_⟩
  constructor
  · rintro ⟨u,mu,pair⟩
    obtain ⟨a,_,_,b,c⟩ := (k u).mp mu
    obtain ⟨rfl,rfl⟩ := pair.injective b
    exact ⟨⟨u,a,pair⟩,c⟩
  rintro ⟨⟨u,pu,pair⟩,c⟩
  exact ⟨u,(k u).mpr ⟨pu,x,y,pair,c⟩,pair⟩

/-- Only the eligible successors and their priority comparison are traced.
The minimizer on the square agrees with the global one on every orbit edge. -/
theorem compress (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (p : Ranking M.toHeadData) (s : OnSquares M P) (l : OnSquares M (fun x y => p.rank x ≤ p.rank y))
    {d : Num V → Old V} (w : Eval V {nat} old d)
    (step : ∀ n, P (d n) (d (A.S n)) ∧ ∀ z, P (d n) z → p.rank (d (A.S n)) ≤ p.rank z) :
    Admissible M.toHeadData d := by
  obtain ⟨b,k⟩ := R4ReverseRecursion.collect M names (fun n y => d n = y) w (fun _ => ⟨_,rfl⟩)
  have inside (n) : Mem (part V) (d n) b := by
    obtain ⟨y,m,e⟩ := k n
    exact e.symm ▸ m
  obtain ⟨u,q⟩ := s.restrict b
  obtain ⟨v,r⟩ := l.restrict b
  obtain ⟨g,t⟩ := filter_min M.toHeadData u v
  apply of_edges names h w g
  intro n y
  have edge := (q _ _).mpr ⟨inside n,inside _,(step n).1⟩
  rw [t]
  constructor
  · rintro ⟨a,m⟩
    exact p.injective (le_antisymm ((step n).2 _ ((q _ _).mp a).2.2) ((r _ _).mp (m _ edge)).2.2)
  rintro rfl
  refine ⟨edge,fun z a => ?_⟩
  obtain ⟨_,b,c⟩ := (q _ _).mp a
  exact (r _ _).mpr ⟨inside _,b,(step n).2 _ c⟩
#print axioms old_run
#print axioms compress
end R5WChoose
