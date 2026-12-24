import R5WLogicBare

/-! Collection followed by reflection gives one old graph for an entire
sampled family. No common stabilization stage is needed. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef PacketTower R5WDescent R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {i : ℕ}
  {N : Num V} {ex : Bool} {x j : U}

theorem bound_entries (M : Model ex i V) (x : U) (d : Num V → Old V)
    (read : ∀ n (y : Old V), Graph.Entry V x n.val y.val ↔ d n = y) :
    ∃ B : Old V, ∀ n : Num V, ∃ y : Old V, Mem V y.val B.val ∧ Graph.Entry V x n.val y.val := by
  letI : Nonempty U := ⟨M.omega⟩
  let W := TestExtension.extend M.toHeadData
  obtain ⟨K⟩ := model_iff.mp (TestExtension.preserved M)
  have small : Def W (up {nat} (old (V:=W))) (fun z => Graph.Entry W x z.1.val z.2.val) :=
    Def.entry (Term.const x) ((show Term {nat} (nat (V:=W)) from .inl rfl).fst old) (Term.snd _ _)
  exact R4ReverseRecursion.collect K (TestExtension.extension_named _ _)
    (fun n y => Graph.Entry W x n.val y.val) small (fun n => ⟨_,(read n _).mpr rfl⟩)

/-- No range bound for the graph is supplied. -/
theorem first_sequence (M : Model ex i V)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (d : Num V → Old V) (read : ∀ n (y : Old V), Graph.Entry V x n.val y.val ↔ d n = y) :
    Admissible M.toHeadData d := by
  let H := M.toHeadData
  obtain ⟨B,b⟩ := bound_entries M x d read
  obtain ⟨A,a⟩ := TestGraphs.product H.model (NatPlus.wObj H) B
  obtain ⟨g,keep,sub⟩ := bare_trace M D mj sj mx A
  have ent (n : Num V) (y : Old V) : Graph.Entry (part V) g (OldInduction.old H n) y ↔ d n = y := by
    constructor
    · intro h
      obtain ⟨z,l,q⟩ := (Image.entry_part H _ _ _).mp h
      exact (read _ _).mp ⟨_,sub z l,q⟩
    intro eq
    obtain ⟨u,l,t⟩ := b n
    obtain rfl : u = y := ((read n u).mp t).symm.trans eq
    obtain ⟨w,p⟩ := Image.pair H.model (OldInduction.old H n) u
    have h := (read n u).mpr eq
    obtain ⟨z,t,k⟩ := h
    obtain rfl := Val.Bounded.pair_unique H k ((Image.pair_part H _ _ _).mp p)
    exact ⟨w,keep _ ((a _).mpr ⟨_,NatPlus.mem H n,_,l,p⟩) t,p⟩
  obtain ⟨v,dom,e⟩ := Image.graph H.model (Graph.entry 6 0 5) (Pure.entry_matrix _ _ _)
    (by intro j h; have := Pure.entry_slots 6 0 5 j h; omega) (fun _ => g) (NatPlus.wObj H)
    (Graph.Entry (part V) g) (fun _ _ => by simp [Graph.entry_real]) (by
      intro i m
      obtain ⟨n,rfl⟩ := NatPlus.numbers H i m
      exact ⟨d n,fun y => (ent n y).trans eq_comm⟩)
  exact ⟨v,dom,fun n y => (e _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (ent n y))⟩

/-- The old sampled rows can be read as a single old function. This
works for the model's actual omega. -/
theorem sample (H : HeadData V) (d : Num V → Num V → Old V) (r : Num V → Old V)
    (table : Admissible H r) (row : ∀ k, Represents H (r k) (d k))
    (v : Num V → Old V)
    (lim : ∀ n, ∃ k : Num V, ∀ l : Num V, ¬Mem V l.val k.val → d l n = v n) : Admissible H v := by
  obtain ⟨g,_,e⟩ := table
  obtain ⟨B,b⟩ := Parse.Descent.union_obj H.model.union g
  obtain ⟨C,c⟩ := Parse.Descent.union_obj H.model.union B
  have bound (n : Num V) : Mem (part V) (r n) C := by
    obtain ⟨z,m,p⟩ := (e n _).mpr rfl
    obtain ⟨w,l,q⟩ := p.coords.mpr (.inr (rfl : r n = r n))
    exact (c _).mpr ⟨w,(b _).mpr ⟨_,m,l⟩,q⟩
  let a := bounded 9 6 (.neg (bounded 10 6 (.and (.neg (bel 10 9))
    (.neg (bounded 11 7 (.and (Graph.entry 8 10 11) (Graph.entry 11 0 5)))))))
  have m : Matrix false a := .bd _ _ (by decide) (.neg (.bd _ _ (by decide)
    (.both (.neg (.mem _ _)) (.neg (.bd _ _ (by decide)
      (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))))))
  have fr : ∀ j, a.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j l
    have := Pure.entry_slots 8 10 11 j
    have h := Pure.entry_slots 11 0 5 j
    simp only [a,bounded,free,bel,forall_const] at l
    grind
  let σ := update (update (fun _ : ℕ => NatPlus.wObj H) 7 C) 8 g
  let Q := fun i y => a.Real (part V) (fun _ => True)
    (update (update σ 0 i) 5 y) (fun _ _ => False)
  have read (n : Num V) (y : Old V) : Q (OldInduction.old H n) y ↔ v n = y := by
    letI := numOrder H
    obtain ⟨k,hk⟩ := lim n
    simp (disch := decide) only [Q,a,σ,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne]
    constructor
    · rintro ⟨j,m,no⟩
      obtain ⟨u,rfl⟩ := NatPlus.numbers H j m
      let l := max u k
      have h : ∃ w, Mem (part V) w C ∧ Graph.Entry (part V) g (OldInduction.old H l) w ∧
          Graph.Entry (part V) w (OldInduction.old H n) y :=
        Classical.byContradiction fun fail => no ⟨_,NatPlus.mem H l,not_lt.mpr (le_max_left u k),fail⟩
      obtain ⟨w,_,p,q⟩ := h
      obtain rfl := (e l _).mp p
      exact (hk l (not_lt.mpr (le_max_right u k))).symm.trans (((row l).2 n _).mp q)
    intro eq
    refine ⟨_,NatPlus.mem H k,?_⟩
    rintro ⟨u,mu,l,no⟩
    obtain ⟨j,rfl⟩ := NatPlus.numbers H u mu
    exact no ⟨_,bound j,(e _ _).mpr rfl,((row j).2 _ _).mpr ((hk j l).trans eq)⟩
  have fn (i) (mi : Mem (part V) i (NatPlus.wObj H)) : ∃ y, ∀ z, Q i z ↔ z = y := by
    obtain ⟨n,rfl⟩ := NatPlus.numbers H i mi
    exact ⟨_,fun z => (read n z).trans eq_comm⟩
  obtain ⟨t,dom,f⟩ := Image.graph H.model a m fr σ _ Q (fun _ _ => Iff.rfl) fn
  exact ⟨t,dom,fun n y => (f _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (read n y))⟩

variable [LinearOrder E] {d : E → Num V → Old V}

/-- The input is the sampled table of earlier graphs. No code for the
limit itself, or a bound on its range, is supplied. -/
theorem sampled_fusion (M : Model ex i V)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (p : Num V → E) (cofinal : letI := numOrder M.toHeadData
      ∀ e, ∃ k, ∀ l, k ≤ l → e ≤ p l)
    (r : Num V → Old V) (read : ∀ n (y : Old V), Graph.Entry V x n.val y.val ↔ r n = y)
    (row : ∀ k, Represents M.toHeadData (r k) (d (p k)))
    (total : ∀ n, ∃! y, Fusion.Graph d n y) :
    ∃ v, Admissible M.toHeadData v ∧ ∀ n, Fusion.Graph d n (v n) := by
  letI := numOrder M.toHeadData
  choose v hv using fun n => (total n).exists
  refine ⟨v,sample _ (d ∘ p) r (first_sequence M D mj sj mx r read) row v ?_,hv⟩
  intro n
  obtain ⟨e,f⟩ := hv n
  obtain ⟨k,hk⟩ := cofinal e
  exact ⟨k,fun l h => f _ (hk _ (le_of_not_gt h))⟩

/-- The terminal issue uses the reflected sample even for limits of
internal countable cofinality. -/
theorem sampled_issue [Nonempty E] {C : Events V E}
    (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (P : Data M.toHeadData (i+1) N) (mj : Levels.Through V P.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (P.L j))
    (z : Num V → E) (cofinal : letI := numOrder M.toHeadData
      ∀ e, ∃ k, ∀ l, k ≤ l → e ≤ z l)
    (r : Num V → Old V) (read : ∀ n (y : Old V), Graph.Entry V x n.val y.val ↔ r n = y)
    (row : ∀ k, Represents M.toHeadData (r k) (d (z k)))
    (p : Ranking M.toHeadData) {A : Raw (Tests V)}
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : Readable C d) {L K S : Type} [LinearOrder K] (a : L)
    {T : Table (Old V) L K S} {stage : E → Table (Old V) L K S}
    (lim : Limit stage T d) (s : Slots M.toHeadData) (b : HeadClock.O M.toHeadData) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
      (∀ g t, g ≤ t → Improves p.rank (d t) (d g)) →
      (∀ g, (stage g).candidate D a (d g)) →
      ∃ v g α, T.candidate D a v ∧ (∀ t, Improves p.rank v (d t)) ∧
        Represents M.toHeadData g v ∧ Issued M.toHeadData α g ∧ b < α ∧
        ∀ n j t, s.atSlot (v n) j t → t < α := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm later earlier
  have hist := w.history names p h later
  obtain ⟨v,⟨g,rep⟩,ok⟩ := sampled_fusion M P mj sj mx z cofinal r read row hist.total
  obtain ⟨α,q⟩ := issueAbove M names s rep b
  exact ⟨v,g,α,hist.candidate lim earlier ok (adm.symm ▸ (show Admissible _ v from ⟨g,rep⟩)),
    hist.improves ok,rep,q⟩

#print axioms first_sequence
#print axioms sample
#print axioms sampled_fusion
#print axioms sampled_issue
end R5WLogic
