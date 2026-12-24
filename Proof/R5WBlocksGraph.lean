import R5WBlocksFirst

/-! A single old formula enumerates a scan. Each value is a paired
occurrence, so the word and the physical address survive projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Second Formula Function R5WDescent R5WRead
open OmegaY.PTO.Gap Thin Reduct
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}

/-- All three maps operate on the occurrence itself. -/
def keep (a c p x : Nat) := bounded 8 7 (bounded 9 7 (.and (Graph.pair p 8 9)
  (.and ((BareRun.formula Raw.fstIndex).form 7 9 x)
  (.and ((BareRun.formula a).form 7 9 9) ((BareRun.formula c).form 7 9 8)))))

theorem small (a c p x : Nat) : Matrix false (keep a c p x) :=
  .bd _ _ (by decide) (.bd _ _ (by decide) (.both (Pure.pair_matrix _ _ _)
    (.both ((BareRun.formula _).small _ _ _) (.both ((BareRun.formula _).small _ _ _)
      ((BareRun.formula _).small _ _ _)))))

theorem slots (a c p x i : Nat) (h : (keep a c p x).free false i) : i = p ∨ i = x ∨ i = 7 := by
  have b := Pure.pair_slots p 8 9 i
  have l := (BareRun.formula Raw.fstIndex).slots 7 9 x i
  have r := (BareRun.formula a).slots 7 9 9 i
  have t := (BareRun.formula c).slots 7 9 8 i
  simp only [keep,bounded,bel,free] at h
  grind

def Reads (H : HeadData V) (a c : Nat) (x p : Old V) := ∃ j z : Old V,
  Mem (part V) j (NatPlus.wObj H) ∧ Mem (part V) z (NatPlus.wObj H) ∧ Graph.Pair (part V) p j z ∧
  (BareRun.formula Raw.fstIndex).eval (part V) (NatPlus.wObj H) z x ∧
  (BareRun.formula a).eval (part V) (NatPlus.wObj H) z z ∧
  (BareRun.formula c).eval (part V) (NatPlus.wObj H) z j

theorem keep_real (a c p x : Nat) (hp : p < 8 ∨ p = 10) (hx : x < 8)
    (σ : Nat → Old V) (w : σ 7 = NatPlus.wObj H) :
    (keep a c p x).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
      Reads H a c (σ x) (σ p) := by
  simp (disch := omega) only [keep,Real,bounded,bel,Graph.pair_real,
    (BareRun.formula Raw.fstIndex).read,(BareRun.formula a).read,(BareRun.formula c).read,
    update_self,update_of_ne,w]
  exact exists_congr fun _ => ⟨fun ⟨m,z,t⟩ => ⟨z,m,t⟩,fun ⟨z,m,t⟩ => ⟨m,z,t⟩⟩

def RowsAt (H : HeadData V) (a c : Nat) (x y : Old V) :=
  ∀ p, Mem (part V) p y ↔ Reads H a c x p

theorem form (H : HeadData V) (a c : Nat) : Nonempty (Rule V (RowsAt H a c)) := by
  let q := Formula.all 10 (iffF (bel 10 5) (keep a c 10 0))
  have fr (i) (h : q.free false i) : i = 0 ∨ i = 5 ∨ 7 ≤ i := by
    have := slots a c 10 0 i
    simp only [q,Formula.all,iffF,Formula.imp,bel,free,forall_const] at h
    grind
  refine ⟨q,Val.all_matrix _ (Val.iff_matrix (.mem _ _) (small ..)),fr,
    fun _ => NatPlus.wObj H,?_⟩
  intro σ w
  simp only [q,real_all,real_iffF,bel,Real]
  refine forall_congr' fun p => ?_
  rw [keep_real (H := H) a c 10 0 (by decide) (by decide) _ (by simp [w 7 (by decide)])]
  simp [Mem]

theorem make (H : HeadData V) (a c : Nat) (x : Old V) : ∃ r, RowsAt H a c x r := by
  obtain ⟨b,u⟩ := TestGraphs.product H.model (NatPlus.wObj H) (NatPlus.wObj H)
  have fr : ¬ (keep a c 0 5).free false 2 := by
    intro h; have := slots _ _ _ _ _ h; omega
  let σ := update (update (fun _ => b) 5 x) 7 (NatPlus.wObj H)
  obtain ⟨r,e⟩ := H.model.separate _ (small ..) fr σ (fun _ _ => False)
  refine ⟨r,fun p => ?_⟩
  rw [e,keep_real (H := H) a c 0 5 (by decide) (by decide) _ (by simp [σ])]
  simp (disch := decide) only [σ,update_self,update_of_ne]
  apply and_iff_right_of_imp
  rintro ⟨j,z,m,n,v,_⟩
  exact (u _).mpr ⟨_,m,_,n,v⟩

end
end R5WBlocks
