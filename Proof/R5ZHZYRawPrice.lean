import R5ZHZYRawScore
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WChoose R5WFreeze
open R5HighFuse (Tables Vec)
open R5ZHZYScan R5WGoodPart R5WPrices R5WClock R5ZHZYScan.Times
noncomputable section
variable {U Y G : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}
  {D : Clock X} {τ : Y → Trial X D} {x y : Y → Old V} {i : Y → Num V}


/-- 保留低槽定价时已经用过的旧初段排名证书。 -/
structure Priced (X : Input H R d u (k+1) b) where
  letters : Letters X.P X.alphabet.alpha
  G : Type
  [order : LinearOrder G]
  L : LocalOrder H G
  le : ∀ u v, R5WGoodPart.LE X.audit letters 1 u v ↔ L.LECode u v
  eq : ∀ w : X.Y.Occ, ∀ q, L.Score (code X.audit letters 1 w) q ↔ X.pi (X.audit.tails w 1) = q

attribute [instance] Priced.order
namespace Priced
variable (p : Priced X)

theorem table {u v : Y → Old V} (h : Late τ) (a : Var s x) (g : Var s u) (f : Var s v) :
    Free H s (Trial.S ∘ τ) (fun z => p.L.CodeTable (x z) (u z) (v z)) := by
  have t := Var.here s
  have l : Late (τ ∘ (Prod.fst : Y × Old V → Y)) := fun z => h z.1
  have w : Late (τ ∘ Prod.fst ∘ (Prod.fst : (Y × Old V) × Old V → _)) := fun z => h z.1.1
  refine Free.and (Free.all (Free.iff (.ofRep (Rep.mem t g.up)) ?_)) (Free.all (Free.all ?_))
  · exact (leCode p.letters l t a.up).congr fun _ => p.le ..
  exact (Free.ofRep (Rep.entry f.up.up t.up (.here _))).iff
    ((Free.ofRep (Rep.mem t.up g.up.up)).and ((Free.ofRep (Rep.mem (.here _) g.up.up)).and
      (((leCode p.letters w t.up (.here _)).congr (Q:=fun z : (Y × Old V) × Old V => p.L.LECode z.1.2 z.2) fun _ => p.le ..).and
        (.ofRep (Rep.eq t.up (.here _)).neg))))

theorem score {q : Y → O H} (h : Late τ) (a : Var s x) (b : Var s (obj H ∘ q)) :
    Free H s (Trial.S ∘ τ) (fun z => p.L.Score (x z) (q z)) := by
  let Z := (Y × Old V) × Old V
  have w : Late (τ ∘ Prod.fst ∘ (Prod.fst : Z → _)) := fun z => h z.1.1
  refine Free.ex (Free.ex ((p.table w a.up.up (Var.here s).up (.here _)).and ?_))
  exact simple (Safe.size_value_def (s:=fun z : Z => z.1.2) (r:=Prod.snd)
    (x:=fun z : Z => x z.1.1) (y:=fun z : Z => obj H (q z.1.1))
    (term (Var.here s).up) (term (Var.here _)) (term a.up.up) (term b.up.up))

include p in
theorem price {q : Y → O H} (h : Late τ) (w : Y → X.Y.Occ)
    (a : Var s (fun z => (w z).val.1)) (l : Var s (fun z => OldInduction.old H (w z).val.2))
    (b : Var s (obj H ∘ q)) :
    Free H s (Trial.S ∘ τ) (fun z => X.pi (X.audit.tails (w z) 1) = q z) := by
  have m : Late (τ ∘ (Prod.fst : Y × Old V → Y)) := fun z => h z.1
  have e : Value H s (Trial.S ∘ τ) (fun z => code X.audit p.letters 1 (w z)) := by
    apply (simple (T:=Trial.S ∘ τ ∘ Prod.fst) (code_def X.audit p.letters 1
      (x:=fun z : Y × Old V => (w z.1).val.1) (i:=fun z : Y × Old V => (w z.1).val.2)
      (v:=Prod.snd) (term a.up) (term l.up) (term (Var.here s)))).congr
    exact fun z => ⟨ext_graph _ (exact_code ..),fun r => r ▸ exact_code ..⟩
  have d : Free H s (Trial.S ∘ τ) (fun z => ∃ a, code X.audit p.letters 1 (w z) = a ∧ p.L.Score a (q z)) :=
    Free.ex (e.and (p.score (q:=q ∘ Prod.fst) m (.here _) b.up))
  exact d.congr fun z => by rw [exists_eq_left',p.eq]
end Priced
end
end R5ZHZYRaw
