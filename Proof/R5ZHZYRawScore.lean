import R5ZHZYRawJoin
import R5ZHZYLayoutCount
/-! 低槽初段的域和边均按实际出现重新测试。排名只需一张旧初段表。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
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

def Late {D : Clock X} {Y : Type} (τ : Y → Trial X D) := ∀ t, middle X.code < (τ t).e

theorem active (h : Late τ) (v : Var s x) (t : Var s (OldInduction.old H ∘ i)) :
    Free H s (Trial.S ∘ τ) (fun z => X.Y.active (x z) (i z)) := by
  let B := Trial.S ∘ τ
  let m := D.name (middle X.code)
  have r : Free H s B (fun z => ∃ g, m = g ∧ ∃ p, key H 1 (x z) = p ∧ B z 0 (fun _ => g) p) := by
    refine Free.ex ((constant m).and (Free.ex (.ofRep ?_)))
    exact (Rep.keyEq H 1 v.up.up (.here _)).and (Rep.row 0 (Var.here s).up (.here _))
  have mid : Free H s B (fun z => X.mid (x z)) := by
    apply r.congr
    intro z
    rw [← (τ z).mid (h z),exists_eq_left']
    simp only [Plan.unpack,D.oracle_at X.layout.stamp,key,NameCode.pair_eq,B,m]
    rfl
  have act : Free H s B (fun z => (rows R X.names).active (x z) (i z)) := by
    apply compile (Safe.active R X.names) (fun z => (x z,i z))
    rintro _ (rfl|⟨⟨f,e⟩,rfl⟩)
    · exact ⟨_,value t,fun _ => rfl⟩
    obtain rfl : f = Local.old := e
    exact ⟨_,value v,fun _ => rfl⟩
  apply (mid.and act).congr
  intro z
  by_cases g : X.mid (x z)
  · simp [Input.Y,R5ZHZYScan.trim,R5WChart.Rows.active,g]
  simp only [Input.Y,R5ZHZYScan.trim,R5WChart.Rows.active,g,if_false,false_and,false_iff]
  letI := Canonical.numOrder H
  exact fun l => l.1.not_gt l.2

variable (c : Letters X.P X.alphabet.alpha)
local notation "N" => OldInduction.old H

theorem leCode (h : Late τ) (v : Var s x) (w : Var s y) :
    Free H s (Trial.S ∘ τ) (fun z => R5WGoodPart.LE X.audit c 1 (x z) (y z)) := by
  let Q := fun r i a => X.Y.active r i ∧ Exact c (partAt X.audit 0 r i) a
  let P := fun z => ∃ r i t j, Q r i (x z) ∧ Q t j (y z) ∧
    ¬R5WChanges.Diff (R5WGoodPart.bareAt X.audit 1 t j) (R5WGoodPart.bareAt X.audit 1 r i)
  suffices p : Free H s (Trial.S ∘ τ) P by
    apply p.congr
    intro z
    constructor
    · rintro ⟨r,i,t,j,⟨ar,pr⟩,⟨at',pt⟩,l⟩
      let u : X.Y.Occ := ⟨(r,i),ar⟩
      let b : X.Y.Occ := ⟨(t,j),at'⟩
      exact ⟨u,b,ext_graph c (exact_code X.audit c 1 u) pr,ext_graph c (exact_code X.audit c 1 b) pt,
        mt (compare_word X.audit 1 b u).mpr l⟩
    rintro ⟨u,b,e,f,l⟩
    exact ⟨_,_,_,_,⟨u.property,e ▸ exact_code X.audit c 1 u⟩,⟨b.property,f ▸ exact_code X.audit c 1 b⟩,
      mt (compare_word X.audit 1 b u).mp l⟩
  let Z := (((Y × Old V) × Num V) × Old V) × Num V
  have a : Var (extend (push (extend (push s) N)) N) (fun z : Z => z.1.1.1.2) := ((Var.here s).lift N).up.lift N
  have g : Var (extend (push (extend (push s) N)) N) (fun z : Z => N z.1.1.2) := (Var.last (push s) N).up.lift N
  have f : Var (extend (push (extend (push s) N)) N) (fun z : Z => z.1.2) := (Var.here (extend (push s) N)).lift N
  have j := Var.last (push (extend (push s) N)) N
  have u : Late (τ ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ (Prod.fst : ((((Y × Old V) × Num V) × Old V) × Num V) → _)) :=
    fun z => h z.1.1.1.1
  unfold P Q
  refine Free.ex (Free.over (Rep.numbers H) (Free.ex (Free.over (Rep.numbers H) ?_)))
  refine ((active (i:=fun z : Z => z.1.1.2) u a g).and (simple (code_def X.audit c 1 (x:=fun z : Z => z.1.1.1.2)
    (i:=fun z : Z => z.1.1.2) (v:=fun z : Z => x z.1.1.1.1) (term a) (term g)
    (term (((v.up.lift N).up).lift N))))).and ?_
  refine ((active (i:=Prod.snd) u f j).and (simple (code_def X.audit c 1 (x:=fun z : Z => z.1.2)
    (i:=Prod.snd) (v:=fun z : Z => y z.1.1.1.1) (term f) (term j)
    (term (((w.up.lift N).up).lift N))))).and ?_
  exact (simple (earlier_def X.audit 1 (x:=fun z : Z => z.1.2) (i:=Prod.snd) (y:=fun z : Z => z.1.1.1.2)
    (j:=fun z : Z => z.1.1.2) (term f) (Local.Eval.number H (term j)) (term a)
    (Local.Eval.number H (term g)))).neg
end
end R5ZHZYRaw
