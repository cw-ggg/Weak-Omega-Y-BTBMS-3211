import R5WFreezeLocal
/-! Parameter-controlled versions of the ordinal coding and old descriptions
from OneYTruth.Gap.HullTriangle and OneYTruth.Gap.HullCatalog. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze.Safe
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function Formula
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Bare.Endpoint.Local HeadClock
open HullTriangle (mark combine)
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
section
open PairLex
open HullTriangle (Triangle Measures measure measure_unique)
theorem triangle_def {x y : X → O H} {s : X → Old V}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t)))
    (t : Term H Γ (fun t => (s t).val)) :
    Def H Γ (fun t => Triangle H (x t) (y t) (s t)) := by
  refine allOld H ?_
  intro Z Θ π a z b
  refine (mem_old_def b (a.term t)).iff ?_
  refine exOrd ?_
  intro W Δ ρ c i d
  refine exOrd ?_
  intro M Λ τ g j e
  let k := c.trans g
  let w := a.trans k
  exact (pair_old_def (H := H) (x := obj H ∘ i ∘ τ) (y := obj H ∘ j)
    (k.term b) (g.term d) e).and ((le_mark e (g.term d)).and
      ((lt_mark (g.term d) (w.term l)).or
        ((eq_mark (g.term d) (w.term l)).and (lt_mark e (w.term r)))))

theorem edges_def {s r : X → Old V}
    (u : Term H Γ (fun t => (s t).val)) (v : Term H Γ (fun t => (r t).val)) :
    Def H Γ (fun t => Edges (part V) (s t) (r t)) := by
  refine allOld H ?_
  intro Y Δ π a x b
  refine allOld H ?_
  intro W Θ ρ c y d
  let k := a.trans c
  refine (entry_old_def (H := H) (k.term v) (c.term b) d).iff
    ((mem_old_def (c.term b) (k.term u)).and ((mem_old_def d (k.term u)).and ?_))
  let σ := fun i (z : W) => if i = 0 then x (ρ z) else y z
  have obs (i) : Term H Θ (fun z => (σ i z).val) := by
    unfold σ; split_ifs
    · exact c.term b
    exact d
  exact (Def.head H (PairLex.order.small 0 0 1) σ obs).congr fun z =>
    PairLex.order.read _ _ _

theorem size_value_def {s r x y : X → Old V}
    (u : Term H Γ (fun t => (s t).val)) (v : Term H Γ (fun t => (r t).val))
    (l : Term H Γ (fun t => (x t).val)) (d : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => SetRank.Value (part V) (s t) (r t) (x t) (y t)) := by
  let σ := fun i (z : X) => if i = 6 then s z else if i = 7 then r z else
    if i = 0 then x z else y z
  have obs (i) : Term H Γ (fun z => (σ i z).val) := by
    unfold σ; split_ifs <;> first | exact u | exact v | exact l | exact d
  exact (Def.head H (SetRank.value_matrix 5) σ obs).congr fun z =>
    SetRank.value_real 5 (by decide)

theorem size_def {s b : X → Old V}
    (u : Term H Γ (fun t => (s t).val)) (v : Term H Γ (fun t => (b t).val)) :
    Def H Γ (fun t => Size (part V) (s t) (b t)) := by
  refine exOld H ?_
  intro Y Δ π a r d
  refine (edges_def (H := H) (a.term u) d).and ?_
  refine allOld H ?_
  intro W Θ ρ c z e
  refine (mem_old_def e ((a.trans c).term v)).iff ?_
  refine exOld H ?_
  intro M Λ τ f x t
  exact size_value_def (H := H) ((a.trans (c.trans f)).term u) ((c.trans f).term d) t (f.term e)

theorem rank_def {x y z : X → O H}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t)))
    (w : Term H Γ (fun t => mark (z t))) :
    Def H Γ (fun t => HullTriangle.rank (x t) (y t) = z t) := by
  have p : Def H Γ (fun t => Measures H (x t) (y t) (z t)) := by
    refine exOld H ?_
    intro Y Δ π a s t
    exact (triangle_def (a.term l) (a.term r) t).and
      (size_def (H := H) (b := obj H ∘ z ∘ π) t (a.term w))
  exact p.congr fun t => ⟨measure_unique (HullTriangle.measure _ _).choose_spec,
    fun h => h ▸ (show Measures H (x t) (y t) (HullTriangle.rank (x t) (y t))
      from (HullTriangle.measure _ _).choose_spec)⟩

theorem next_def {x y : X → O H}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t))) :
    Def H Γ (fun t => next H (x t) = y t) := by
  let σ := fun i (z : X) => if i = 0 then obj H (x z) else obj H (y z)
  have obs (i) : Term H Γ (fun z => (σ i z).val) := by
    unfold σ; split_ifs <;> first | exact l | exact r
  apply (Def.head H (Pure.succ_matrix 0 1) σ obs).congr
  intro t
  refine (Check.succ_real 0 1).trans ?_
  change Check.Succ (part V) (obj H (x t)) (obj H (y t)) ↔ _
  exact ⟨fun s => obj_inj H (Image.ext H.model fun z => (succ H (x t) z).trans (s z).symm),
    fun q => q ▸ (show Check.Succ (part V) (obj H (x t)) (obj H (next H (x t))) from
      succ H (x t))⟩

theorem tag_rank_def (p : O H) {x y z : X → O H}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t)))
    (w : Term H Γ (fun t => mark (z t))) :
    Def H Γ (fun t => HullTriangle.tag (HullTriangle.rank (x t) (y t)) p = z t) := by
  have q : Def H Γ (fun t => ∃ i j, HullTriangle.rank (x t) (y t) = i ∧ next H i = j ∧
      HullTriangle.rank j p = z t) := by
    refine exOrd ?_
    intro Y Δ π s i a
    refine exOrd ?_
    intro Z Θ ρ m j b
    let k := s.trans m
    exact (rank_def (k.term l) (k.term r) (m.term a)).and
      ((next_def (m.term a) b).and (rank_def (y := fun _ => p) b (Term.const H (.old (obj H p).property)) (k.term w)))
  exact q.congr fun _ => by simp [HullTriangle.tag]

theorem combine_def {x y z : X → O H}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t)))
    (w : Term H Γ (fun t => mark (z t))) :
    Def H Γ (fun t => HullTriangle.combine (x t) (y t) = z t) := by
  have p := le_mark r l
  apply ((p.and (tag_rank_def (zero H) l r w)).or
    (p.neg.and (tag_rank_def (next H (zero H)) r l w))).congr
  intro t
  unfold HullTriangle.combine
  split <;> simp_all

end
open HullCatalog (Run Describes Action Good Value define tag0 tag1 tag2 tag3)
theorem runs_def {c g a : X → Old V} (H : HeadData V)
    (l : Term H Γ (fun t => (c t).val)) (r : Term H Γ (fun t => (g t).val))
    (p : Term H Γ (fun t => (a t).val)) :
    Def H Γ (fun z => Levels.History.Runs (part V) (c z) (g z) (a z)) := by
  let σ := fun i (z : X) => if i = 0 then c z else if i = 1 then g z else a z
  have ok (i) : Term H Γ (fun t => (σ i t).val) := by
    unfold σ; split_ifs <;> first | exact l | exact r | exact p
  exact (Def.head H (Levels.Syntax.history_matrix Truth.checks) σ ok).congr fun _ =>
    Levels.history_real (Truth.checked _)

theorem row_def {g : X → Old V} {i : X → O H} {a d t : X → Old V}
    (gl : Term H Γ (fun z => (g z).val)) (il : Term H Γ (fun z => mark (i z)))
    (al : Term H Γ (fun z => (a z).val)) (dl : Term H Γ (fun z => (d z).val))
    (tl : Term H Γ (fun z => (t z).val)) :
    Def H Γ (fun z => Levels.Row (part V) (g z) (obj H (i z)) (a z) (d z) (t z)) := by
  let σ := fun n (z : X) => if n = 1 then g z else if n = 3 then obj H (i z) else
    if n = 4 then a z else if n = 5 then d z else t z
  have ok (n) : Term H Γ (fun z => (σ n z).val) := by
    unfold σ; split_ifs <;> first | exact gl | exact il | exact al | exact dl | exact tl
  have m : Matrix false (Levels.atRow 3 4 5 6) := .exists' _ rfl (.both (.mem _ _)
    (.exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
      (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))))
  exact (Def.head H m σ ok).congr fun _ => Levels.atRow_real 3 4 5 6

theorem run_def {i : X → O H} {a d t : X → Old V}
    (il : Term H Γ (fun z => mark (i z)))
    (al : Term H Γ (fun z => (a z).val)) (dl : Term H Γ (fun z => (d z).val))
    (tl : Term H Γ (fun z => (t z).val)) :
    Def H Γ (fun z => Run H (i z) (a z) (d z) (t z)) := by
  refine exOld H ?_
  intro Y Δ π m c l
  refine exOld H ?_
  intro Z Θ ρ n g r
  refine exOld H ?_
  intro S Λ τ b y s
  let j := m.trans (n.trans b)
  exact (runs_def H ((n.trans b).term l) (b.term r) s).and
    (row_def (b.term r) (j.term il) (j.term al) (j.term dl) (j.term tl))

theorem defines_def (H : HeadData V) {a d t f p y : X → Old V}
    (al : Term H Γ (fun z => (a z).val)) (dl : Term H Γ (fun z => (d z).val))
    (tl : Term H Γ (fun z => (t z).val)) (fl : Term H Γ (fun z => (f z).val))
    (pl : Term H Γ (fun z => (p z).val)) (yl : Term H Γ (fun z => (y z).val)) :
    Def H Γ (fun z => Levels.Defines (part V) (Truth.tests (part V))
      (a z) (d z) (t z) (f z) (p z) (y z)) := by
  let σ := fun n (z : X) => if n = 8 then a z else if n = 9 then d z else
    if n = 10 then t z else if n = 12 then f z else if n = 13 then p z else y z
  have ok (n) : Term H Γ (fun z => (σ n z).val) := by
    unfold σ; split_ifs <;> first | exact al | exact dl | exact tl | exact fl | exact pl | exact yl
  have m : Matrix false (Levels.defines Truth.checks) :=
    Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.both (.mem _ _) (.exists' _ rfl
      (.both (.mem _ _) (.both Truth.checks.changePure (Pure.entry_matrix _ _ _))))))
  exact (Def.head H m σ ok).congr fun _ => Levels.Reads.defines_real (Truth.checked _)

theorem describes_def {i : X → O H} {f p y : X → Old V}
    (il : Term H Γ (fun z => mark (i z)))
    (fl : Term H Γ (fun z => (f z).val)) (pl : Term H Γ (fun z => (p z).val))
    (yl : Term H Γ (fun z => (y z).val)) :
    Def H Γ (fun z => Describes H (i z) (f z) (p z) (y z)) := by
  refine exOld H ?_
  intro Y Δ π m a l
  refine exOld H ?_
  intro Z Θ ρ n d r
  refine exOld H ?_
  intro S Λ τ b t s
  let j := m.trans (n.trans b)
  exact (run_def (j.term il) ((n.trans b).term l) (b.term r) s).and
    (defines_def H ((n.trans b).term l) (b.term r) s (j.term fl) (j.term pl) (j.term yl))

theorem add_def (H : HeadData V) {a b y : X → Old V}
    (al : Term H Γ (fun z => (a z).val)) (bl : Term H Γ (fun z => (b z).val))
    (yl : Term H Γ (fun z => (y z).val)) :
    Def H Γ (fun z => HullCatalog.Add (part V) (a z) (b z) (y z)) := by
  refine allOld H ?_
  intro Y Δ π m t s
  exact (mem_old_def s (m.term yl)).iff
    ((mem_old_def s (m.term al)).or (eq_old_def s (m.term bl)))

theorem tagged_def (tag : O H) {i j a : X → O H}
    (l : Term H Γ (fun z => mark (i z))) (r : Term H Γ (fun z => mark (j z)))
    (b : Term H Γ (fun z => mark (a z))) :
    Def H Γ (fun z => combine tag (combine (i z) (j z)) = a z) := by
  have q : Def H Γ (fun z => ∃ y, combine (i z) (j z) = y ∧ combine tag y = a z) := by
    refine exOrd ?_
    intro Y Δ π m t s
    exact (combine_def (m.term l) (m.term r) s).and
      (combine_def (x := fun _ => tag) (Term.const H (.old (obj H tag).property)) s (m.term b))
  exact q.congr fun _ => by simp

theorem define_def {i j a b : X → O H}
    (k : Term H Γ (fun z => mark (b z))) (l : Term H Γ (fun z => mark (i z)))
    (r : Term H Γ (fun z => mark (j z))) (s : Term H Γ (fun z => mark (a z))) :
    Def H Γ (fun z => define (b z) (i z) (j z) = a z) := by
  have q : Def H Γ (fun z => ∃ y, combine (i z) (j z) = y ∧
      combine (tag3 H) (combine (b z) y) = a z) := by
    refine exOrd ?_
    intro Y Δ π m t e
    exact (combine_def (m.term l) (m.term r) e).and
      (tagged_def (tag3 H) (m.term k) e (m.term s))
  exact q.congr fun _ => by simp [define]

theorem edge_def {t y : X → Old V} {i : X → O H}
    (l : Term H Γ (fun z => (t z).val)) (r : Term H Γ (fun z => mark (i z)))
    (s : Term H Γ (fun z => (y z).val)) :
    Def H Γ (fun z => HullCatalog.Edge (t z) (i z) (y z)) :=
  entry_old_def (H := H) (x := obj H ∘ i) l r s

theorem action_def {t z : X → Old V} {a : X → O H}
    (l : Term H Γ (fun x => (t x).val)) (r : Term H Γ (fun x => mark (a x)))
    (s : Term H Γ (fun x => (z x).val)) :
    Def H Γ (fun x => Action H (t x) (a x) (z x)) := by
  unfold Action
  refine Def.or ?_ (Def.or ?_ (Def.or ?_ ?_))
  · refine exOrd ?_
    intro Y Δ π m i u
    exact (combine_def (x := fun _ => tag0 H) (Term.const H (.old (obj H (tag0 H)).property)) u (m.term r)).and
      (eq_old_def (x := obj H ∘ i) u (m.term s))
  · refine exOrd ?_
    intro Y Δ π m i u
    refine exOrd ?_
    intro Z Θ ρ n j v
    refine exOld H ?_
    intro W Λ τ o x p
    refine exOld H ?_
    intro S Ω μ h y q
    let a' := o.trans h
    let b' := n.trans a'
    let c' := m.trans b'
    let d' := c'
    exact (tagged_def (tag1 H) (b'.term u) (a'.term v) (d'.term r)).and
      ((edge_def (d'.term l) (b'.term u) (h.term p)).and
        ((edge_def (d'.term l) (a'.term v) q).and
          (pair_old_def (H := H) (d'.term s) (h.term p) q)))
  · refine exOrd ?_
    intro Y Δ π m i u
    refine exOrd ?_
    intro Z Θ ρ n j v
    refine exOld H ?_
    intro W Λ τ o x p
    refine exOld H ?_
    intro S Ω μ h y q
    let a' := o.trans h
    let b' := n.trans a'
    let c' := m.trans b'
    let d' := c'
    exact (tagged_def (tag2 H) (b'.term u) (a'.term v) (d'.term r)).and
      ((edge_def (d'.term l) (b'.term u) (h.term p)).and
        ((edge_def (d'.term l) (a'.term v) q).and
          (add_def H (h.term p) q (d'.term s))))
  · refine exOrd ?_
    intro B Θ₀ φ f b k
    refine exOrd ?_
    intro Y Δ π m i u
    refine exOrd ?_
    intro Z Θ ρ n j v
    refine exOld H ?_
    intro W Λ τ o x p
    refine exOld H ?_
    intro S Ω μ h y q
    let a' := o.trans h
    let b' := n.trans a'
    let c' := m.trans b'
    let d' := f.trans c'
    exact (define_def (c'.term k) (b'.term u) (a'.term v) (d'.term r)).and
      ((edge_def (d'.term l) (b'.term u) (h.term p)).and
        ((edge_def (d'.term l) (a'.term v) q).and
          (describes_def (c'.term k) (h.term p) q (d'.term s))))

theorem good_def (H : HeadData V) {t : X → Old V}
    (l : Term H Γ (fun x => (t x).val)) : Def H Γ (fun x => Good H (t x)) := by
  refine allOrd ?_
  intro Y Δ π m i u
  refine allOld H ?_
  intro Z Θ ρ n z v
  let p := m.trans n
  exact (edge_def (p.term l) (n.term u) v).imp (action_def (p.term l) (n.term u) v)

theorem value_def {i : X → O H} {z : X → Old V}
    (r : Term H Γ (fun x => mark (i x))) (s : Term H Γ (fun x => (z x).val)) :
    Def H Γ (fun x => Value H (i x) (z x)) := by
  refine exOld H ?_
  intro Y Δ π m t l
  exact (good_def H l).and (edge_def l (m.term r) (m.term s))

end R5WFreeze.Safe
