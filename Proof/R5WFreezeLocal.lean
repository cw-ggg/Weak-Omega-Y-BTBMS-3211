import R5WFreezeRows
import OneYTruth.BareGap.LocalCheck
import OneYTruth.BareGap.Relativize
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze.Safe
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark mark_inj)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)}
open R5WHistory

theorem marks (H : HeadData V) : Bound H H.height (mark (H := H)) := ⟨.height,HullTriangle.bounded H⟩

theorem lt_mark {x y : X → O H} (l : Term H Γ (fun z => mark (x z)))
    (r : Term H Γ (fun z => mark (y z))) : Def H Γ (fun z => x z < y z) :=
  Def.mem l r

theorem eq_mark {x y : X → O H} (l : Term H Γ (fun z => mark (x z)))
    (r : Term H Γ (fun z => mark (y z))) : Def H Γ (fun z => x z = y z) :=
  (Def.eq l r).congr fun _ => mark_inj.eq_iff

theorem le_mark {x y : X → O H} (l : Term H Γ (fun z => mark (x z)))
    (r : Term H Γ (fun z => mark (y z))) : Def H Γ (fun z => x z ≤ y z) :=
  (lt_mark (x:=y) (y:=x) r l).neg.congr fun _ => not_lt

theorem exOrd {P : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → O H, Term H Δ (fun z => mark (y z)) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (Map.fst H Γ mark) Prod.snd (Term.snd H _ _)).ex (marks H)

theorem exOld (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → Old V, Term H Δ (fun z => (y z).val) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (Map.fst H Γ old) Prod.snd (Term.snd H _ _)).ex (olds H)

theorem allOld (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → Old V, Term H Δ (fun z => (y z).val) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (Map.fst H Γ old) Prod.snd (Term.snd H _ _)).all (olds H)

theorem allOrd {P : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → O H, Term H Δ (fun z => mark (y z)) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (Map.fst H Γ mark) Prod.snd (Term.snd H _ _)).all (marks H)

theorem pair_old_def {x y z : X → Old V} (p : Term H Γ (fun t => (z t).val))
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => Graph.Pair (part V) (z t) (x t) (y t)) :=
  (Bare.Endpoint.Local.pair p l r).congr fun _ => (Image.pair_part H _ _ _).symm

theorem entry_old_def {x y z : X → Old V} (p : Term H Γ (fun t => (z t).val))
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => Graph.Entry (part V) (z t) (x t) (y t)) :=
  (Def.entry p l r).congr fun _ => (Image.entry_part H _ _ _).symm

theorem mem_old_def {x y : X → Old V}
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => Mem (part V) (x t) (y t)) := Def.mem l r

theorem eq_old_def {x y : X → Old V}
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => x t = y t) := (Def.eq l r).congr fun _ => Subtype.val_inj

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem exN (H : HeadData V) {P : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ i : Y → Num V, Term H Δ (nat ∘ i) → Def H Δ (fun z => P (π z) (i z))) :
    Def H Γ (fun x => ∃ i, P x i) :=
  (h Prod.fst (Map.fst H Γ nat) Prod.snd (Term.snd H _ _)).ex (numbers H)

variable {x r g q : X → Old V} {z y i : X → Num V} {a : X → O H}

theorem test_def (names : BareRun.Named H) {P : Raw.Pred} (p : Raw.PRPred P)
    (l : Term H Γ (nat ∘ z)) (t : Term H Γ (nat ∘ y)) :
    Def H Γ (fun v => P R (R.pair (z v) (y v))) := by
  obtain ⟨c,_,u⟩ := p
  obtain ⟨g,e⟩ := TestGraphs.relation H.model (BareRun.formula (indexOf c)) (NatPlus.wObj H)
  refine (Def.entry (Term.const H (.old g.property)) l t).congr fun v => ?_
  change Graph.Entry V g.val (numeral H (z v)).val (numeral H (y v)).val ↔ _
  rw [← Image.entry_part H g (numeral H (z v)) (numeral H (y v)),e]
  exact (and_iff_right (NatPlus.mem H _)).trans ((and_iff_right (NatPlus.mem H _)).trans
    ((names.ok _ _ _).trans ((R.test _ _ _).trans (u R _))))

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem put_def (pg : Term H Γ (old ∘ g)) (pi : Term H Γ (nat ∘ i)) (pa : Term H Γ (mark ∘ a))
    (pq : Term H Γ (old ∘ q)) : Def H Γ (fun v => put H (g v) (i v) (a v) = q v) := by
  have m : Def H Γ (fun v => ∀ w : Old V, Mem (part V) w (q v) ↔
      Mem (part V) w (g v) ∨ Graph.Pair (part V) w (numeral H (i v)) (obj H (a v))) := by
    refine allOld H ?_
    intro Y Δ π n w t
    exact (mem_old_def t (n.term pq)).iff ((mem_old_def t (n.term pg)).or
      (pair_old_def (H := H) (x := numeral H ∘ i ∘ π) (y := obj H ∘ a ∘ π) t (n.term pi) (n.term pa)))
  refine m.congr fun v => ?_
  have h (w) : Mem (part V) w (put H (g v) (i v) (a v)) ↔ _ :=
    (NameCode.adjoin H (g v) (NameCode.pair H (numeral H (i v)) (obj H (a v)))).choose_spec w
  simp only [← NameCode.pair_eq (H := H),eq_comm (a := NameCode.pair H _ _),← h]
  exact ⟨fun e => Image.ext H.model fun w => (e w).symm,by intro e;rw [e];simp⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem pack_def (pa : Term H Γ (mark ∘ a)) (pr : Term H Γ (old ∘ r)) (pz : Term H Γ (nat ∘ z))
    (pg : Term H Γ (old ∘ g)) (px : Term H Γ (old ∘ x)) :
    Def H Γ (fun v => pack H (a v) (r v) (z v) (g v) = x v) := by
  have d : Def H Γ (fun v => ∃ l m, Graph.Pair (part V) l (numeral H (z v)) (g v) ∧
      Graph.Pair (part V) m (r v) l ∧ Graph.Pair (part V) (x v) (obj H (a v)) m) := by
    refine exOld H ?_
    intro Y Δ π n l t
    refine exOld H ?_
    intro Z Θ ρ u m w
    let k := n.trans u
    exact (pair_old_def (H := H) (x := numeral H ∘ z ∘ π ∘ ρ) (u.term t) (k.term pz) (k.term pg)).and
      ((pair_old_def (H := H) w (k.term pr) (u.term t)).and
        (pair_old_def (H := H) (x := obj H ∘ a ∘ π ∘ ρ) (k.term px) (k.term pa) w))
  refine d.congr fun _ => ?_
  simp only [← NameCode.pair_eq (H := H),pack]
  constructor
  · rintro ⟨_,_,rfl,rfl,p⟩;exact p
  exact fun p => ⟨_,_,rfl,rfl,p⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem entry_def (pg : Term H Γ (old ∘ g)) (pi : Term H Γ (nat ∘ i)) (pa : Term H Γ (mark ∘ a)) :
    Def H Γ (fun v => Entry H (g v) (i v) (a v)) :=
  entry_old_def (H := H) (x := numeral H ∘ i) (y := obj H ∘ a) pg pi pa

theorem valid_def (names : BareRun.Named H) (pz : Term H Γ (nat ∘ z)) (pg : Term H Γ (old ∘ g)) :
    Def H Γ (fun v => ValidLog R H (z v) (g v)) := by
  refine Def.all (c := nat) (S := fun v : X × Num V => ∀ b, Entry H (g v.1) v.2 b → v.2 < phys R (z v.1) ∧ ∀ c, Entry H (g v.1) v.2 c → b = c) ?_ (numbers H)
  refine allOrd ?_
  intro Y Δ π n b t
  have gi := n.term (pg.fst nat)
  have ii := n.term (Term.snd H Γ (nat (V := V)))
  refine (entry_def gi ii t).imp (Def.and ?_ (allOrd ?_))
  · have w := test_def R names (Raw.PR.id.right.lt (phys_pr.comp Raw.PR.id.left))
      (z := z ∘ Prod.fst ∘ π) (y := Prod.snd ∘ π) (n.term (pz.fst nat)) ii
    simpa only [Function.comp_apply,R.left_pair,R.right_pair] using w
  intro Z Θ ρ u c w
  exact (entry_def (u.term gi) (u.term ii) w).imp (eq_mark (u.term t) w)

theorem reply_def (names : BareRun.Named H) (pz : Term H Γ (nat ∘ z)) (pi : Term H Γ (nat ∘ i)) :
    Def H Γ (fun v => Reply R (head R (z v)) (i v)) := by
  have e := test_def R names (reply_pr Raw.PR.id.left Raw.PR.id.right) pz pi
  simpa only [R.left_pair,R.right_pair] using e

theorem load_def (names : BareRun.Named H) (px : Term H Γ (old ∘ x)) (pz : Term H Γ (nat ∘ z))
    (pg : Term H Γ (old ∘ g)) : Def H Γ (fun v => Load R H (x v) (z v) (g v)) := by
  refine (valid_def R names pz pg).and (((eq_old_def (y := numeral H ∘ z) px pz).and (exN H ?_)).or (exOrd ?_))
  · intro Y Δ π n j t
    exact (reply_def R names (z := z ∘ π) (n.term pz) t).and
      (put_def (g := fun _ => emptyLog H) (a := fun _ => zero H) (Term.const H (.old (obj H (zero H)).property)) t (Term.const H (.old (obj H (zero H)).property)) (n.term pg))
  intro Y Δ π n a t
  refine exOld H ?_
  intro Z Θ ρ k r w
  let l := n.trans k
  exact pack_def (a := a ∘ ρ) (r := r) (z := z ∘ π ∘ ρ) (g := g ∘ π ∘ ρ) (x := x ∘ π ∘ ρ)
    (k.term t) w (l.term pz) (l.term pg) (l.term px)

theorem slot_def (names : BareRun.Named H) (px : Term H Γ (old ∘ x)) (pi : Term H Γ (nat ∘ i))
    (pa : Term H Γ (mark ∘ a)) : Def H Γ (fun v => Slot R H (x v) (i v) (a v)) := by
  refine exN H ?_
  intro Y Δ π n z t
  refine exOld H ?_
  intro Z Θ ρ k g w
  let l := n.trans k
  exact (load_def R names (x := x ∘ π ∘ ρ) (z := z ∘ ρ) (l.term px) (k.term t) w).and
    (entry_def (i := i ∘ π ∘ ρ) (a := a ∘ π ∘ ρ) w (l.term pi) (l.term pa))

theorem push_def (names : BareRun.Named H) (pa : Term H Γ (mark ∘ a)) (pr : Term H Γ (old ∘ r))
    (py : Term H Γ (nat ∘ y)) (pg : Term H Γ (old ∘ g)) (pz : Term H Γ (nat ∘ z)) (px : Term H Γ (old ∘ x)) :
    Def H Γ (fun v => pack H (a v) (r v) (y v) (put H (g v) (phys R (z v)) (a v)) = x v) := by
  obtain ⟨f,u⟩ := run_graph R names phys_pr
  have e : Calc H Γ (phys R ∘ z) :=
    (Def.entry (Term.const H (.old f.property)) (pz.fst nat) (Term.snd H _ _)).congr fun v => (u _ _).trans eq_comm
  refine e.bind (numbers H) (S := fun v => pack H (a v.1) (r v.1) (y v.1) (put H (g v.1) v.2 (a v.1)) = x v.1) ?_
  have t : Def H (up Γ nat) (fun v => ∃ f, put H (g v.1) v.2 (a v.1) = f ∧
      pack H (a v.1) (r v.1) (y v.1) f = x v.1) := by
    refine exOld H ?_
    intro Y Δ π n f w
    exact (put_def (g := g ∘ Prod.fst ∘ π) (i := Prod.snd ∘ π) (a := a ∘ Prod.fst ∘ π)
      (n.term (pg.fst nat)) (n.term (Term.snd H _ _)) (n.term (pa.fst nat)) w).and
      (pack_def (a := a ∘ Prod.fst ∘ π) (r := r ∘ Prod.fst ∘ π) (z := y ∘ Prod.fst ∘ π)
        (x := x ∘ Prod.fst ∘ π) (n.term (pa.fst nat)) (n.term (pr.fst nat)) (n.term (py.fst nat)) w (n.term (px.fst nat)))
  exact t.congr fun _ => by simp

theorem child_def (names : BareRun.Named H) (pa : Term H Γ (mark ∘ a)) (pr : Term H Γ (old ∘ r))
    (px : Term H Γ (old ∘ x)) : Def H Γ (fun v => Child R H (a v) (r v) (x v)) := by
  refine exN H ?_
  intro Y Δ π n z t
  refine exN H ?_
  intro Z Θ ρ k y w
  let l := n.trans k
  have e := test_def R names step_pr (z := z ∘ ρ) (k.term t) w
  simp only [R.left_pair,R.right_pair,comp_apply] at e
  refine e.and (((eq_mark (x := a ∘ π ∘ ρ) (y := fun _ => zero H) (l.term pa) (Term.const H (.old (obj H (zero H)).property))).and
    ((eq_old_def (y := numeral H ∘ z ∘ ρ) (l.term pr) (k.term t)).and
      (eq_old_def (y := numeral H ∘ y) (l.term px) w))).or
    ((lt_mark (x := fun _ => zero H) (y := a ∘ π ∘ ρ) (Term.const H (.old (obj H (zero H)).property)) (l.term pa)).and (exOld H ?_)))
  intro W Λ σ u g b
  let m := l.trans u
  exact (load_def R names (x := r ∘ π ∘ ρ ∘ σ) (z := z ∘ ρ ∘ σ) (m.term pr) ((k.trans u).term t) b).and
    (push_def R names (a := a ∘ π ∘ ρ ∘ σ) (r := r ∘ π ∘ ρ ∘ σ) (y := y ∘ σ) (z := z ∘ ρ ∘ σ)
      (x := x ∘ π ∘ ρ ∘ σ) (m.term pa) (m.term pr) (u.term w) b ((k.trans u).term t) (m.term px))

variable {u : X → Old V} {s t j : X → Num V} {d : X → O H}

theorem pair_def (names : BareRun.Named H) (ps : Term H Γ (nat ∘ s)) (pt : Term H Γ (nat ∘ t))
    (pj : Term H Γ (nat ∘ j)) : Def H Γ (fun v => R.pair (s v) (t v) = j v) := by
  have l := test_def R names (Raw.PR.id.left.left.eq Raw.PR.id.right) pj ps
  have r := test_def R names (Raw.PR.id.left.right.eq Raw.PR.id.right) pj pt
  refine (l.and r).congr fun v => ?_
  simp only [R.left_pair,R.right_pair]
  constructor
  · rintro ⟨p,q⟩;rw [← p,← q,R.pair_unpair]
  intro e; rw [← e,R.left_pair,R.right_pair];trivial

theorem parent_def (names : BareRun.Named H) (ps : Term H Γ (nat ∘ s)) (pt : Term H Γ (nat ∘ t))
    (pj : Term H Γ (nat ∘ j)) : Def H Γ (fun v => Parent R (head R (s v)) (t v) (j v)) := by
  have h : Def H Γ (fun v => ∃ w, R.pair (s v) (t v) = w ∧
      Parent R (head R (R.left w)) (R.right w) (j v)) := by
    refine exN H ?_
    intro Y Δ π m w l
    have z := loc_pr.comp Raw.PR.id.left.left
    have e := test_def R names (parent_pr (get_pr z.left.left z.right) Raw.PR.id.left.right Raw.PR.id.right)
      l (y := j ∘ π) (m.term pj)
    simp only [R.left_pair,R.right_pair,comp_apply] at e
    exact (pair_def R names (s := s ∘ π) (t := t ∘ π) (m.term ps) (m.term pt) l).and e
  exact h.congr fun _ => by simp only [exists_eq_left',R.left_pair,R.right_pair]

theorem consult_def (names : BareRun.Named H) (pu : Term H Γ (old ∘ u)) (pt : Term H Γ (nat ∘ t))
    (pd : Term H Γ (mark ∘ d)) : Def H Γ (fun v => consult R H (u v) (t v) (d v)) := by
  refine exN H ?_
  intro Y Δ π m z pz
  refine exOld H ?_
  intro Z Θ ρ n g pg
  refine (load_def R names (x := u ∘ π ∘ ρ) (z := z ∘ ρ) ((m.trans n).term pu) (n.term pz) pg).and (exN H ?_)
  intro W Λ σ l i pi
  let q := (m.trans n).trans l
  exact (parent_def R names (s := z ∘ ρ ∘ σ) (t := t ∘ π ∘ ρ ∘ σ) ((n.trans l).term pz) (q.term pt) pi).and
    (entry_def (g := g ∘ σ) (a := d ∘ π ∘ ρ ∘ σ) (l.term pg) pi (q.term pd))

variable (names : BareRun.Named H)

include names in
theorem address_read : Calc H {old} (address R H) := by
  have t : Term H {old} (old (V := V)) := .inl rfl
  have q : Def H (up {old} nat) (fun v => ∃ g, Load R H v.1 v.2 g) :=
    (load_def R names (x := fun v : (Old V × Num V) × Old V => v.1.1) (z := fun v => v.1.2) (g := Prod.snd)
      ((t.fst nat).fst old) ((Term.snd H _ _).fst _) (Term.snd H _ _)).ex (olds H)
  refine (q.or (((q.ex (numbers H)).neg.fst nat).and (Def.eq (Term.const H (.old (numeral H R.zero).property)) (Term.snd H _ _)))).congr ?_
  rintro ⟨x,i⟩
  change _ ↔ address R H x = i
  by_cases h : ∃ z g, Load R H x z g
  · refine ⟨fun p => ?_,?_⟩
    · obtain ⟨_,l⟩ := p.resolve_right fun e => e.1 h
      exact address_eq R l
    rintro rfl
    rw [address,dif_pos h]
    exact .inl h.choose_spec
  rw [address,dif_neg h]
  exact ⟨fun p => Subtype.ext (p.resolve_left (fun l => h ⟨_,l⟩)).2,fun p => .inr ⟨h,congrArg Subtype.val p⟩⟩

include names in
theorem column_read {F : Raw.Func} (h : Raw.PR F) : Calc H {old} (F R ∘ address R H) := by
  obtain ⟨g,e⟩ := run_graph R names h
  refine ((address_read R names).fst nat).bind (numbers H) (S := fun v => F R v.2 = v.1.2) ?_
  exact (Def.entry (Term.const H (.old g.property)) (Term.snd H _ _) ((Term.snd H _ _).fst _)).congr
    fun _ => (e _ _).trans eq_comm

end
end R5WFreeze.Safe
