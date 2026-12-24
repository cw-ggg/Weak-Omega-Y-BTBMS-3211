import R5WFreezeRecord
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WHistory

variable {f h : Raw.Func}

theorem reply_pr (z : Raw.PR f) (j : Raw.PR h) :
    Raw.PRPred (fun A w => Reply A (row A (f A w)) (h A w)) := by
  have p := loc_pr.comp z
  have c := get_pr p.left.left p.right
  have b := (get_pr c Raw.PR.zero).right.eq Raw.PR.zero
  exact (b.and (parent_pr c Raw.PR.zero.succ j)).or (b.neg.and (parent_pr c Raw.PR.zero j))

theorem phys_pr : Raw.PR (fun A z => phys A z) := add_pr loc_pr.left.right loc_pr.right

theorem step_pr : Raw.PRPred (fun A z => Step A (A.left z) (A.right z)) := by
  have u := Raw.PR.id.left
  have v := Raw.PR.id.right
  have z := loc_pr.comp u
  have y := loc_pr.comp v
  have t := y.eq (site_pr z.left.left z.left.right y.right)
  have w := (replace_pr.comp (u.pair y.right)).eq v
  refine ((z.right.lt y.right).and ((y.right.lt (len_pr z.left.left)).and
    (t.and (w.and (reply_pr v (phys_pr.comp u)))))).of_iff ?_
  intro M _ _ V A i
  simp only [Step,A.left_pair,A.right_pair,row,col,word,phys,R5WPool.number,layer,R5WPool.bottom]

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem exN (H : HeadData V) {P : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ i : Y → Num V, Term Δ (nat ∘ i) → Def V Δ (fun z => P (π z) (i z))) :
    Def V Γ (fun x => ∃ i, P x i) :=
  (h Prod.fst (BoundedDef.Map.fst Γ nat) Prod.snd (Term.snd _ _)).ex (numbers H)

variable {x r g q : X → Old V} {z y i : X → Num V} {a : X → O H}

theorem test_def (names : BareRun.Named H) {P : Raw.Pred} (p : Raw.PRPred P)
    (l : Term Γ (nat ∘ z)) (t : Term Γ (nat ∘ y)) :
    Def V Γ (fun v => P R (R.pair (z v) (y v))) := by
  obtain ⟨c,_,u⟩ := p
  obtain ⟨g,e⟩ := TestGraphs.relation H.model (BareRun.formula (indexOf c)) (NatPlus.wObj H)
  refine (Def.entry (Term.const g.val) l t).congr fun v => ?_
  change Graph.Entry V g.val (numeral H (z v)).val (numeral H (y v)).val ↔ _
  rw [← Image.entry_part H g (numeral H (z v)) (numeral H (y v)),e]
  exact (and_iff_right (NatPlus.mem H _)).trans ((and_iff_right (NatPlus.mem H _)).trans
    ((names.ok _ _ _).trans ((R.test _ _ _).trans (u R _))))

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem put_def (pg : Term Γ (old ∘ g)) (pi : Term Γ (nat ∘ i)) (pa : Term Γ (mark ∘ a))
    (pq : Term Γ (old ∘ q)) : Def V Γ (fun v => put H (g v) (i v) (a v) = q v) := by
  have m : Def V Γ (fun v => ∀ w : Old V, Mem (part V) w (q v) ↔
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
theorem pack_def (pa : Term Γ (mark ∘ a)) (pr : Term Γ (old ∘ r)) (pz : Term Γ (nat ∘ z))
    (pg : Term Γ (old ∘ g)) (px : Term Γ (old ∘ x)) :
    Def V Γ (fun v => pack H (a v) (r v) (z v) (g v) = x v) := by
  have d : Def V Γ (fun v => ∃ l m, Graph.Pair (part V) l (numeral H (z v)) (g v) ∧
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
theorem entry_def (pg : Term Γ (old ∘ g)) (pi : Term Γ (nat ∘ i)) (pa : Term Γ (mark ∘ a)) :
    Def V Γ (fun v => Entry H (g v) (i v) (a v)) :=
  entry_old_def (H := H) (x := numeral H ∘ i) (y := obj H ∘ a) pg pi pa

theorem valid_def (names : BareRun.Named H) (pz : Term Γ (nat ∘ z)) (pg : Term Γ (old ∘ g)) :
    Def V Γ (fun v => ValidLog R H (z v) (g v)) := by
  refine Def.all (c := nat) (S := fun v : X × Num V => ∀ b, Entry H (g v.1) v.2 b → v.2 < phys R (z v.1) ∧ ∀ c, Entry H (g v.1) v.2 c → b = c) ?_ (numbers H)
  refine allOrd ?_
  intro Y Δ π n b t
  have gi := n.term (pg.fst nat)
  have ii := n.term (Term.snd Γ (nat (V := V)))
  refine (entry_def gi ii t).imp (Def.and ?_ (allOrd ?_))
  · have w := test_def R names (Raw.PR.id.right.lt (phys_pr.comp Raw.PR.id.left))
      (z := z ∘ Prod.fst ∘ π) (y := Prod.snd ∘ π) (n.term (pz.fst nat)) ii
    simpa only [Function.comp_apply,R.left_pair,R.right_pair] using w
  intro Z Θ ρ u c w
  exact (entry_def (u.term gi) (u.term ii) w).imp (eq_mark (u.term t) w)

theorem reply_def (names : BareRun.Named H) (pz : Term Γ (nat ∘ z)) (pi : Term Γ (nat ∘ i)) :
    Def V Γ (fun v => Reply R (head R (z v)) (i v)) := by
  have e := test_def R names (reply_pr Raw.PR.id.left Raw.PR.id.right) pz pi
  simpa only [R.left_pair,R.right_pair] using e

theorem load_def (names : BareRun.Named H) (px : Term Γ (old ∘ x)) (pz : Term Γ (nat ∘ z))
    (pg : Term Γ (old ∘ g)) : Def V Γ (fun v => Load R H (x v) (z v) (g v)) := by
  refine (valid_def R names pz pg).and (((eq_old_def (y := numeral H ∘ z) px pz).and (exN H ?_)).or (exOrd ?_))
  · intro Y Δ π n j t
    exact (reply_def R names (z := z ∘ π) (n.term pz) t).and
      (put_def (g := fun _ => emptyLog H) (a := fun _ => zero H) (Term.const _) t (Term.const _) (n.term pg))
  intro Y Δ π n a t
  refine exOld H ?_
  intro Z Θ ρ k r w
  let l := n.trans k
  exact pack_def (a := a ∘ ρ) (r := r) (z := z ∘ π ∘ ρ) (g := g ∘ π ∘ ρ) (x := x ∘ π ∘ ρ)
    (k.term t) w (l.term pz) (l.term pg) (l.term px)

theorem slot_def (names : BareRun.Named H) (px : Term Γ (old ∘ x)) (pi : Term Γ (nat ∘ i))
    (pa : Term Γ (mark ∘ a)) : Def V Γ (fun v => Slot R H (x v) (i v) (a v)) := by
  refine exN H ?_
  intro Y Δ π n z t
  refine exOld H ?_
  intro Z Θ ρ k g w
  let l := n.trans k
  exact (load_def R names (x := x ∘ π ∘ ρ) (z := z ∘ ρ) (l.term px) (k.term t) w).and
    (entry_def (i := i ∘ π ∘ ρ) (a := a ∘ π ∘ ρ) w (l.term pi) (l.term pa))

def slots (names : BareRun.Named H) : Slots H :=
  ⟨Slot R H,fun _ _ _ _ => single R,slot_def R names (x := fun v : (Old V × Num V) × O H => v.1.1) (i := fun v : (Old V × Num V) × O H => v.1.2)
    (a := Prod.snd) (((show Term {old} (old (V := V)) from .inl rfl).fst nat).fst mark)
    ((Term.snd _ _).fst _) (Term.snd _ _)⟩

theorem push_def (names : BareRun.Named H) (pa : Term Γ (mark ∘ a)) (pr : Term Γ (old ∘ r))
    (py : Term Γ (nat ∘ y)) (pg : Term Γ (old ∘ g)) (pz : Term Γ (nat ∘ z)) (px : Term Γ (old ∘ x)) :
    Def V Γ (fun v => pack H (a v) (r v) (y v) (put H (g v) (phys R (z v)) (a v)) = x v) := by
  obtain ⟨f,u⟩ := run_graph R names phys_pr
  have e : Calc H Γ (phys R ∘ z) :=
    (Def.entry (Term.const f.val) (pz.fst nat) (Term.snd _ _)).congr fun v => (u _ _).trans eq_comm
  refine e.bind (numbers H) (S := fun v => pack H (a v.1) (r v.1) (y v.1) (put H (g v.1) v.2 (a v.1)) = x v.1) ?_
  have t : Def V (up Γ nat) (fun v => ∃ f, put H (g v.1) v.2 (a v.1) = f ∧
      pack H (a v.1) (r v.1) (y v.1) f = x v.1) := by
    refine exOld H ?_
    intro Y Δ π n f w
    exact (put_def (g := g ∘ Prod.fst ∘ π) (i := Prod.snd ∘ π) (a := a ∘ Prod.fst ∘ π)
      (n.term (pg.fst nat)) (n.term (Term.snd _ _)) (n.term (pa.fst nat)) w).and
      (pack_def (a := a ∘ Prod.fst ∘ π) (r := r ∘ Prod.fst ∘ π) (z := y ∘ Prod.fst ∘ π)
        (x := x ∘ Prod.fst ∘ π) (n.term (pa.fst nat)) (n.term (pr.fst nat)) (n.term (py.fst nat)) w (n.term (px.fst nat)))
  exact t.congr fun _ => by simp

theorem child_def (names : BareRun.Named H) (pa : Term Γ (mark ∘ a)) (pr : Term Γ (old ∘ r))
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
end
end R5WFreeze
