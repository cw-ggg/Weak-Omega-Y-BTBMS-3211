import R5WFreezeLow
import R5WChartScan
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
open Classical
variable {x : Old V} {z k i : Num V} {a b : O H}

def consult (H : HeadData V) (x : Old V) (k : Num V) (a : O H) :=
  ∃ z g, Load R H x z g ∧ ∃ i, Parent R (head R z) k i ∧ Entry H g i a

theorem unique (p : consult R H x k a) (q : consult R H x k b) : a = b := by
  obtain ⟨z,g,l,i,t,u⟩ := p
  obtain ⟨y,f,h,j,v,w⟩ := q
  obtain ⟨rfl,rfl⟩ := Load.unique R l h
  obtain rfl := first_eq R t v
  exact (l.1 _ _ u).2 _ w

def label (H : HeadData V) (x : Old V) (k : Num V) : Label H :=
  if h : ∃ a, consult R H x k a then ↑h.choose else ⊥

theorem label_iff : label R H x k = ↑a ↔ consult R H x k a := by
  unfold label
  split
  · rename_i h
    rw [WithBot.coe_eq_coe]
    exact ⟨fun e => e ▸ h.choose_spec,unique R h.choose_spec⟩
  exact iff_of_false WithBot.bot_ne_coe (fun p => by exact ‹¬∃ a, consult R H x k a› ⟨_,p⟩)

theorem support (x : Old V) (k : Num V) : label R H x k = ⊥ ∨
    ∃ j t, Slot R H x j t ∧ label R H x k = ↑t := by
  by_cases eq : label R H x k = ⊥
  · exact .inl eq
  obtain ⟨t,e⟩ := WithBot.ne_bot_iff_exists.mp eq
  obtain ⟨z,g,l,j,_,q⟩ := (label_iff R).mp e.symm
  exact .inr ⟨_,t,⟨_,_,l,q⟩,e.symm⟩

def start (z : Num V) := if R.right (get R (head R z) R.zero) = R.zero then R.one else R.zero

theorem start_iff : Parent R (head R z) (start R z) i ↔ Reply R (head R z) i := by
  simp only [start,Reply]
  split <;> simp_all

variable {r : Old V}

theorem first_label (c : Child R H a r x)
    (h : ∀ z g, Load R H x z g → ∀ j, Reply R (head R z) j → k = start R z) : label R H x k = ↑a := by
  obtain ⟨z,y,g,p,l,e,_⟩ := Child.read R c
  rw [h _ _ l _ p.2.2.2.2,label_iff]
  exact ⟨_,_,l,_,(start_iff R).mpr p.2.2.2.2,e⟩

theorem last_label (h : ∀ z g, Load R H x z g → k = len R (head R z)) : label R H x k = ⊥ := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,q⟩ := WithBot.ne_bot_iff_exists.mp ne
  obtain ⟨z,g,l,_,t,_⟩ := (label_iff R).mp q.symm
  exact t.1.ne (h _ _ l)

section
variable {u : X → Old V} {s t j : X → Num V} {d : X → O H}

theorem pair_def (names : BareRun.Named H) (ps : Term Γ (nat ∘ s)) (pt : Term Γ (nat ∘ t))
    (pj : Term Γ (nat ∘ j)) : Def V Γ (fun v => R.pair (s v) (t v) = j v) := by
  have l := test_def R names (Raw.PR.id.left.left.eq Raw.PR.id.right) pj ps
  have r := test_def R names (Raw.PR.id.left.right.eq Raw.PR.id.right) pj pt
  refine (l.and r).congr fun v => ?_
  simp only [R.left_pair,R.right_pair]
  constructor
  · rintro ⟨p,q⟩;rw [← p,← q,R.pair_unpair]
  intro e; rw [← e,R.left_pair,R.right_pair];trivial

theorem parent_def (names : BareRun.Named H) (ps : Term Γ (nat ∘ s)) (pt : Term Γ (nat ∘ t))
    (pj : Term Γ (nat ∘ j)) : Def V Γ (fun v => Parent R (head R (s v)) (t v) (j v)) := by
  have h : Def V Γ (fun v => ∃ w, R.pair (s v) (t v) = w ∧
      Parent R (head R (R.left w)) (R.right w) (j v)) := by
    refine exN H ?_
    intro Y Δ π m w l
    have z := loc_pr.comp Raw.PR.id.left.left
    have e := test_def R names (parent_pr (get_pr z.left.left z.right) Raw.PR.id.left.right Raw.PR.id.right)
      l (y := j ∘ π) (m.term pj)
    simp only [R.left_pair,R.right_pair,comp_apply] at e
    exact (pair_def R names (s := s ∘ π) (t := t ∘ π) (m.term ps) (m.term pt) l).and e
  exact h.congr fun _ => by simp only [exists_eq_left',R.left_pair,R.right_pair]

theorem consult_def (names : BareRun.Named H) (pu : Term Γ (old ∘ u)) (pt : Term Γ (nat ∘ t))
    (pd : Term Γ (mark ∘ d)) : Def V Γ (fun v => consult R H (u v) (t v) (d v)) := by
  refine exN H ?_
  intro Y Δ π m z pz
  refine exOld H ?_
  intro Z Θ ρ n g pg
  refine (load_def R names (x := u ∘ π ∘ ρ) (z := z ∘ ρ) ((m.trans n).term pu) (n.term pz) pg).and (exN H ?_)
  intro W Λ σ l i pi
  let q := (m.trans n).trans l
  exact (parent_def R names (s := z ∘ ρ ∘ σ) (t := t ∘ π ∘ ρ ∘ σ) ((n.trans l).term pz) (q.term pt) pi).and
    (entry_def (g := g ∘ σ) (a := d ∘ π ∘ ρ ∘ σ) (l.term pg) pi (q.term pd))

theorem label_def (names : BareRun.Named H) (pu : Term Γ (old ∘ u)) (pt : Term Γ (nat ∘ t))
    (pd : Term Γ (mark ∘ d)) : Def V Γ (fun v => tag (label R H (u v) (t v)) = d v) := by
  have c : Def V (up Γ mark) (fun v => consult R H (u v.1) (t v.1) v.2) :=
    consult_def R names (u := u ∘ Prod.fst) (t := t ∘ Prod.fst) (d := Prod.snd)
      (pu.fst _) (pt.fst _) (Term.snd _ _)
  have q := HullTriangle.next_def (x := Prod.snd) (y := d ∘ Prod.fst) (Term.snd Γ mark) (pd.fst mark)
  refine (((c.and q).ex (bounded H)).or ((c.ex (bounded H)).neg.and
    (eq_mark (x := fun _ => zero H) (y := d) (Term.const _) pd))).congr ?_
  intro v
  simp only [comp_apply,← label_iff R]
  cases label R H (u v) (t v) using WithBot.recBotCoe <;> simp [R5WChoose.tag]
end
end
end R5WFreeze
