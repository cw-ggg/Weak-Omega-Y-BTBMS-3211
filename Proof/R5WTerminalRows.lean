import R5WTerminalProgram
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WBranches R5WFreeze R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {x y z g a : X → Old V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H)
  {p r : X → Old V}
include names

theorem log_form (b : Term Γ r) (v : Term Γ z) (f : Term Γ g) :
    Form V Γ (fun i => Log R H (r i) (z i) (g i)) := by
  refine ((Form.mem b (Term.const _)).and (Form.ex H ?_)).or (Form.ex H ?_)
  · intro Y Δ π m u t
    exact (respond_form R names (m.term v) t).and (add_form H (Term.const _) t (Term.const _) (m.term f))
  intro Y Δ π m u t
  refine Form.ex H ?_
  intro Z Θ ρ n s q
  let h := m.trans n
  exact packed_form H (h.term b) (n.term t) q (h.term v) (h.term f)

theorem fresh_form (a : O H) (b : Term Γ r) (v : Term Γ z) (w : Term Γ p) (d : Term Γ y) (l : Term Γ x) :
    Form V Γ (fun i => Fresh R H a (r i) (z i) (p i) (y i) (x i)) := by
  refine (number_form R names v w).and (Form.ex H ?_)
  intro Y Δ π m u t
  refine Form.ex H ?_
  intro Z Θ ρ n s q
  let h := m.trans n
  exact (log_form R names (h.term b) (h.term v) (n.term t)).and
    ((add_form H (n.term t) (h.term w) (Term.const _) q).and
      (packed_form H (h.term l) (Term.const _) (h.term b) (h.term d) q))

theorem inherit_form (b : Term Γ r) (w : Term Γ p) (d : Term Γ y) (l : Term Γ x) :
    Form V Γ (fun i => Inherit R H (r i) (p i) (y i) (x i)) := by
  refine Form.ex H ?_
  intro Y Δ π m u t
  refine (chain_form H (m.term b) t).and (Form.ex H ?_)
  intro Z Θ ρ n s q
  let h := m.trans n
  exact (place_form H (n.term t) q).and ((respond_form R names q (h.term w)).and
    (copy_form H (n.term t) (h.term d) (h.term l)))

theorem make_form (a : O H) (b : Term Γ r) (v : Term Γ z) (d : Term Γ y) (l : Term Γ x) :
    Form V Γ (fun i => Make R H a (r i) (z i) (y i) (x i)) := by
  refine ((Form.ex H ?_).neg.and (Form.eq l d)).or (Form.ex H ?_)
  · intro Y Δ π m u t;exact respond_form R names (m.term d) t
  intro Y Δ π m u t
  exact (respond_form R names (m.term d) t).and
    ((fresh_form R names a (m.term b) (m.term v) t (m.term d) (m.term l)).or
      ((number_form R names (m.term v) t).neg.and
        (inherit_form R names (m.term b) t (m.term d) (m.term l))))

def Fill (D : Grid R H) (a : O H) (r i x : Old V) := ∃ z, Place H r z ∧ ∃ g, D.rel z g ∧
  ∃ y, Graph.Entry (part V) g i y ∧ Make R H a r z y x

theorem fill_form (D : Grid R H) (a : O H) : Nonempty (R5WBodies.Cell V (Fill R D a)) := by
  apply Form.cell H
  let Δ := ({fun z => z.1.1,fun z => z.1.2,Prod.snd} : Set ((Old V × Old V) × Old V → Old V))
  have b : Term Δ (fun v => v.1.1) := .inl (.inl rfl)
  have i : Term Δ (fun v => v.1.2) := .inl (.inr (.inl rfl))
  have l : Term Δ Prod.snd := .inl (.inr (.inr rfl))
  refine Form.ex H ?_
  intro Y Ψ π m z t
  refine (place_form H (m.term b) t).and (Form.ex H ?_)
  intro Z Θ ρ n g q
  refine (Form.ofRule D.rule (n.term t) q).and (Form.ex H ?_)
  intro T Ω σ k y u
  let h := m.trans (n.trans k)
  exact (Form.entry (k.term q) (h.term i) u).and
    (make_form R names a (h.term b) ((n.trans k).term t) u (h.term l))

theorem spell (D : Grid R H) (a : O H) {r f i x : Old V} {z : Num V} (l : Load R H r z f) :
    Fill R D a r i x ↔ ∃ j, j < count R z ∧ i = numeral H j ∧
      Make R H a r (numeral H z) (child R H z j) x := by
  simp only [Fill,place l,exists_eq_left,D.read,exists_eq_left']
  constructor
  · rintro ⟨y,p,h⟩
    have t := (D.dom z).domain p
    let j : Num V := ⟨i.val,OldInduction.down H _ _ t⟩
    have v : j < count R z := by
      rw [← congrFun (congrFun R.less _ ) _]
      exact (num_lt names _ _).mpr t
    obtain rfl : y = child R H z j := (D.dom z).single p (D.atCell z _ v)
    exact ⟨j,v,rfl,h⟩
  rintro ⟨j,v,rfl,h⟩;exact ⟨_,D.atCell _ _ v,h⟩

omit names

def lenAt (H : HeadData V) (r : Old V) := count R (R5WFreeze.address R H r)

def Output (H : HeadData V) (a : O H) (r : Old V) (j : Num V) (x : Old V) :=
  let z := R5WFreeze.address R H r
  Make R H a r (numeral H z) (child R H z j) x

open Classical

def kid (H : HeadData V) (a : O H) (r : Old V) (j : Num V) :=
  if h : ∃ x, Output R H a r j x then h.choose else r

theorem chosen {a : O H} {r f x : Old V} {z j : Num V} (l : Load R H r z f)
    (out : ∀ y, Make R H a r (numeral H z) (child R H z j) y ↔ y = x) :
    kid R H a r j = x := by
  have h : ∀ y, Output R H a r j y ↔ y = x := by
    intro y;rw [Output,address_eq R l];exact out _
  have e : ∃ y, Output R H a r j y := ⟨x,(h x).mpr rfl⟩
  rw [kid,dif_pos e];exact (h _).mp e.choose_spec

structure Array (H : HeadData V) (a : O H) (ok : Old V → Prop) where
  row : Old V → Old V
  test : Old V → Old V → Prop
  form : R5WRead.Rule V test
  read : ∀ r, ok r → ∀ y, test r y ↔ row r = y
  dom : ∀ r, ok r → Graph.OnDomain (part V) (row r) (numeral H (lenAt R H r))
  cell : ∀ r, ok r → ∀ j, j < lenAt R H r → At H (row r) j (kid R H a r j)

include names in
theorem array {ok : Old V → Prop} {a : O H}
    (live : ∀ r, ok r → ∃ z f, Load R H r z f)
    (uniqueOut : ∀ r, ok r → ∀ j, j < lenAt R H r → ∃! x, Output R H a r j x) :
    Nonempty (Array R H a ok) := by
  obtain ⟨D⟩ := grid R names
  obtain ⟨C⟩ := fill_form R names D a
  have ord (i j : Num V) : i < j ↔ Mem (part V) (numeral H i) (numeral H j) := by
    rw [← congrFun (congrFun R.less i) j];exact num_lt names _ _
  have get (r) : ∃ g, ok r → R5WBodies.Written (Fill R D a) r g ∧
      Graph.OnDomain (part V) g (numeral H (lenAt R H r)) ∧
        ∀ j, j < lenAt R H r → At H g j (kid R H a r j) := by
    by_cases hr : ok r
    case neg => exact ⟨r,fun u => (hr u).elim⟩
    obtain ⟨z,f,l⟩ := live r hr
    have w := address_eq R l
    have t (i x) : Fill R D a r i x ↔ ∃ j, Mem (part V) (numeral H j) (numeral H (lenAt R H r)) ∧
        i = numeral H j ∧ x = kid R H a r j := by
      rw [spell R names D a l,← w]
      refine exists_congr fun j => (and_congr_right fun u => and_congr_right fun _ => ?_).trans
        (and_congr (ord j (lenAt R H r)) Iff.rfl)
      have e := uniqueOut r hr j u
      rw [kid,dif_pos e.exists]
      exact ⟨fun h => e.unique h e.exists.choose_spec,by rintro rfl;exact e.exists.choose_spec⟩
    obtain ⟨g,b,d,u⟩ := C.build (H := H) (n := lenAt R H r) (kid := kid R H a r) t
    exact ⟨g,fun _ => ⟨b,d,fun _ h => u _ ((ord _ _).mp h)⟩⟩
  choose row read using get
  exact ⟨row,_,C.form.some,fun r hr _ => ⟨R5WBodies.written_unique H (read r hr).1,
    fun e => e ▸ (read r hr).1⟩,fun r hr => (read r hr).2.1,fun r hr => (read r hr).2.2⟩
end
end R5WTerminal
