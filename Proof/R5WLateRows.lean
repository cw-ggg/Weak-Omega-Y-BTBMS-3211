import R5WJoin

/-! 用同一次执行的实付前缀筛选旧覆盖，无须采样函数有旧图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

def Row (P : Setup (events F D) M.toHeadData n K S) (g : U) (b : Old V)
    (e : Event F) (d : Old V) := ∀ y, Mem (part V) y d ↔
      Mem (part V) y b ∧ ¬ P.picked (view V g) e y

def PaidRow (P : Setup (events F D) M.toHeadData n K S) (g : U) (b : Old V)
    (t : Event F) (d : Old V) := ∃ x a, paid F x a < t ∧ Row P g b (paid F x a) d

theorem row_chain (run : P.run g) (b w : Old V) (all : ∀ d, Mem (part V) d w → ∃ e, Row P g b e d) :
    Chain w := by
  let H := M.toHeadData
  let C := events F D
  rintro s sub ⟨d,m⟩
  let A := fun e => ∃ d, Mem (part V) d s ∧ Row P g b e d
  have test : Def V {C.code} A := by
    have a : Term {C.code} C.code := .inl rfl
    refine HullTriangle.exOld H ?_
    intro Y Γ π h q r
    refine (Def.mem r (.const _)).and (HullTriangle.allOld H ?_)
    intro Z Δ ρ k y v
    exact (Def.mem v (k.term r)).iff ((Def.mem v (.const _)).and
      (P.picked_def (known_view (.const g)) (e := π ∘ ρ) (x := y) ((h.trans k).term a) v).neg)
  obtain ⟨e,p⟩ := all _ (sub d m)
  obtain ⟨z,l,f⟩ := test.separate H C.bound (fun i => (C.cover _).mpr ⟨i,rfl⟩)
  obtain ⟨j,mj,small⟩ := regular H z ⟨_,(f e).mpr ⟨_,m,p⟩⟩
  obtain ⟨u,rfl⟩ := (C.cover _).mp (l _ mj)
  obtain ⟨x,hx,r⟩ := (f u).mp mj
  refine ⟨x,hx,fun y my v mv => ?_⟩
  obtain ⟨i,k⟩ := all _ (sub y my)
  have le : u ≤ i := le_of_not_gt fun lt => small _ ((stamped F D _ _).mpr lt) ((f i).mpr ⟨_,my,k⟩)
  exact (k v).mpr (((r v).mp mv).imp_right (mt (prior_pick M P run le v)))

theorem paid_ready (run : P.run g) (l : (∃ x, t = paid F x false) ∨ t = last F)
    (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (small : ¬ Wide M.toHeadData (events F D) t)
    (localRows : ∀ b, Test M.toHeadData {old} (PaidRow P g b t)) :
    ∃ p : Num V → Set.Iio t, ReadableAt D p ∧ Cofinal M.toHeadData p ∧ R5WWindows.Ready P g p := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨p,m,r,c,_⟩ := R5WLimits.probe run ne many small
  have lt : middle F < t := by
    rcases l with ⟨x,rfl⟩|rfl <;> exact by_row F (by simp [row,R5WChart.middle,paid,R5WChart.last,R5WChart.single,site])
  obtain ⟨u,a,h⟩ := many _ lt
  obtain ⟨k,w⟩ := c _ h
  refine ⟨p,r,c,.inr ⟨m,?_⟩⟩
  intro b d s loss incl
  obtain ⟨v,q⟩ := (localRows b).window s
  obtain ⟨z,zq⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => s) 6 v) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at zq
  have eq (x) : Mem (part V) x z ↔ Mem (part V) x s ∧ PaidRow P g b t x :=
    (zq x).trans (and_congr_right (q x))
  refine ⟨z,fun x mx => ((eq x).mp mx).1,?_,R5WWindows.of_prune (chain_min H z (row_chain run b z ?_)) b⟩
  · intro i
    let j := max i k
    refine ⟨j,le_max_left ..,(eq _).mpr ⟨incl j,?_⟩⟩
    have lo : middle F < (p j).val := a.trans_le (w _ (le_max_right ..))
    have hi : (p j).val < last F := (p j).property.trans_le (top _ _)
    have hit : ∃ x b, (p j).val = paid F x b := by
      rcases cases_event F (p j).val with e|⟨v,m,b,e⟩|e|e|e
      · rw [e] at lo; exact (lo.not_ge (bottom _ _)).elim
      · rw [e] at lo
        exact (lo.not_ge (by_row F (by simp [row,R5WChart.empty,R5WChart.middle,R5WChart.single,site])).le).elim
      · exact (lo.ne' e).elim
      · exact e
      exact (hi.ne e).elim
    obtain ⟨x,o,e⟩ := hit
    exact ⟨x,o,by rw [← e]; exact (p j).property,by rw [← e]; exact loss j⟩
  intro x mx
  obtain ⟨y,o,_,t⟩ := ((eq x).mp mx).2
  exact ⟨_,t⟩
end R5WLate
