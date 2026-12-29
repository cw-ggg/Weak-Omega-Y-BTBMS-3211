import R5HighAuxBound

/-! 把早阶段条件写到旧部语法中，以完整表为原子。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap Function
open Aux (Keys)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct HeadClock.OldDef Formula EdgeCode
variable {K r : ℕ} {B : Base}

abbrev Env (B : Base) := ℕ → Obj B

def slot (i : ℕ) : Var Env := fun _ s => s i

theorem pureCode (K r : ℕ) {P : Pred Env} (p : Def (Set.range slot) P) :
    ∃ q : Code K r, ∀ {B : Base} (T : Oracle K r B) s, q.eval T s ↔ P B s := by
  classical
  obtain ⟨f,m,e,a,h⟩ := p
  have coord (i) : ∃ j, f.free false i → slot j = e i := by
    by_cases b : f.free false i
    · obtain ⟨j,l⟩ := a i b
      exact ⟨j,fun _ => l⟩
    exact ⟨0,fun u => (b u).elim⟩
  choose d l using coord
  refine ⟨.basic f m d,fun {B} _ s => Iff.trans ?_ (h B s)⟩
  apply (Ren.identity f).transfer _ (fun _ _ => rfl)
  intro i hi
  exact congrFun (congrFun (l i hi) B) s

def Precedes (u v : Keys K ℕ) (B : Base) (s : Env B) :=
  ∃ i, (∀ j, j < i → s (u j) = s (v j)) ∧ Mem (part B.V) (s (u i)) (s (v i))

theorem pre_def (u v : Keys K ℕ) : Def (Set.range slot) (Precedes u v) := by
  have e (i) : Term (Set.range slot) (slot i) := ⟨_,rfl⟩
  unfold Precedes
  apply Def.any
  intro i
  refine Def.and (Def.finite ?_) (Def.mem (e (u i)) (e (v i)))
  intro j
  by_cases b : j < i
  · exact (Def.eq (e (u j)) (e (v j))).congr fun _ _ => by simp [b,slot]
  exact (Def.top _).congr fun _ _ => by simp [b]

theorem pre_iff {u v : Keys K ℕ} {s : Env B} {a t : Time K B}
    (p : digits B a = s ∘ u) (q : digits B t = s ∘ v) : Precedes u v B s ↔ a < t := by
  have x (i) : s (u i) = HeadClock.obj B.H (ofLex a i) := (congrFun p i).symm
  have y (i) : s (v i) = HeadClock.obj B.H (ofLex t i) := (congrFun q i).symm
  simp only [Precedes,x,y,(HeadClock.obj_inj B.H).eq_iff,← HeadClock.lt_iff]
  rfl

theorem removeMask (i : Fin r) (p : Code K (i.val+1)) (v : Keys K ℕ) :
    ∃ q : Code K r, ∀ {B : Base} (T : Oracle K r B) (s : Env B) (t : Time K B),
      digits B t = s ∘ v → (q.eval T s ↔ p.eval (earlier T i t) s) := by
  induction p generalizing v with
  | basic p m a => exact ⟨.basic p m a,fun _ _ _ _ => Iff.rfl⟩
  | read a u x =>
    by_cases e : index i a = i
    · obtain ⟨f,h⟩ := pureCode K r (pre_def u v)
      refine ⟨.both f (.read (index i a) u x),?_⟩
      intro B T s t l
      change (f.eval T s ∧ ∃ b, digits B b = s ∘ u ∧ T (index i a) b (s x)) ↔
        ∃ b, digits B b = s ∘ u ∧ (index i a = i → b < t) ∧ T (index i a) b (s x)
      rw [h]
      constructor
      · rintro ⟨k,b,w,j⟩
        exact ⟨b,w,fun _ => (pre_iff w l).mp k,j⟩
      rintro ⟨b,w,k,j⟩
      exact ⟨(pre_iff w l).mpr (k e),b,w,j⟩
    refine ⟨.read (index i a) u x,?_⟩
    intro B T s t _
    exact exists_congr fun b => and_congr Iff.rfl (and_iff_right (fun h => (e h).elim)).symm
  | neg _ ih =>
    obtain ⟨q,h⟩ := ih v
    exact ⟨.neg q,fun T s t l => not_congr (h T s t l)⟩
  | both _ _ ih jh =>
    obtain ⟨q,h⟩ := ih v
    obtain ⟨f,g⟩ := jh v
    exact ⟨.both q f,fun T s t l => and_congr (h T s t l) (g T s t l)⟩
  | ex _ ih =>
    obtain ⟨q,h⟩ := ih (Nat.succ ∘ v)
    exact ⟨.ex q,fun T s t l => exists_congr fun x => h T (Hist.cons x s) t l⟩

theorem fullBody (P : Tables K r) (i : Fin r) :
    ∃ q : Code K r, ∀ {B : Base} (T : Oracle K r B) z, Solves P z T →
      ∀ t x, T i t x ↔ q.eval T (inputs (digits B t) x z) := by
  obtain ⟨q,h⟩ := removeMask i (P i) Fin.val
  refine ⟨q,fun T z a t x => (a i t x).trans (h T _ t ?_).symm⟩
  funext j
  simp only [comp_apply,inputs,dif_pos j.isLt]


theorem validKeys (K : ℕ) :
    Def (Set.range slot) (fun B s => ∃ t : Time K B, digits B t = s ∘ Fin.val) := by
  refine (Def.finite (p:=fun (i : Fin (K+1)) B s => ∃ a, ordObj B a = s i.val)
    (fun i => Def.isOrd (Γ:=Set.range slot) (f:=slot i.val) ⟨i.val,rfl⟩)).congr ?_
  intro B s
  constructor
  · intro h
    choose a l using h
    exact ⟨toLex a,funext l⟩
  rintro ⟨t,h⟩ i
  exact ⟨ofLex t i,congrFun h i⟩

theorem digits_inj : Injective (@digits K B) := by
  intro a b h
  exact ofLex.injective (funext fun i => HeadClock.obj_inj B.H (congrFun h i))

/-- 全域的右侧，遇到非法键直接为假。 -/
theorem unmasked (P : Tables K r) (i : Fin r) :
    ∃ q : Code K r, ∀ {B : Base} (T : Oracle K r B) (s : Env B),
      q.eval T s ↔ ∃ t, digits B t = s ∘ Fin.val ∧ (P i).eval (earlier T i t) s := by
  obtain ⟨q,h⟩ := removeMask i (P i) Fin.val
  obtain ⟨g,l⟩ := pureCode K r (validKeys K)
  refine ⟨.both g q,?_⟩
  intro B T s
  change (g.eval T s ∧ q.eval T s) ↔ _
  rw [l]
  constructor
  · rintro ⟨⟨t,e⟩,m⟩
    exact ⟨t,e,(h T s t e).mp m⟩
  rintro ⟨t,e,m⟩
  exact ⟨⟨t,e⟩,(h T s t e).mpr m⟩

/-- 以普通旧部公式和完整表原子给出整族方程，包括非法键。 -/
theorem equations (P : Tables K r) :
    ∃ q : Fin r → Code K r, ∀ {B : Base} (T : Oracle K r B) z,
      Solves P z T ↔ ∀ i (v : Keys K (Obj B)) x,
        (Code.read i Fin.val (K+1)).eval T (inputs v x z) ↔
          (q i).eval T (inputs v x z) := by
  choose q h using unmasked P
  refine ⟨q,?_⟩
  intro B T z
  have f (i) (v : Keys K (Obj B)) (x : Obj B) :
      (Code.read i Fin.val (K+1)).eval T (inputs v x z) ↔ ∃ t, digits B t = v ∧ T i t x := by
    have a : inputs v x z ∘ Fin.val = v := by
      funext j
      simp only [comp_apply,inputs,dif_pos j.isLt]
    change (∃ t, digits B t = inputs v x z ∘ Fin.val ∧ T i t (inputs v x z (K+1))) ↔ _
    rw [a,show inputs v x z (K+1) = x by simp [inputs]]
  have g (i) (v : Keys K (Obj B)) (x : Obj B) :
      (q i).eval T (inputs v x z) ↔
        ∃ t, digits B t = v ∧ (P i).eval (earlier T i t) (inputs v x z) := by
    rw [h i,show inputs v x z ∘ Fin.val = v by
      funext j
      simp only [comp_apply,inputs,dif_pos j.isLt]]
  simp only [f,g]
  constructor
  · intro w i v x
    exact exists_congr fun t => and_congr_right fun e => by rw [← e,w i t x]
  intro w i t x
  simpa only [digits_inj.eq_iff,exists_eq_left] using w i (digits B t) x

#print axioms pureCode
#print axioms removeMask
#print axioms fullBody
#print axioms equations
end R5HighAux.Old
