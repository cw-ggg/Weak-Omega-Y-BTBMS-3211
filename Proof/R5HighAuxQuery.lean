import R5HighAuxGraph

/-! 以存在量词同时更换两对名称，查询不要求实数名外延。 -/
set_option autoImplicit false
namespace R5HighAux
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open SetTree (Obj Point elem)
variable {K r : ℕ} {N R O : Type} {B : Frame K (r+1) 2 N R O}
  {A : SetTree.Arithmetic B.test B.sets} {v : Val N R O}

def args (n m : N) (X Y : R) (d : O) : Args 2 N R O :=
  ⟨![n,m],![X,Y],fun _ => d⟩

def row (B : Frame K (r+1) 2 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin r) (d : O) (t : Lex (Keys K O)) (x y : Obj A) :=
  ∃ (p q : Point A) (X Y : R), elem p = x ∧ elem q = y ∧
    Ranking.names B p.graph.rel X ∧ Ranking.names B q.graph.rel Y ∧
    B.rel i.succ (ofLex t) (args p.root q.root X Y d)

def pairEq (x y : ℕ) : F K (r+1) 2 := equal.rename (Script.Form.args x y)

theorem pairEq_iff {p q : Point A} {x y : ℕ} (a : represents B v x p) (b : represents B v y q) :
    B.holds v (pairEq x y) ↔ elem p = elem q := by
  rw [pairEq,F.rename_spec]
  exact equal_iff (by simpa [represents,Val.subst,Script.Form.args] using a)
    (by simpa [represents,Val.subst,Script.Form.args] using b)

def query (i : Fin r) : F K (r+1) 2 :=
  setAt 2 (setAt 3 ((pairEq 0 2).both ((pairEq 1 3).both
    (.atom (.call i.succ (keys K) (args 2 3 2 3 (K+1)))))))

theorem query_iff (i : Fin r) {p q : Point A} (a : represents B v 0 p) (b : represents B v 1 q) :
    B.holds v (query i) ↔
      row B i (v.ord (K+1)) (toLex (v.ord ∘ keys K)) (elem p) (elem q) := by
  rw [query,setAt_iff A]
  simp only [setAt_iff A,F.holds_both]
  have read (u w : Point A) (X Y : R) (s : Ranking.names B u.graph.rel X)
      (l : Ranking.names B w.graph.rel Y) := by
    let z := bind (bind v 2 u.root X) 3 w.root Y
    have a₀ : represents B z 0 p := by simpa [represents,z,bind] using a
    have a₁ : represents B z 1 q := by simpa [represents,z,bind] using b
    have a₂ : represents B z 2 u := by simp [represents,z,bind,s]
    have a₃ : represents B z 3 w := by simp [represents,z,bind,l]
    have e : z.arg (args 2 3 2 3 (K+1)) = args u.root w.root X Y (v.ord (K+1)) := by
      unfold Val.arg args
      congr 1 <;> funext j <;> fin_cases j <;> simp [z,bind]
    exact And.intro (pairEq_iff a₀ a₂) (And.intro (pairEq_iff a₁ a₃) e)
  constructor
  · rintro ⟨u,X,s,w,Y,l,c,e,f⟩
    obtain ⟨g,h,k⟩ := read u w X Y s l
    rw [Frame.holds,Frame.atom,k] at f
    exact ⟨u,w,X,Y,(g.mp c).symm,(h.mp e).symm,s,l,f⟩
  rintro ⟨u,w,X,Y,c,e,s,l,f⟩
  obtain ⟨g,h,k⟩ := read u w X Y s l
  refine ⟨u,X,s,w,Y,l,g.mpr c.symm,h.mpr e.symm,?_⟩
  rw [Frame.holds,Frame.atom,k]
  exact f

variable [LinearOrder O] {S : Signature K (r+1) 2} (h : Good B S)
include h

theorem legal (t : Keys K O) : B.legal t ↔ Monotone t := by
  constructor
  · intro g i j l
    simpa only [h.lt,h.o,le_iff_lt_or_eq] using g i j l
  intro g i j l
  simpa only [h.lt,h.o,le_iff_lt_or_eq] using g l

theorem past (u t : Keys K O) : B.earlier u t ↔ toLex u < toLex t := by
  simp only [Frame.earlier,h.lt,h.o]
  rfl

theorem prior (i j : Fin r) (d : O) (u t : Lex (Keys K O)) (x y : Obj A) :
    row (B.mask i.succ (ofLex t)) j d u x y ↔
    (j = i → u < t) ∧ row B j d u x y := by
  by_cases e : j = i
  · subst j
    have read (a : Args 2 N R O) :
        (B.mask i.succ (ofLex t)).rel i.succ (ofLex u) a ↔ u < t ∧ B.rel i.succ (ofLex u) a := by
      simp only [Frame.mask,if_true,past h,toLex_ofLex]
      exact ⟨fun z => ⟨z.1.2,z.2⟩,fun z => ⟨⟨((h.recursion _ _ _).mp z.2).1,z.1⟩,z.2⟩⟩
    simp only [row,read,forall_const]
    constructor
    · rintro ⟨p,q,X,Y,a,b,c,f,l,g⟩
      exact ⟨l,p,q,X,Y,a,b,c,f,g⟩
    rintro ⟨l,p,q,X,Y,a,b,c,f,g⟩
    exact ⟨p,q,X,Y,a,b,c,f,l,g⟩
  simp only [row,Frame.mask,Fin.succ_inj,e,if_false,false_implies,true_and]
  rfl

#print axioms query_iff
#print axioms prior
end R5HighAux
