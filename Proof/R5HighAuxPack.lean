import R5HighAuxSignature

/-! 从给定 Good 模型的关系同时读出任意有限张表及其方程。 -/
set_option autoImplicit false
namespace R5HighAux
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open SetTree (Obj Point elem)
variable {K r : ℕ} {N R O : Type} {B : Frame K (r+1) 2 N R O}
  {A : SetTree.Arithmetic B.test B.sets}

def init {Z : Type} (x y : Z) (i : ℕ) := if i = 0 then x else y

theorem slots (t : Keys K O) (a : Args 2 N R O) :
    let w := (a.put t).subst (swap K)
    w.ord 0 = a.ord 0 ∧ tail w = Script.addr t := by
  refine ⟨?_,?_⟩
  · simp [Val.subst,swap,Script.swapSlots,Args.put]
  funext i
  by_cases e : i < K+1
  · simp only [tail,Val.subst,comp_apply,swap,Script.swapSlots,Nat.succ_ne_zero,if_false,
      Nat.add_sub_cancel,Script.addr,dif_pos e,keys,Args.put]
  simp [tail,Val.subst,swap,Script.swapSlots,Script.addr,show ¬i ≤ K by omega,keys,Args.put]

variable [LinearOrder O] {P : Program K r} (h : Good B (laws P))

def history (B : Frame K (r+1) 2 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin r) (d : O) (t : Lex (Keys K O))
    (j : Fin (i.val+1)) (u : Lex (Keys K O)) (x y : Obj A) :=
  (index i j = i → u < t) ∧ row B (index i j) d u x y

include h

theorem read (i : Fin r) (d : O) (t : Lex (Keys K O)) {p q : Point A} {X Y : R}
    (a : Ranking.names B p.graph.rel X) (b : Ranking.names B q.graph.rel Y) :
    B.rel i.succ (ofLex t) (args p.root q.root X Y d) ↔ Monotone (ofLex t) ∧
      (P i).eval SetTree.mem (Ranking.rank h (first P) d)
        (history B i d t) (init (elem p) (elem q)) (Script.addr (ofLex t)) := by
  let v := args p.root q.root X Y d
  let w := (v.put (ofLex t)).subst (swap K)
  have e : corr B w (init (elem p) (elem q)) := by
    intro j
    by_cases l : j = 0
    · subst j
      exact ⟨p,⟨a,rfl⟩,rfl⟩
    refine ⟨q,?_,by simp [init,l]⟩
    simp [represents,w,v,swap,Form.args,Val.subst,Args.put,args,l,b]
  have prev : (fun j => row (B.mask i.succ (ofLex t)) (A:=A) (index i j) d) =
      history B (A:=A) i d t := by
    funext j u x y
    exact propext (prior h i (index i j) d u t x y)
  rw [h.recursion,legal h]
  refine and_congr Iff.rfl ?_
  change (B.mask i.succ (ofLex t)).holds (v.put (ofLex t)) (body P i) ↔ _
  rw [body,F.rename_spec]
  refine (correct h (first P) i (ofLex t) (index i) (P i) e).trans ?_
  have c : w.ord 0 = d := (slots (ofLex t) v).1
  have f : tail w = Script.addr (ofLex t) := (slots (ofLex t) v).2
  erw [c,f,prev]

theorem equation (i : Fin r) (d : O) (t : Lex (Keys K O)) (x y : Obj A) :
    row B i d t x y ↔ Monotone (ofLex t) ∧
      (P i).eval SetTree.mem (Ranking.rank h (first P) d)
        (history B i d t) (init x y) (Script.addr (ofLex t)) := by
  constructor
  · rintro ⟨p,q,X,Y,rfl,rfl,a,b,c⟩
    exact (read h i d t a b).mp c
  obtain ⟨p,rfl⟩ := SetTree.points x
  obtain ⟨q,rfl⟩ := SetTree.points y
  obtain ⟨X,a⟩ := Ranking.exists_name (B:=B) p.graph.rel
  obtain ⟨Y,b⟩ := Ranking.exists_name (B:=B) q.graph.rel
  exact fun c => ⟨p,q,X,Y,rfl,rfl,a,b,(read h i d t a b).mpr c⟩

theorem independent (i : Fin r) (d : O) (t : Lex (Keys K O)) {p q : Point A} {X Y : R}
    (a : Ranking.names B p.graph.rel X) (b : Ranking.names B q.graph.rel Y) :
    B.rel i.succ (ofLex t) (args p.root q.root X Y d) ↔ row B i d t (elem p) (elem q) :=
  (read h i d t a b).trans (equation h i d t _ _).symm

#print axioms read
#print axioms equation
#print axioms independent
end R5HighAux
