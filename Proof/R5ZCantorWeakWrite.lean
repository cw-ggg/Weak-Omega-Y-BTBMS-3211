import R5ZCantorWeakRead
/-! Native weak output and exact inversion of the two outer arithmetic programs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (rank generated_rank spec position)
open OmegaY.PTO (rho)
open Roots (raw)
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {a : Pack} {f p c : Word → Word}

def CrownMap (c : Word → Word) : Prop := ∀ ⦃t : Expr⦄, Thin.Shape t → Letter.Relative t →
  c t.val = (OmegaY.Normalization.normal t).val

def one (f c : Word → Word) (a : Pack) := match a.term with
  | atom x => x
  | _ => c (thin f a)

theorem one_ok (hf : StrongMap f) (hc : CrownMap c) (h : Normal Y.score a.term) :
    ∃ y : GeneratedExpr, one f c a = raw y ∧ rho y = ω ^ val Y.score a.term := by
  have aux : ∃ y : GeneratedExpr, c (thin f a) = raw y ∧ rho y = ω ^ val Y.score a.term := by
    obtain ⟨t,v,k,w,r⟩ := write hf h
    exact ⟨⟨_,(spec t).1⟩,(congrArg c w).trans (hc v k),(position _).trans
      (v.power.trans (congrArg (fun j : Ordinal.{0} => ω ^ j) r))⟩
  unfold one
  split
  · next x z =>
      rw [z] at h ⊢
      cases h with
      | leaf fx =>
        obtain ⟨y,e,q⟩ := Y.fixed fx
        exact ⟨y,e.symm,by rw [val_atom,fx,← e,Y.read];rfl⟩
  · exact aux

theorem output (hf : StrongMap f) (hc : CrownMap c) (a : Pack) (h : Normal Y.score a.term) :
    ∃ x : GeneratedExpr, expand f c a = raw x ∧ rho x = val Y.score a.term := by
  have y := sorted_parts h
  rw [← term_parts a,List.pairwise_map] at y
  obtain ⟨m,k⟩ := all_pieces h
  obtain ⟨x,w,_,q⟩ := Roots.write (xs:=pieces a) (one f c) (fun i => val Y.score i.term)
    (fun i u => one_ok hf hc (m i u)) y
  exact ⟨x,w,q.trans k⟩

theorem expand_cnf (hp : Primitive p) (hf : StrongMap f) (hc : CrownMap c) (x : GeneratedExpr) :
    expand f c (cnf p (raw x)) = raw x := by
  obtain ⟨y,e,w⟩ := output hf hc _ (read hp x).1
  exact e.trans (congrArg raw (show y = x from Y.unique (w.trans (read hp x).2)))

theorem cnf_expand (hp : Primitive p) (hf : StrongMap f) (hc : CrownMap c)
    (a : Pack) (h : Normal Y.score a.term) : (cnf p (expand f c a)).term = a.term := by
  obtain ⟨x,e,w⟩ := output hf hc a h
  rw [e]
  exact Normal.unique Y.identify (read hp x).1 h ((read hp x).2.trans w)

theorem expand_iff (hf : StrongMap f) (hc : CrownMap c) (a : Pack)
    (h : Normal Y.score a.term) (x : GeneratedExpr) :
    expand f c a = raw x ↔ val Y.score a.term = rho x := by
  obtain ⟨y,e,w⟩ := output hf hc a h
  rw [e,← w]
  exact ⟨fun l => congrArg (fun i : GeneratedExpr => rho i) (Roots.raw_injective l),
    fun l => congrArg raw (show y = x from Y.unique l)⟩

theorem same_read {q : Word → Word} (hp : Primitive p) (hq : Primitive q) (x : GeneratedExpr) :
    (cnf p (raw x)).term = (cnf q (raw x)).term :=
  Normal.unique Y.identify (read hp x).1 (read hq x).1 ((read hp x).2.trans (read hq x).2.symm)

theorem same_write {g d : Word → Word} (hf : StrongMap f) (hc : CrownMap c)
    (hg : StrongMap g) (hd : CrownMap d) (h : Normal Y.score a.term) :
    expand f c a = expand g d a := by
  obtain ⟨x,e,w⟩ := output hg hd _ h
  exact ((expand_iff hf hc a h x).mpr w.symm).trans e.symm

end R5Z.Cantor.Weak
