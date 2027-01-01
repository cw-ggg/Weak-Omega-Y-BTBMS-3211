import R5ZCantorWeakWrite
import R5ZLetterLeaf

/-! 在原生标准代表上切出第一枚 2 以前的部分。比较步骤不参与算法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale R5Series Ordinal
open OmegaY.Expansion Dynamics
open Thin (Shape Block expo)
open Letter (Relative Roof NoTwo)
open scoped Ordinal
variable {s t p q u v : Expr} {a : List ℕ} {i : ℕ}

def front (w : List ℕ) := w.takeWhile (· != 2)

noncomputable def cost (p : Expr) : Ordinal.{0} := if len p = 1 then 0 else rank p

structure Parts (s p u : Expr) : Prop where
  initial : p.val = front (normal s).val
  roof : Roof p
  generated : Generated p
  shape : Shape u
  valid : Relative u
  word : (normal s).val = p.val ++ u.val.tail
  sum : expo s = cost p + expo u

theorem parts (h : Shape s) : ∃ p u, Parts s p u := by
  let x : GeneratedExpr := ⟨normal s,(spec s).1⟩
  have e : OmegaY.PTO.rho x = ω ^ expo s :=
    (generated_rank x).symm.trans ((spec s).2.1.trans h.power)
  have z : R5Global.Atom (Roots.raw x) := (R5Global.atom_iff x).mpr (by
    rw [e];exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩)
  obtain ⟨b,u,f,g,k,l,m,n⟩ := Roots.split z
  have r : Roof b.val := by
    rcases k with k|k
    · exact ⟨[],k,by simp⟩
    apply Letter.roof_of (Nat.zero_lt_of_lt k.wide) k.single.2
    obtain ⟨_,_,r,_,_,y,_⟩ := Thin.at_digit 2 (Roots.raw x)
    change 2 ∉ Roots.raw b
    rwa [f,← r]
  refine ⟨_,_,f,r,b.property,l,m,?_,(isNormal_opow one_lt_omega0).strictMono.injective (e.symm.trans n)⟩
  change Roots.raw x = Roots.raw b ++ _
  rw [f,g,List.tail_cons,List.takeWhile_append_dropWhile]

theorem Parts.le (h : Parts s p u) : p.val ≤ (normal s).val :=
  by
    rw [h.word,← not_lt]
    intro l
    exact List.not_lt_nil u.val.tail ((Thin.lex_left p.val u.val.tail []).mp (by rw [List.append_nil];exact l))

theorem Parts.below (h : Parts s p u) (k : Roof q) (l : p.val < q.val) :
    (normal s).val < q.val := by
  obtain ⟨_,e,_⟩ := h.roof
  obtain ⟨_,f,g⟩ := k
  rw [e,f] at l
  rw [h.word,e,f,List.cons_append]
  exact List.Lex.cons (Thin.bounded_append (d:=[]) (List.lex_cons_iff.mp l) g
    (Thin.shape_cases h.shape) |>.trans_le (by rw [List.append_nil]))

theorem small_extension (h : Letter.Thin s) (z : Letter.Strong v) (l : s.val < v.val)
    (b : i < 4) (w : t.val = s.val ++ i :: a) : t.val < v.val := by
  rw [w]
  rcases Letter.first_change l with ⟨j,c,f⟩|⟨d,j,k,c,r,e,f,m⟩
  · have y : len s < len v := by unfold len;rw [f];simp
    have u := z.high (Thin.thin_length h) y
    have d := congrArg (List.drop (len s)) f
    rw [List.drop_eq_getElem_cons y] at d
    conv at d => rhs;unfold len;rw [List.drop_left]
    rw [f,Thin.lex_left]
    exact List.Lex.rel (b.trans_le (u.trans_eq (List.cons.inj d).1))
  rw [e,f,List.append_assoc,Thin.lex_left];exact List.Lex.rel m

/-- 新接 2 或 3 时，没有无 2 的标准单根落在两个代表之间。 -/
theorem stable (h : Letter.Thin s) (k : Relative s) (z : Letter.Thin t) (m : Relative t)
    (b : i < 4) (w : t.val = s.val ++ i :: a) (f : Parts s p u) (g : Parts t q v) : p = q := by
  have l : s.val < t.val := Letter.prefix_strict ⟨_,w.symm⟩ (by rw [w];simp)
  have r : (normal s).val < (normal t).val := (Letter.normal_order h k z m).mpr l
  rcases lt_trichotomy p.val q.val with y|y|y
  · have nt : NoTwo q := g.roof.cases.resolve_left (f.roof.not_one y)
    obtain ⟨j,d,_⟩ := Letter.open_exists nt
    obtain ⟨a',c,e⟩ := (Letter.open_iff nt g.generated).mp d
    have o : s.val < j.val := (Letter.normal_order h k a'.toThin c).mp (by rw [e];exact f.below g.roof y)
    have u' := (Letter.normal_order z m a'.toThin c).mpr (small_extension h a' o b w)
    rw [e] at u';exact (g.le.not_gt u').elim
  · exact Subtype.ext y
  exact ((f.le.trans_lt r).asymm (g.below f.roof y)).elim

end R5Z.CrownThin
