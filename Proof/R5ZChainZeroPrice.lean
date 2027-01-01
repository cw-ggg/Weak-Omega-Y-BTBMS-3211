import R5ZChainZeroDonor

/-! 从带左前缀的空叶抹去附高，保留首头，将第二头真正改写到预留的 κ。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal Payment
noncomputable section
variable {g j : ℕ} {z y x t : Cut} {b : Expr} {cs : List Column}

def single (b : Expr) (g : ℕ) := Column.nil.snoc b.columns.length (Cap.price b.columns.length g)

def shell (b : Expr) (g : ℕ) (x : Cut) :=
    (single b g).snoc b.columns.length (Height.J (b.columns.length+1) x)

def armed (b : Expr) (g : ℕ) (x : Cut) := b.snoc ((shell b g x).snoc b.columns.length .nil)

theorem reset (d : Payment.Ready z b g y) (h : g < b.columns.length) (a : Guard b g) :
    ∃ t, code t = Height.zero b (single b g) b.columns.length ∧ R t < R z := by
  obtain ⟨c,e,r⟩ := d
  let u := b.columns.length
  let f : R4Lower.Frame := ⟨b,single b g,u⟩
  have q : (Cap.pair u g).entries <+: c.entries :=
    (List.prefix_append _ _).trans (show (Cap.pair u g).entries ++ [(u,Height.J (u+1) y)] <+: _ from r)
  have l := R5PointAnchor.gen z;rw [e] at l
  have p : R4Prefix.Path (b.snoc (Cap.pair u g)) (code z) := by
    rw [e];exact R4Prefix.heads l (by simp [Cap.pair]) q
  have k := guard_down (f:=f) (u:=u) (j:=0) (z:=g) (R5PointAnchor.gen z) rfl a
    (R4Lower.Shell.one _) p h le_rfl
  obtain ⟨t,i,m⟩ := R5PointAnchor.of_path k
  refine ⟨t,i,m.lt_of_ne ?_⟩
  intro b'
  have w : code z = Height.zero b (single b g) b.columns.length := by rw [← Height.ordinal_eq b'];exact i
  rw [e,Height.zero] at w
  have v := (Expr.snoc.inj w).2
  have a' := r.length_le
  simp [v,chunk,Cap.pair,single,Column.entries] at a'

theorem lower (q : (code x).columns <+: (code y).columns) : R x ≤ R y := by
  obtain ⟨t,l,k⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen y) q)
  rwa [R5PointAnchor.code_inj l] at k

theorem prepare (d : Payment.Ready z b g y) (h : g < b.columns.length) (a : Guard b g)
    (e : b.columns = .nil :: cs) (r : Column.nil ∉ cs) (p : (Cap.prefixB j).columns <+: b.columns)
    (m : R x < R (child C j)) : ∃ t, code t = armed b g x ∧ R t < R z := by
  obtain ⟨u,f,l⟩ := reset d h a
  have q : R (child C j) ≤ R (child u 0) := by
    apply lower;rw [Height.code_at e f,Expr.columns];exact p.trans (List.prefix_append _ _)
  obtain ⟨w,v,k⟩ := Height.reset e r f (m.trans_le q) 1
  change code w = b.snoc ((shell b g x).snoc b.columns.length (Height.J (b.columns.length+1) x)) at v
  have i := R5PointAnchor.gen w;rw [v] at i
  have path : R4Prefix.Path (armed b g x) (code w) := by
    rw [v];exact R4Prefix.head_bare i (List.prefix_refl _)
  obtain ⟨t,u',o⟩ := R5PointAnchor.of_path path
  exact ⟨_,u',o.trans_lt (k.trans l)⟩
end
end R5ZChain.HZY.Zero
