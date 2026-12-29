import R5HighLowDynamics
import R5TriProbeRank

/-! 在每个待比较的子项自身的严格前段上应用原生 Labeling。 -/
set_option autoImplicit false
namespace R5HighLow
open OmegaY Canonical Geometry Frame Expansion PTO WeakE
open R5WReselectReview R5WEqualityWindow R4Validity
open TBMS.Native TBMSY.BTBMS.NER
variable {D n : ℕ} {X : Segment}

theorem seed_diagram (D n : ℕ) :
    Dynamics.KeyDimension (child (root (D+2)) n).val (D+1) ∧
    (Dynamics.diagram (child (root (D+2)) n).val).size = n+1 := by
  have run : expandDiagram [1,D+1+3] n = .ok (Dynamics.diagram (child (root (D+2)) n).val) :=
    Dynamics.next_diagram_run (root (D+2)).val n
  refine ⟨(seed_support (D+1) n run).1,?_⟩
  have last : 1 < D+1+3 := by omega
  obtain ⟨p⟩ := preparation_total [] _ (by simp) last
  rw [Except.ok.inj (run.symm.trans (p.expandDiagram_eq_spliceMountain_all last n)),
    p.spliceMountain_size]
  have r : p.root.column < 1 := p.root_before_last
  change 1+n*(1-p.root.column) = n+1
  rw [show p.root.column = 0 by omega,Nat.sub_zero,Nat.mul_one,Nat.add_comm]

theorem chain_of_adjacent (heads : ∀ i : ℕ, i < n →
    Cover.Head X (i+1) i (List.replicate n (Cover.star D)))
    {q : Price D} {p x : ℕ} (l : p < x) (h : x ≤ n) (bd : Bound q p) : Chain X q x p := by
  have le : cost q ≤ List.replicate n (Cover.star D) := by
    refine (top_bound _).trans ?_
    have hn : q.1+1 ≤ n := (bd.1.trans_lt l).trans_le h
    conv => rhs; rw [← Nat.add_sub_of_le hn,List.replicate_add]
    have b : ([] : List Cover.Letter) ≤ List.replicate (n-(q.1+1)) (Cover.star D) := by
      cases List.replicate (n-(q.1+1)) (Cover.star D) with
      | nil => exact le_rfl
      | cons => exact (List.nil_lt_cons _ _).le
    simpa only [List.append_nil] using prepend_le (List.replicate (q.1+1) (Cover.star D)) b
  induction x with
  | zero => omega
  | succ i ih =>
    obtain ⟨a,c,s,w,z,e,d,v,f,u⟩ := heads i h
    have step : Toll X (i+1) i q := ⟨a,c,s,w,z,e,d,v,f,le.trans u⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact .one step
    · exact .cons step (ih lt (by omega))

theorem initial_cover (sh : Cover.Shape X) (w : X.val.columns.length = n+1)
    (heads : ∀ i : ℕ, i < n → Cover.Head X (i+1) i (List.replicate n (Cover.star D))) :
    Models D (child (root (D+2)) n) X := by
  obtain ⟨dim,size⟩ := seed_diagram D n
  refine ⟨dim,sh,w.trans size.symm,?_⟩
  intro h e
  have l : e.lower.1.val < (Dynamics.diagram (child (root (D+2)) n).val).size := e.lower.1.isLt
  rw [size] at l
  exact chain_of_adjacent heads (rawParent_column_lt h e.parent_eq) (Nat.le_of_lt_succ l)
    (bounded (Dynamics.diagram_normal _) dim e)

def labeling (D : ℕ) (z : Cut) : Labeling (pred z.val) where
  label s x := ∃ X : Segment, read X = x.val ∧ Models D s X
  lower := by
    rintro s x ⟨X,hx,a⟩ ne i
    obtain ⟨Y,t,l⟩ := respond a ne i
    have lt : BTBMS.Std.lt (read Y) x.val := hx ▸ (read_lt_iff Y X).mpr l
    exact ⟨⟨read Y,lt_trans lt x.property⟩,⟨Y,rfl,t⟩,lt⟩

theorem path_lt {x y : Expr} (h : Relation.TransGen Raw.Step x y) (g : Raw.Generated y) :
    ExprLt x y := by
  induction h with
  | single h =>
    obtain ⟨ne,n,e⟩ := h
    exact fs_lt g ne e
  | tail _ h ih =>
    obtain ⟨i,hi⟩ := g
    have l := ih ⟨i,hi.head h⟩
    obtain ⟨ne,n,e⟩ := h
    exact _root_.trans l (fs_lt ⟨i,hi⟩ ne e)

theorem rank_of_cover {z : Cut} {s : Dynamics.GeneratedExpr} (a : Models D s X)
    (path : Relation.TransGen Raw.Step X.val (enc z.val.val)) : rho s < R5TriProbe.R z := by
  have lt : BTBMS.Std.lt (read X) z.val := by
    apply (lt_iff _ _).mp
    rw [read_eq]
    exact path_lt path (generated_of_std z.val.property)
  letI := R5TriProbe.order z
  let y : {u // BTBMS.Std.lt u z.val} := ⟨read X,lt⟩
  exact ((labeling D z).bound (s:=s) (x:=y) ⟨X,rfl,a⟩).trans_lt (Ordinal.typein_lt_type _ y)
end R5HighLow
