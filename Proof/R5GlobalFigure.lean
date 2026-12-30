import R5GlobalRoom

/-! 全体公开双头路径和种子都有两侧余位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5Series.Figure (Shape Reach raw Good width cut Public)
open R5PointAnchor (code)
noncomputable section
variable {K i : ℕ} {s y : GeneratedExpr} {b t : Cut}

theorem linked (h : Shape K (board y) (code t).columns) : Linked (board y) 0 (board y).n := by
  intro i l w
  rcases lt_or_ge i 2 with o|o
  · obtain rfl : i=1 := by omega
    have e : (board y).take 2 = base (K+2) := by
      rw [← take_take _ (by decide : 2 ≤ 5),h.beginY,begin2 (by omega : 1 ≤ K+2)]
    have v := (base_peak (K+2)).bit
    rw [← e] at v
    exact (take_bit.mp (lower v (Loc.head _ _ _) (minG v))).2
  exact (h.attached (Nat.zero_le 0) (by decide) o w).mpr ⟨rfl,rfl⟩

theorem chain (h : Shape K (board y) (code t).columns) (a : Public i)
    (w : i < (code t).columns.length) : Chain (code t).columns i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases a with rfl|l
    · exact .zero
    obtain ⟨r,m,p,q,_,e⟩ := h.atCol l w
    have z := lt p.low
    exact .more e (ih r (by omega) q (by omega))

theorem room (h : Reach K (raw s b)) : Room s b := by
  obtain ⟨q,r,e⟩ := h.normal (width (raw s b)+1) (Nat.le_succ _)
  obtain ⟨u,w,_,_⟩ := r.valid
  obtain ⟨y,t,rfl,v⟩ := u.good
  let n := (code b).columns.length
  have n3 : 3 ≤ n := h.good.wide
  change (code t).columns.length = n+1 at w
  have l : (board s).n = n+2 := (code_n s.val).trans h.good.len
  have pre : (board y).take (board s).n = board s := by
    rw [l,board,board,← code_take]
    exact congrArg OmegaY.Normalization.Scale.code (Subtype.ext (congrArg Prod.fst e))
  have q1 := Figure.cols_cut (raw y t) n
  rw [show cut (raw y t) n = raw s b from e] at q1
  change (code b).columns = (code t).columns.take n at q1
  have u0 := h.good.rank
  obtain ⟨s',b',hs,hb,m⟩ := u0
  have es : s' = s := Subtype.ext (Subtype.ext hs)
  have eb : b' = b := Subtype.ext (Subtype.ext hb)
  subst s' b'
  refine ⟨m,from_longer (by rw [v.len,w,l];omega) pre (linked v) (by omega),?_⟩
  obtain ⟨j,k,p,a,_,b0⟩ := v.atCol (j:=n) (by omega) (by omega)
  have j0 := lt p.low
  have d : (code t).columns = (code b).columns ++ [Grid.dbl j k] := by
    rw [List.getElem?_eq_getElem (by omega)] at b0
    rw [q1]
    rw [← Option.some.inj b0,← List.take_succ_eq_append_getElem,← w,List.take_length]
  have z : Shape K ((board y).take (n+2)) (code b).columns := by
    rw [q1];exact v.take n3
  have vs : Shape K (board s) (code b).columns := by rw [← pre,l];exact z
  obtain ⟨_,tr,_⟩ := vs.trace
  obtain ⟨_,cs,eq,_⟩ := tr.safe
  exact chain_start d (chain vs a (by change j<n;omega)) ⟨cs,eq⟩

theorem seed_room (K : ℕ) : Room (OmegaY.PTO.root (K+2)) (R5TriProbe.node (K+1)) := by
  refine ⟨(base_eq K).symm,⟨Single.W K,?_⟩,⟨Single.B _,⟨_,Single.N_code _⟩,Single.B_code _⟩⟩
  exact ⟨by rw [show (board (OmegaY.PTO.root (K+2))).n = 2 from base_size _];exact Single.W_head K,
    by rw [show (board (OmegaY.PTO.root (K+2))).n = 2 from base_size _];exact Single.W_size K,
    by rw [show (board (OmegaY.PTO.root (K+2))).n = 2 from base_size _];exact Single.W_peak K⟩

end
end R5Global
