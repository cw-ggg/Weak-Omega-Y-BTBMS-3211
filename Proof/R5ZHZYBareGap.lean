import R5ZHZYBareRows
/-! 139 的每个真实孩子严格低于普通侧同宽数组的第二支。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZHZYBare
open R5PointAnchor (code child)
open R5TriProbe (R)
open R5ZFullPairRank.Copy (t size)
open R5ZFullPairRank (y)
open R5WReselectReview (Cut)
open OneY OneY.Numeric OneY.Normalization
open R5ZHZYMountain
noncomputable section

theorem paid (n : ℕ) : R5ZHZYCut.Via (code (A (n+1))) (n+1) (padRow n)
    (R5ZHZYCut.price (padRow n)) n :=
  ⟨n,Nat.lt_succ_self n,⟨0,by simp [padRow],rfl,le_rfl⟩,.refl⟩

theorem cover_step (n k : ℕ) : Cover 1 (expand (t false n) k) (child (Q n) k) := by
  have pre : (code (A n)).columns <+: (code (A (n+1))).columns := by
    rw [code_succ,TBMS.Native.Expr.columns];exact List.prefix_append ..
  obtain ⟨F,s,st,sp⟩ := R5ZHZYCut.spliceRun (shape (n+1)) pre (len n) (Nat.lt_succ_self n) (pad_read n) k
  rw [←middle_code,←codeQ] at st
  obtain ⟨_,j,hj⟩ := st
  have step := R5PointAnchor.next_code (x:=Q n) hj
  have l := bridge_size n j
  rw [step,sp.len,Nat.add_sub_cancel_left,Nat.mul_one] at l
  have eq : j = k := by omega
  subst j
  have b := bad n
  have last_eq : last (t false n) = n+1 := by rw [last,length,size];omega
  refine ⟨Nat.succ_pos _,?_,?_,?_⟩
  · rw [step];exact R5ZHZYCut.rows_iff.mpr (sp.shape (shape (n+1)))
  · rw [step,sp.len,b.width]
    change _ = last (t false n) + k * (last (t false n) - n)
    rw [last_eq]
  intro i r j p hj new
  obtain ⟨v,a,u,q,src,old,keep,mj,mp,limit⟩ := trace b hj new
  have length_eq : length (t false n) = n+2 := size _ _
  change (1 ≤ i → u = r) at keep
  have vl : v < length (t false n) := by rcases src with t|t <;> omega
  obtain ⟨lev,pd⟩ := (bare_grid n).pay vl old
  refine ⟨lev,?_⟩
  have image : Path F (rename (last (t false n)) n a (need (t false n) 1 i u v)) j p := by
    rw [mj,mp,last_eq]
    rw [last_eq] at src
    rcases src with ⟨vx,ak⟩|⟨rfl,ak,lo⟩
    · exact R5ZHZYCut.route_iff.mpr (sp.copy (paid n) a ak v vx _ _ (R5ZHZYCut.route_iff.mp pd))
    change i < 1 ∨ i = 1 ∧ u < 0 at lo
    obtain rfl : i = 0 := by omega
    have eq : q = n := Option.some.inj (old.symm.trans
      (R5ZFullPairRank.Copy.parent (p:=false) (i:=0) (by decide) vl
        (by have h := (graph _ 0).parent_source old
            have a : (graph (t false n) 0).height (n+1) = n+1 :=
              R5ZFullPairRank.Copy.ht (p:=false) (i:=0) (by decide) vl
            omega)))
    subst q
    have lower : need (t false n) 1 0 u (n+1) ≤ R5ZHZYCut.price (padRow n) :=
      key_le (m:=1) (i:=0) (u:=0) (root_le old) (by omega) (by omega)
    exact R5ZHZYCut.route_iff.mpr (sp.via ak (sp.copy (paid n) a ak.le)
      (R5ZHZYCut.via_weaken (paid n) lower))
  rw [step]
  unfold need at image
  rw [key_shift] at image
  exact weaken image (key_le limit (fun _ => keep (by omega)) lev)

open OmegaY.PTO (rho)

theorem calibrated (n : ℕ) : rank (t false n) = rho (y false n) := by
  have e : OmegaY.Normalization.Bridge.read (y false n).val = t false n :=
    ZeroY.Expr.ext ((R5ZFullPairRank.Copy.weak false n).trans (R5ZFullPairRank.Copy.numbers false n).symm)
  rw [←e]
  exact (OmegaY.Normalization.Bridge.low_rank _
    ((OmegaY.Expansion.Dynamics.Path.single _ n).key_dimension (R5ZFullPairRank.low false))).trans
      (OmegaY.Normalization.generated_rank (y false n))

theorem squeeze (n : ℕ) : rho (y false n) ≤ R (Q n) := by
  rw [←calibrated]
  apply rank_le_of_children
  intro v e
  obtain ⟨_,k,rfl⟩ := step_iff_nonempty.mp e
  have liveQ : R5PointAnchor.Live (code (Q n)) := ⟨_,_,_,_,(codeQ n).trans (middle_code n)⟩
  exact ((cover_step n k).bound Joint.local_cut).trans_lt (R5PointAnchor.smaller liveQ.ne _)

theorem gap (n : ℕ) : rho (y false n) < R (child (A (n+1)) 2) ∧
    R (child (A (n+1)) 2) < R (A (n+1)) :=
  ⟨(squeeze n).trans_lt (middle_lt n),R5PointAnchor.smaller (live n).ne _⟩

theorem necessary {n j : ℕ} (h : R (A (n+1)) ≤ rho (y false j)) : n < j := by
  have l := ((gap n).1.trans (gap n).2).trans_le h
  exact (R5ZFullPairRank.steps false).1.lt_iff_lt.mp l

theorem no_diagonal (n : ℕ) : ¬ R5Translator.EqualRank (R5ZFullPairRank.Copy.series false n)
    (R5ZFullPairRank.array 0 0 (n+1)) := by
  rw [R5ZFullPairRank.eq_iff (R5ZFullPairRank.Copy.weak false n) (rawA (n+1))]
  exact ((gap n).1.trans (gap n).2).ne
end
end R5ZHZYBare
