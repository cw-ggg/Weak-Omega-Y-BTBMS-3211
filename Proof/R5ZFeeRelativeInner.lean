import R5ZFeeRelativeReject
/-! 第 4 列偶标内头。移去其上方两列，直接对实格重号，并验恢复的数字与许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

def project (i : ℕ) := if i < 4 then i else i-2

def smaller : Grid := fun i => if i ≤ 2 then table true i else
  if i < 7 then (((table true (i+2)).filter fun z => decide (4 ≤ z.2)).map
    fun z => (z.1.map project,project z.2)) ++ base else []

def smallerWt (z : Cell) := if z.1 = ground then [1,1,2,6,25,25][z.2]?.getD 1
  else if z.1 = secondRow then [1,1,1,4][z.2]?.getD 1
  else if z.2 = 3 then
    if z.1 < single 2 1 then 3 else if z.1 < single 2 2 then 2 else 1
  else 1

theorem inner_grid : ∃ t : Expr, t.val = [1,2,4,10,35,60,63] ∧ (code t).bit = bit smaller ∧
    Local (code t) 2 ∧ ∀ j < 7, records (code t) j = symbol smaller j := by
  have v : ∀ j, test smaller 7 j := by
    intro j
    by_cases h : j < 7
    · have a : (List.range 7).all (test smaller 7) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : smaller j = [] := by rw [smaller,if_neg (by omega),if_neg h]
    simp [test,domTest,r]
  have a : ∀ j ∈ List.range 7, weightCheck smaller smallerWt j = true ∧ (smaller j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 7, (symbol smaller j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,inside b l o (by simpa using k) (by decide +kernel),fun j t => record b j (k _ (List.mem_range.mpr t))⟩
  rw [digits b ((code_n _).symm.trans l) (W:=smallerWt) (by simpa using a) rfl]
  decide +kernel

theorem reindex {s t : Expr} (a : s.val = full true) (u : t.val = [1,2,4,10,35,60,63])
    (l : 5 ≤ j) (e : j < 9) : (code t) h i (j-2) ↔
    (h,i) ∈ base ∨ ∃ g k, (code s) g k j ∧ 4 ≤ k ∧ g.map project = h ∧ project k = i := by
  obtain ⟨s',b,c,_⟩ := actual_grid true
  obtain ⟨t',w,v,_⟩ := inner_grid
  obtain rfl := Subtype.ext (a.trans b.symm)
  obtain rfl := Subtype.ext (u.trans w.symm)
  rw [v,c];unfold bit
  rw [smaller,if_neg (by omega),if_pos (by omega),Nat.sub_add_cancel (by omega)]
  simp only [List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.exists,Prod.mk.injEq]
  rw [or_comm];simp only [and_assoc]

theorem single_issuer (a : records A j = [entry i h]) (b : 0 < h.deg) : Issuer A j i h := by
  have p : RecAt (col A j) h i := (has (entry i h)).mp (by rw [a];simp)
  refine ⟨Active.direct_record a,⟨⟨p.bit,fun ⦃_⦄ w => le_of_not_gt fun e => (p.later e w).ne rfl⟩,?_⟩,b⟩
  intro k g w
  obtain ⟨t,u,_,y⟩ := cell_above w
  rw [a] at u
  obtain rfl := List.mem_singleton.mp u;exact y

theorem outer_charge {s : Expr} (a : s.val = full true) :
    Issuer (code s) 3 2 (single 2 3) ∧ pricePlus (code s) 3 ∧
    ∀ K : ℕ → Packet Word Word Word,
      (priceSheet (code s) K).old (code s) 3 publicRow = OY.Projection.lowFee 2 (Pieces.high 2) := by
  obtain ⟨s',b,c,_,r⟩ := actual_grid true
  obtain rfl := Subtype.ext (a.trans b.symm)
  have t : records (code s) 3 = [entry 2 (single 2 3)] := by rw [r _ (by decide)];decide +kernel
  have p := single_issuer t (by decide)
  have y : pricePlus (code s) 3 := price_child _ (by rw [c,bit];decide +kernel) p (by rw [c,bit];decide +kernel)
  have m : main (code s) 3 publicRow = some (single 2 3) :=
    main_some.mpr ⟨⟨p.last.paid,p.positive,rfl⟩,fun _ z => p.last.high z.1.1⟩
  have v : cover (code s) publicRow.q 3 = some 3 := cover_some.mpr ⟨p.direct,.inl rfl⟩
  refine ⟨p,y,fun K => ?_⟩
  rw [Sheet.old,v];simp only [Sheet.issue,m];split
  · rfl
  next v => exact (v (.inr y)).elim

theorem inner_charge {t : Expr} (a : t.val = [1,2,4,10,35,60,63]) :
    Local (code t) 2 ∧ publicAt (code t) 3 ∧ (code t) publicRow 2 4 ∧
    Issuer (code t) 4 3 (single 3 1) ∧ ¬ pricePlus (code t) 4 ∧
    (∃ v, Site (code t) 3 5 v ∧ 6 < v ∧ Marked (code t) 3 5 v) ∧
    unbillAll (quoteBody (code t) (original.fill (code t)) 4) =
      readBundles (code t) (priceStop (code t)) (original.fill (code t)) 4 3 (single 3 1) := by
  obtain ⟨t',e,b,l,r⟩ := inner_grid
  obtain rfl := Subtype.ext (a.trans e.symm)
  have s := relative (s:=t) (by rw [a];rfl)
  have p : Issuer (code t) 4 3 (single 3 1) := single_issuer
    (by rw [r _ (by decide)];decide +kernel) (by decide)
  have m : records (code t) (4+1) = mirror 4 3 (single 3 1) := by
    rw [r _ (by decide)];decide +kernel
  have h : after (code t) 4 < limit 4 3 (single 3 1) := by
    apply (test_two (by rw [code_n,len,a];decide) _ _).mpr
    exact .inr ⟨m,by rw [r _ (by decide)];decide +kernel⟩
  have q : publicAt (code t) 3 := .inr (by rw [b,bit];decide +kernel)
  have c := returns s (code_order _) l
  obtain ⟨v,k⟩ := Active.mirror_site (code_order _) p h m
  have old : (code t).BelowCol (4+1) 6 := ⟨ground,by rw [b,bit];decide +kernel⟩
  exact ⟨l,q,(registered s (code_order _) p).mpr q,p,fun v => ((price_plus p).mp v).1 h,
    ⟨v,k.site,(((k.range (code_order _)).span _).mp old).2,marked s (code_order _) c k.site q⟩,
    (charged s (code_order _) c original p h q).1⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
