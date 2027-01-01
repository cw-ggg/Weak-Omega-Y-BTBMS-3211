import R5ZFeeRelativeInput
/-! 二次提升后可直接读取的头与真正公用私段。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}



open R5ZZoneYRun R5ZRaisedY

def nextHead := [4,10,35,60,62]
def liveHead := [4,10,35,60,61,63]

theorem lifted_value : lifted nextHead [[1,2,4]] = [1,2,4,10,35,60,61,63] := by
  have q : clear (atHead true nextHead) [[1,2,4]] = [.keep 1,.keep 2,.keep 4,.keep 10,.keep 35,.keep 60,.hole 60 [] [1,2,4]] := by rfl
  rw [lifted,q,install];simp only [Bool.false_eq_true, if_false,render,List.flatMap_cons,List.flatMap_nil,emit,List.append_nil]
  obtain ⟨s,a,h,b,_⟩ := Cantor.Small.head 0
  change s.val = [1,2,4] at a
  obtain ⟨_,z,r⟩ := Letter.crown_four h b (by rw [a];rfl)
  have p : CrownThin.primitive [1,2,4] = [1,2,4] := by
    rw [←a];exact CrownThin.primitive_eq (Thin.Head.block (.inr h))
      (((Letter.loop_inverse z).mp ((Letter.direct_strong z).mpr r)).2.2)
  have y := (pack_spec (.inr h.toThin) b).2.1
  rw [a,show R5ZZoneYRun.pack [1,2,4] = [1,2,4] by
    change CrownThin.primitive [1,2,4] = _;exact p] at y
  rw [lowOut,y];rfl

theorem second_case : ¬ Outer.Y.Candidate nextHead.tail ∧
    R5ZTreeY.packets (atHead true nextHead) = [([[4]],[])] ∧
    R5ZRaisedY.prices nextHead = some [[1,2,4]] ∧
    promote nextHead = some (R5ZRaisedY.book nextHead,[liveHead]) ∧
    Outer.Y.Candidate liveHead.tail ∧ treeHead liveHead = liveHead := by
  refine ⟨?_,rfl,?_,?_,?_,rfl⟩
  · simp only [nextHead,List.tail_cons,Outer.Y.Candidate,Outer.Y.good];decide +kernel
  · rfl
  · have k := lifted_value
    simp only [promote,show R5ZRaisedY.prices nextHead = some [[1,2,4]] by rfl,Option.bind_eq_bind, Option.bind_some, k];rfl
  simp only [liveHead,List.tail_cons,Outer.Y.Candidate,Outer.Y.good];decide +kernel

def liveGrid : Grid := fun j => if j < 6 then smaller j else if j < 8 then
  (List.range j).map (fun i => (ground,i)) ++ (if j = 7 then [(single 6 0,6)] else []) else []

theorem live_grid : ∃ t : Expr, t.val = 1 :: 2 :: liveHead ∧ (code t).bit = bit liveGrid ∧
    Local (code t) 2 ∧ ∀ j < 8, records (code t) j = symbol liveGrid j := by
  have v : ∀ j, test liveGrid 8 j := by
    intro j
    by_cases h : j < 8
    · have a : (List.range 8).all (test liveGrid 8) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : liveGrid j = [] := by rw [liveGrid,if_neg (by omega),if_neg h]
    simp [test,domTest,r]
  have a : ∀ j ∈ List.range 8, weightCheck liveGrid smallerWt j = true ∧ (liveGrid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 8, (symbol liveGrid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,inside b l o (by simpa using k) (by decide +kernel),fun j t => record b j (k _ (List.mem_range.mpr t))⟩
  rw [digits b ((code_n _).symm.trans l) (W:=smallerWt) (by simpa using a) rfl]
  decide +kernel

theorem live_charge : RealHead liveHead ∧ ∃ t : Expr, t.val = 1 :: 2 :: liveHead ∧
    Readable (code t) original ∧ (code t) publicRow 2 4 ∧
    Issuer (code t) 4 3 (single 3 1) ∧ ¬ pricePlus (code t) 4 ∧
    Site (code t) 3 5 8 ∧ Marked (code t) 3 5 8 ∧
    unbillAll (quoteBody (code t) (original.fill (code t)) 4) =
      readBundles (code t) (priceStop (code t)) (original.fill (code t)) 4 3 (single 3 1) ∧
    ∀ stop, readBundles (code t) stop (original.fill (code t)) 4 3 (single 3 1) =
      [toLex ([],[[entry 2 ground],[entry 3 (single 3 0)]])] := by
  obtain ⟨t,a,b,l,r⟩ := live_grid
  have shape : RealHead liveHead := ⟨⟨⟨liveHead.tail,rfl,by unfold liveHead;decide⟩,t,a,l⟩,
    liveHead.tail,rfl,by unfold Above liveHead;decide⟩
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
  have old : (code t).BelowCol (4+1) 7 := ⟨ground,by rw [b,bit];decide +kernel⟩
  have rr := k.range (code_order _)
  have nv : (code t).n = 8 := by rw [code_n,len,a];rfl
  have span := ((rr.span _).mp old).2
  have bound := rr.bound
  obtain rfl : v = 8 := by omega
  refine ⟨shape,t,a,internal (by rw [a];rfl) l,(registered s (code_order _) p).mpr q,p,
    fun v => ((price_plus p).mp v).1 h,k.site,marked s (code_order _) c k.site q,
    (charged s (code_order _) c original p h q).1,?_⟩
  have ne : records (code t) 8 ≠ mirror 4 3 (single 3 1) := by
    intro e
    have i := Table.bound (((has (entry 4 ground)).mp (show entry 4 ground ∈ records (code t) 8 by rw [e];exact List.mem_cons_self)).bit)
    omega
  have rh := ((raw_ranges (code_order _) h).unique (.cons rr (.nil ne))).1
  have n : bodyTag (code t) 3 5 8 = none := by
    rw [bodyTag,if_neg];exact fun y => (show ¬(code t) secondRow 2 6 by rw [b,bit];decide +kernel) y.2
  intro stop
  rw [readBundles,rh,List.map_cons,List.map_nil,readBundle]
  simp only [body_start p h rr,if_pos (by decide : 4+2 < 8)]
  change [hasBody _ (bodyTag (code t) 3 5 8)] = _
  rw [n]
  change [toLex ([], (original.fill (code t) 3 5 8 6).tail)] = _
  have rel0 : rel (code t) 3 8 6 = none := n
  rw [Atlas.fill,fill];simp only [rel0]
  change [toLex ([], weak (code t) 5 6 8)] = _
  rw [weak,rows_cons (by decide),rows_cons (by decide),r _ (by decide),r _ (by decide)]
  rfl
theorem next_back : RealHead nextHead ∧ Letter.Admissible [liveHead] ∧
    demote (R5ZRaisedY.book nextHead) [liveHead] = some nextHead := by
  have h : Letter.Admissible [nextHead] :=
    (bare inner_case.1 (by unfold Above;decide) rfl).2.1.resolve_left (by intro e;contradiction)
  obtain ⟨s,⟨k,m⟩,_⟩ := Letter.entry_image.mp h
  have l : RealHead nextHead := (from_entry k m List.mem_cons_self).1
  obtain ⟨ys,t,v,xs,a⟩ := stage l
  obtain rfl := Option.some.inj (a.price.symm.trans second_case.2.2.1)
  have e : t = [10,35,60,61,63] := List.append_cancel_left (as:=R5ZRaisedY.anchor)
    (a.body.symm.trans lifted_value)
  subst t
  obtain ⟨rfl,rfl⟩ := a.no_seven (by unfold Above;decide)
  have f := a.result (ds:=[]) .nil trivial .nil (fun _ => live_charge.1.1) (by simp)
  exact ⟨l,f.2.1.resolve_left (by intro e;contradiction),f.2.2.1⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
