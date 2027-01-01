import R5ZFeeTreeExpanded
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
variable {w a b : Expr} {d n : ℕ}

def Prior (A B : Table) (q d : ℕ) := ∀ ⦃f m h⦄, Issuer A f m h → after A f < limit f m h →
    f ≤ q → publicAt A m → A secondRow m q →
    readBundles B (priceStop B) ((right q d).fill B) f m h =
      readBundles A (priceStop A) ((left q d).fill A) f m h

theorem prior (head : w.val.take 3 = [1,2,4]) (F : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) : Prior (code a) (code b) q d := by
  have W := t.window
  have x := W.last.earlier
  have C : Signal (code w) q := fun ⦃_ _⦄ z l => signal_at F top.bit z (l.trans x.le)
  have e := t.same.restrict x
  have e' := e.trans (W.same.restrict x)
  have r : Entry (code w) q := ⟨relative head,code_order _,_,(F.next (code_order _) top.bit).1,first_lt.trans fee⟩
  obtain ⟨_,z,y⟩ := W.raised
  have s : Entry (code a) q := ⟨t.start,code_order _,_,at_next (code_order _) z.bit,first_lt.trans (fee.trans y)⟩
  have u : Entry (code b) q := ⟨t.finish,W.ord,_,at_next W.ord W.top.bit,first_lt.trans fee⟩
  intro f m h p v l a0 b0
  have i := issuer_before e.symm (Nat.lt_succ_of_le l) p
  have z0 : publicAt (code w) m := a0.imp_right ((e (by have := p.direct.1.left;omega : m < q+1)).mpr)
  have k := (e (Nat.lt_succ_self _)).mpr b0
  have v0 := (test r s e l m h).1.mp v
  have names : SameNames (left q d) (right q d) q := by
    intro k y;rw [left,right];simp only [if_pos (y.trans x)]
  exact (shared r u e' C i v0 l z0 k names).trans (shared r s e C i v0 l z0 k
    (show SameNames (left q d) (left q d) q from fun _ _ => rfl)).symm

theorem inner_place (s : Anchors A) (o : A.Ordered) (k : Local A q) (l : q < f)
    (a : Forest.Copy A f m h u v) : Place A m u v := by
  apply Forest.place s o a.source a.strict (a.range o)
  exact fun _ _ _ _ => k (by omega)

local notation "μ" => push q d

def Later (A B : Table) (q d : ℕ) := ∀ ⦃f m h⦄, Issuer A f m h → q < f → after A f < limit f m h →
    publicAt A m → absoluteQuote B (quoteBody B ((right q d).fill B)) (f+d) (push q d m) =
      PacketMap.packet q d (absoluteQuote A (quoteBody A ((left q d).fill A)) f m)

theorem later (fee : secondRow < g) (t : ActualTrial w a b q d j g n) : Later (code a) (code b) q d := by
  have W := t.window
  have o := code_order a
  obtain ⟨e,p⟩ := t.finish.at_public W.ord W.top.bit fee
  have a0 := t.width
  have b0 := t.width'
  intro f m h y l k z
  have f0 : f ≤ q+d := by have := Table.bound y.last.paid.1;omega
  have r := y.direct.2 ((below_shift W.slide l (Nat.lt_succ_of_le f0)).mp (W.site l f0))
  have y' : Issuer (code b) (f+d) (μ m) (h.map μ) := principal_iff.mp (by
    rw [principal_copy W a0 b0 l f0,principal_iff.mpr y];rfl)
  have k' := (test_copy W a0 b0 (by omega) l.le m h).mpr k
  have eq := (raw_shift W a0 b0 o (by omega) l.le k).1
  rw [quoteBody,quoteBody,absolute_bodies y',absolute_bodies y,← packet_rank,← bill_rank]
  congr 1
  rw [openedBodies,openedBodies,readBundles,readBundles,eq]
  simp only [List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ i
  have U : Forest.Copy (code a) f m h u v := ⟨y,k,i⟩
  have V : Forest.Copy (code b) (f+d) (μ m) (h.map μ) (u+d) (v+d) := ⟨y',k',by rw [eq];exact List.mem_map_of_mem i⟩
  have pa := inner_place t.start o t.left l U
  have pb := inner_place t.finish W.ord t.right (by omega) V
  have mark : Marked (code a) m u v := ⟨pa,fun ⦃_⦄ d l => pa.mark l d t.start o z⟩
  have carry : Carries (code a) ((left q d).parts (code a)) ((right q d).parts (code b)) m u v d := by
    intro x dx xv
    have r0 := l.trans (U.first o)
    cases a1 : absName (code a) m v x with
    | none =>
      have thin := mark.thin o dx xv a1
      change Forest.weak (code b) (u+d) (x+d) (v+d) = Forest.weak (code a) u x v
      rw [Forest.weak,moved_rows W a0 b0 (r0.trans dx.1.left),← thin.thick t.start o p r0.le,normal_move]
    | some n =>
      obtain ⟨j,l0,b1⟩ := find_root o pa.block dx.1.left xv
      have h0 := (mark.stem dx b1 l0 a1).rewrite W a0 b0 r0.le p
      exact ⟨congrArg (fun t => (ofLex t).1) h0,congrArg (fun t => (ofLex t).2) h0⟩
  simp only [Function.comp_apply,moveRange,Atlas.fill,read_scan pa,read_scan pb]
  have h0 := scan_late W a0 t.start o p e t.here pa r (Nat.lt_succ_self _) carry
  rw [Nat.add_right_comm u 1 d] at h0
  exact h0

def Positions (A B : Table) (q d : ℕ) :=
  publicSites (fees (right q d) B) B (q+d) (priceStop B) =
    (publicSites (fees (left q d) A) A q (priceStop A)).map (· + d)

theorem positions (fee : secondRow < g) (t : ActualTrial w a b q d j g n) : Positions (code a) (code b) q d := by
  have W := t.window
  obtain ⟨e,p⟩ := t.finish.at_public W.ord W.top.bit fee
  have z := natural_cuts W t.width t.width' t.start (code_order _) p e t.here
  have s := W.slide
  rw [← t.width] at s
  have l : (code b).n = (code a).n+d := by rw [t.width,t.width'];omega
  rw [Positions,publicSites,publicSites,l,sites_shift s,List.filter_map]
  congr 1
  apply List.filter_congr
  intro x y
  obtain ⟨v,r⟩ := mem_sites.mp y
  have k : x ≤ q+d := by rw [t.width] at v;omega
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,public_copy W p (fun _ => e) r.left k]
  exact and_congr_right (fun _ => not_congr (W.skipped_eq t.width t.width' z r.left k))

structure Transfer (C A B : Table) (q d j : ℕ) : Prop where
  source : CommonPrice C A q
  target : CommonPrice C B (q+d)
  early : Prior A B q d
  late : Later A B q d
  visible : Positions A B q d
  compared : Expanded C A B q d j

theorem transfer (head : w.val.take 3 = [1,2,4]) (F : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) : Transfer (code w) (code a) (code b) q d j := by
  obtain ⟨s,r⟩ := cross head F top fee t
  exact ⟨s,r,prior head F top fee t,later fee t,positions fee t,expanded F top t⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
