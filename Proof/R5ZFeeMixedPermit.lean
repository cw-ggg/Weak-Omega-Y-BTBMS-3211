import R5ZFeeMixedCopy
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

variable {C : Table} {w a b : Expr}

structure Permit (A B : Table) (q d : ℕ) : Prop where
  left : CheckAt A (fun x _ _ => x < q)
  right : CheckAt B (fun x _ _ => x < q+d)
  early : BeforeLocal B (q+d)

theorem permit_empty (fee : secondRow < g) (t : ActualTrial w a b q d j g n)
    (z : Active.Empty (code w) (q+d)) : Permit (code a) (code b) q d := by
  have v := t.window
  have q0 := (t.finish.at_public v.ord v.top.bit fee).2
  have e := z.prefix t.same le_rfl
  have u : ∀ ⦃m x y⦄, ¬ Site (code a) m x y := fun ⦃_ _ _⦄ => e.no_site (code_order _) t.width.le
  have r : ∀ ⦃m x y⦄, ¬ Site (code b) m x y := fun ⦃_ _ _⦄ =>
    Active.no_target v t.width t.width' (code_order _) q0 fee e
  refine ⟨⟨fun ⦃_ _ _ _ _ _ _ _⦄ c => (u c.site).elim,fun ⦃_ _ _ _ _ _ _⦄ p => (u p).elim⟩,
    ⟨fun ⦃_ _ _ _ _ _ _ _⦄ c => (r c.site).elim,fun ⦃_ _ _ _ _ _ _⦄ p => (r p).elim⟩,?_⟩
  intro x m L h p l;exact (l.not_ge (e (issuer_before v.same.symm l p))).elim

theorem guarded_twins (s : Anchors A) (o : A.Ordered) (c : Returns A) (r : guards A) (σ : Atlas) :
    Twins (priceSheet A (cost σ A)) A := by
  have k := quote_at_source s o c σ
  intro m f u h d e l t b p n
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have v : 0 < g := by omega
  have a : Issuer A f m h := ⟨d,b,p⟩
  have w := k.individual a
  have y := k.individual (a.transfer t e)
  let z := fromPrice A (cost σ A)
  change (pricePlus A (f+g) → Pieces.high m ≤ bill (z f)) ∧
    (¬ pricePlus A (f+g) → bill (z (f+g)) ≤ bill (z f))
  by_cases u : after A f < limit f m h
  · obtain ⟨w',q⟩ := before_exit o b.paid.1 t v (r a v e t u) u
    refine ⟨fun h' => ((y.openPrice w').1 h').elim,fun _ => ?_⟩
    by_cases pub : publicAt A m
    · have j := (matched s o c σ a (a.transfer t e) pub u w').prices (k.legal _) q
      exact j.elim le_of_lt (fun z => z.1.le)
    have b1 := mt (registered s o a).mp pub
    have b2 := mt (registered s o (a.transfer t e)).mp pub
    unfold z
    rw [from_price a,from_price (a.transfer t e),if_pos u,if_pos w',cost,cost,if_neg b1,if_neg b2]
  unfold z
  rw [w.exceptional u n,at_name]
  refine ⟨fun _ => le_rfl,fun p => ?_⟩
  rcases y.max p with t|t
  · exact (lt_of_not_ge (mt touches.mp t)).le
  rw [t,at_name]

theorem permit_copy (fee : secondRow < g) (t : ActualTrial w a b q d j g n)
    (u : Permit (code a) (code b) q d) : PublicTrial (code a) (code b) q d := by
  have w := t.window
  have o := code_order a
  have s := t.start
  have r := t.finish
  have c := u.left.earlier t.left
  have k := u.right.earlier t.right
  have z : guards (code b) := by
    intro f m L h a
    rcases lt_or_ge f (q+d) with l|l
    · exact u.early a l
    intro _ _ _ _ _ _;exact t.right l
  obtain ⟨e,p⟩ := r.at_public w.ord w.top.bit fee
  obtain ⟨_,_,v,_⟩ := t.certificate
  have h := t.width
  have l := t.width'
  have pub := t.here
  let K := spliceCost (code a) (code b) q d
  let J := cost (right q d) (code b)
  have x : QuoteTrial (code a) (code b) q d g K J (priceStop (code a)) (priceStop (code b)) := by
    have m := natural_cuts w h l s o p e pub
    refine ⟨Boundary.source w o s c r k e,quote_at_source r w.ord k _,guarded_twins r w.ord k z _,
      m.after,m.ends,?_,?_,?_⟩
    · intro i m h _ u _
      unfold K;rw [spliceCost,if_pos (u.elim Eq.le (fun h => h.left.le))]
    · intro i m H y u h0
      unfold K;rw [absoluteQuote,absoluteQuote,spliceCost,if_neg u.not_ge]
      exact later_cost w h l o s c r k p e pub y u h0
    intro i P t0 G
    exact Boundary.gate w h l o s c r k p e pub v t.left
  have y := x.pieces w h l s o p e
  have u0 := empty_ok (code a) (priceSheet (code a) K)
  have u1 := empty_ok (code b) (priceSheet (code b) J)
  have pay := y.publish w (still_of_virtual v) h l u0 u1 (by omega)
  have f := served w p (fun _ => e) h l s y.siblings u1 pay
  have m := ranked w s o p e f y.siblings u1 x.right.tables x.right.legal
  exact public_result w o s c r k e h (virtual_smaller v).le p
    ⟨m,m.directions w h,m.roots w h s o e,m.heads_list h⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
