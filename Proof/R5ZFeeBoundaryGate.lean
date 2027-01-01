import R5ZFeeBoundaryLate
/-! 本组末位多一枚空副列，对应两份未满原价相差一单位。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j q d n y L : ℕ} {h g H : Addr}

local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b
local notation "D" => Atlas.fill (left q d) A
local notation "E" => Atlas.fill (right q d) B
variable (o : A.Ordered) (s : Anchors A) (c : Returns A) (r : Anchors B) (k : Returns B)
    (p : 2 ≤ q) (e : publicRow ≤ g) (pub : publicAt A q)
include o s c r k p e pub

local notation "K" => cost (left q d) A
local notation "J" => cost (right q d) B
variable {P R : Addr} {t : ℕ}

theorem gate {pk : A.Peak (q+d) R q} (v : Virtual pk B) (l0 : Local A q)
    (eq : g = Addr.tip P q t) (sc : Scope B q i (q+d)) (l : i < q+d)
    (u : main B i (P.tip q 0) = some H) (n : ¬ Continued B i H) (z : ¬ pricePlus B (i+d)) :
    ¬ pricePlus B i ∧ (∀ ⦃h j⦄, q ≤ j → B h j (q+d) → h ≤ P.tip q 0) ∧
      bill (fromPrice B J (i+d)) = plusUnit (bill (fromPrice B J i)) := by
  subst g
  have y := w.extra_copy v a b s o l0 pub e sc l u n z
  have h := y.raised.direct.1.left
  have f := quote_at_source s o c (left q d)
  refine ⟨fun b => ((price_plus y.old).mp b).1 y.prior,?_,?_⟩
  · exact fun ⦃_ _⦄ k b => (y.base k b).trans_eq (main_some.mp u).1.2.2
  rw [f.copied (quote_at_source r w.ord k (right q d)) w a b (by omega) h y.raised
    (later_cost w a b o s c r k p e pub y.raised h),f.fixed y.raised y.strict]
  have pa := (registered s o y.raised).mpr pub
  have pb := (w.same l).mp pa
  have p0 := (registered r w.ord y.old).mp pb
  have same : readBundles A (priceStop A) D i q H = readBundles B (priceStop B) E i q H ++ [blank Word Word Word] := by
    rw [readBundles,readBundles,y.copies,List.map_append,List.map_singleton,read_blank]
    congr 1
    apply List.map_congr_left
    rintro ⟨x,j⟩ m
    have a0 : (x,j) ∈ rawRanges A i q H := by rw [y.copies];exact List.mem_append_left _ m
    exact (shared w o s c r k (virtual_smaller v).le pub ⟨i,H,y.raised,y.strict,a0⟩
      ⟨i,H,y.old,y.prior,m⟩ (((raw_ranges w.ord y.prior).range m).2.trans_eq y.stop)).symm
  have aa := bundles s o c (left q d) pub y.raised y.strict
  have bb := bundles r w.ord k (right q d) p0 y.old y.prior
  rw [from_price y.raised,if_pos y.strict,from_price y.old,if_pos y.prior,cost,if_pos pa,cost,if_pos pb,
    quoteBody,quoteBody,quote_at y.raised,quote_at y.old,decoded,decoded,issueBill,issueBill,
    aa.ordered.legal.recover,bb.ordered.legal.recover,same,gather_extra,unrank_before w.same w.last.earlier]
  exact bill_extra (rankMaterial (unrank A q) (gather (readBundles B (priceStop B) E i q H)))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
