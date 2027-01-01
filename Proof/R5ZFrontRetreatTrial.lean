import R5ZFrontRetreatEffective

/-! Actual trial bills, and a concrete old gate cutting after the last paid
    site of the raised fragment. Check the transferred coins individually. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {q x d j n : ℕ} {g : Addr} {σ τ : Atlas}

/-- Prefix payment at the level of the individual coins and leaf positions. -/
inductive PaidPrefix {α β : Type} (p : α → β → Prop) : List α → List β → Prop where
  | nil {L : List β} : PaidPrefix p [] L
  | next {a b X Y} : p a b → PaidPrefix p X Y → PaidPrefix p (a::X) (b::Y)

theorem paid_prefix {α β γ : Type} [LinearOrder γ] {p : α → β → Prop} {X Y}
    {f : α → γ} {g : β → γ} (h : PaidPrefix p X Y) (e : ∀ a b, p a b → f a ≤ g b) :
    X.map f ≤ Y.map g := by
  induction h with
  | nil => exact nilLe _
  | next v _ ih => exact consLe.mpr ((e _ _ v).lt_or_eq.imp_right fun t => ⟨t,ih⟩)

def Attach (C B : Table) (q d i k : ℕ) :=
  let p := positionOf C q
  let h := gapWidth C B q d k
  Tree.depth C i ≤ Tree.depth C k + rise C B q d ∧
  publicTag C i ≤ push (2*p) (2*h) (publicTag C k) ∧
  PaidPrefix (fun a b => a ≤ renumber p h b)
    (rankedFees (fees (right q d) C) C (priceStop C) i)
    (rankedFees (fees (left q d) C) C (priceStop C) k)

theorem attach_le (i k : ℕ) (p : Attach C B q d i k) :
    leaf (right q d) C i ≤ moving (left q d) C B q d k := by
  obtain ⟨a,b,z⟩ := p
  refine Prod.Lex.le_iff.mpr (a.lt_or_eq.imp_right fun e => ⟨e,?_⟩)
  refine Prod.Lex.le_iff.mpr (b.lt_or_eq.imp_right fun e => ⟨e,?_⟩)
  have w := paid_prefix (f:=id) (g:=renumber (positionOf C q) (gapWidth C B q d k)) z (fun _ _ t => t)
  rw [List.map_id] at w;exact w

def stopAfter (n : ℕ) (v : Mixed.Body) : Mixed.Body := toLex ((ofLex v).1.take n,pureFee 0)

theorem stop_mono (n : ℕ) : Monotone (stopAfter n) := by
  intro a b e
  have t : (ofLex a).1 ≤ (ofLex b).1 := (Prod.Lex.le_iff.mp e).elim le_of_lt (fun k => k.1.le)
  exact Prod.Lex.le_iff.mpr ((R5ZFrontYReturn.take_mono t n).lt_or_eq.imp_right fun h => ⟨h,le_rfl⟩)

def Budget (C A B : Table) (q d : ℕ) :=
  PaidPrefix (Attach C B q d) ((seen C (q+d)).take (seen A q).length) (seen C q)

variable {w a b : Expr}

theorem cost_gate (t : ActualTrial w a b q d j g n) (p : Budget (code w) (code a) (code b) q d) :
    R5ZFrontYReturn.Gate (code w) (code a) (code b) q d := by
  let k := (seen (code a) q).length
  refine ⟨stopAfter k,stop_mono _,?_,?_⟩
  · obtain ⟨_,u,_⟩ := t.window.raised
    rw [stopAfter,image,ofLex_toLex,List.take_of_length_le (by rw [List.length_map]),
      end_min (code_order _) (show (code a).BelowCol q (q+d) from ⟨_,u.bit⟩) t.width]
  have v := paid_prefix p attach_le
  rw [List.map_take] at v
  exact Prod.Lex.le_iff.mpr (v.lt_or_eq.imp_right fun e => ⟨e,pure_min _⟩)

abbrev Limits := ℕ → ℕ → ℕ → ℕ

def schedule (c : Limits) : Rule := fun h i => tariff (c h i)

/-- The old and raised sides agree only on capacities at equal depth and
    equal public tag. Positive issuers may instead be checked at their base. -/
structure Region (c : Limits) (σ : Atlas) (A : Table) (q x : ℕ) : Prop where
  live : Positive.OpenAt A q x
  groups : ∀ ⦃i⦄, i ≤ x → A.BelowCol q i → A publicRow 2 i →
    Rows σ A i (c (Tree.depth A i) (publicTag A i)) ∨
    ∃ m H, Issuer A i m H ∧ low H m = publicRow ∧
      c (Tree.depth A i) (publicTag A i) = (fun _ => H.deg) ∧ ∃ h, H < h ∧ A h i (i+1)

variable {c e : Limits}

theorem Region.ledger (r : Region c σ A q x) (s : Anchors A) (o : A.Ordered) :
    LedgerAt (schedule c) σ A q x := by
  constructor
  intro i l h
  rcases r.groups l h.1 h.2.1 with p|⟨m,H,k,u,w,g,v,y⟩
  · exact billed s o h.2.1 p
  have b := issuer_settled s o k u h.2.1 (r.live (.inr h.1) l k) σ
    (Positive.high_due k.last k.positive (empty_ok _ _) v y)
  exact ⟨h.2.1,by rw [schedule,w];exact b.2⟩

theorem inspect (s : Anchors A) (o : A.Ordered) (t : Anchors B) (p : B.Ordered)
    (same : A.Same B x) (r : Region c σ A q x) (v : Region c τ B q x) :
    Check (schedule c) σ τ A B q x := by
  refine ⟨r.ledger s o,v.ledger t p,?_⟩
  intro i k
  rw [Positive.visible o r.live k.le,Positive.visible p v.live k.le]
  exact and_congr (exists_congr fun _ => same k) (same k)

structure TrialRows (C A B : Table) (q d j : ℕ) : Prop where
  first : ∃ c, Region c (left q d) C q (q+d) ∧ Region c (left q d) A q (q+d)
  second : ∃ e, Region e (right q d) B (q+d) (j+d) ∧ Region e (right q d) C (q+d) (j+d)
  source : A publicRow 2 j
  target : C publicRow 2 (j+d)
  attachment : Budget C A B q d

theorem bills (s : Anchors (code w)) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) (r : TrialRows (code w) (code a) (code b) q d j) :
    R5ZFrontYReturn.Bills (code w) (code a) (code b) q d j := by
  have o := code_order w
  have p := code_order a
  have y := t.window
  have use : publicAt (code w) q := t.here.imp_right ((t.same y.last.earlier).mpr)
  obtain ⟨_,k,l⟩ := y.raised
  obtain ⟨g0,q0⟩ := s.at_public o top.bit fee
  have m := f.within o
  obtain ⟨_,h,z,pre⟩ := t.certificate
  have a0 := star_cut f o h z pre t.width'
  obtain ⟨_,c,u⟩ := r.first
  obtain ⟨_,v0,c'⟩ := r.second
  refine ⟨⟨_,_,inspect s o t.start p t.same c u,inspect t.finish y.ord s o a0.common v0 c',
    ?_,?_,?_,?_⟩,cost_gate t r.attachment⟩
  · exact (Positive.visible o c.live le_rfl).mpr ⟨⟨_,top.bit⟩,s.active o use top.bit fee⟩
  · exact (Positive.visible p u.live le_rfl).mpr ⟨⟨_,k.bit⟩,t.start.active p t.here k.bit (fee.trans l)⟩
  · have l0 : q < j := by omega
    have l1 : j ≤ q+d := by omega
    exact (Positive.visible y.ord v0.live le_rfl).mpr
      ⟨y.site l0 l1,(public_copy y q0 (fun _ => g0) l0 l1).mpr r.source⟩
  exact (Positive.visible o c'.live le_rfl).mpr ⟨f.all_inside o top.bit m.1 le_rfl,r.target⟩
end
end R5ZFrontRetreat
