import R5ZFeeBoundaryHeads
/-! 相对首败的一般公用收费路线。试写前件与原表后缀分离。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u x i j q d n y L : ℕ} {h g H : Addr}

local notation "D" => Atlas.fill (left q d) A
local notation "E" => Atlas.fill (right q d) B

structure Result (A B : Table) (q d : ℕ) : Prop where
  first : Readable A (left q d)
  second : Readable B (right q d)
  prior : ∀ ⦃f m h⦄, Issuer A f m h → after A f < limit f m h → f ≤ q → publicAt A m → A secondRow m q →
    readBundles B (priceStop B) (Atlas.fill (right q d) B) f m h =
      readBundles A (priceStop A) (Atlas.fill (left q d) A) f m h
  later : ∀ ⦃f m h⦄, Issuer A f m h → q < f → after A f < limit f m h → publicAt A m →
    absoluteQuote B (quoteBody B (Atlas.fill (right q d) B)) (f+d) (push q d m) =
      PacketMap.packet q d (absoluteQuote A (quoteBody A (Atlas.fill (left q d) A)) f m)
  copy : PublicTrial A B q d

variable {word u v : Expr}

theorem trial (w : FirstFrom (code word) 2 q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (h : Through (code word) (j+d)) (t : ActualTrial word u v q d j g n) :
    Result (code u) (code v) q d := by
  have W := t.window
  obtain ⟨_,pk,y,pre⟩ := t.certificate
  have sm := (virtual_smaller y).le
  have a := raised_closed (code_order _) (code_order _) w pk pre t.width top.bit h
  have b := target_closed W t.width' (code_order _) w top.bit (star_cut w (code_order _) pk y pre t.width') t.right h
  have c := regular t.start (code_order _) a
  have k := regular t.finish W.ord b
  obtain ⟨e,p⟩ := t.finish.at_public W.ord W.top.bit fee
  obtain ⟨_,l,r⟩ := anchored q d p
  refine ⟨readable t.start (code_order _) c a l,readable t.finish W.ord k b r,?_,?_,?_⟩
  · intro f m h x v l z j
    exact prior W (code_order _) t.start c t.finish k sm x v l z j e
  · intro f m h
    exact later W t.width t.width' (code_order _) t.start c t.finish k p e t.here
  exact public_result W (code_order _) t.start c t.finish k e t.width sm p
    (heads W (code_order _) t.start c t.finish k p e t.here t.width t.width' t.left b y)

def Trials (word : Expr) (q d j : ℕ) (g : Addr) :=
  ∃ u v n, ActualTrial word u v q d j g n ∧ Result (code u) (code v) q d

variable (head : word.val.take 3 = [1,2,4]) (w : FirstFrom (code word) 2 q d j)
    (top : SlotMax (code word) (q+d) q g) (fee : secondRow < g) (pub : publicAt (code word) q)
include head w top fee pub

theorem joint (p : Old (code word) q d (j+d)) : Trials word q d j g ∧
    (Suffix (code word) (j+d) → Readable (code word) original) := by
  have h := through (code_order _) w top.bit p
  obtain ⟨u,v,n,t⟩ := Relative.actual_trial w top fee head pub
  refine ⟨⟨u,v,n,t,trial w top fee h t⟩,fun r => ?_⟩
  have a := finish (code_order _) h r
  exact readable (relative head) (code_order _) (regular (relative head) (code_order _) a) a (fun _ => rfl)

theorem wide (l : q < d+2) : Trials word q d j g ∧
    ((code word).n ≤ j+d+1 → Readable (code word) original) := by
  have y := joint head w top fee pub (short_root l)
  exact ⟨y.1,fun n => y.2 (terminal (code_order _) n)⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
