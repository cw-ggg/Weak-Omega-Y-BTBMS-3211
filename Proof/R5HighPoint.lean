import R5HighPointSeek

/-! 统一游标行及其在非实选者上的补全。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighPoint
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighAux.Old R5HighBody R5HighEvents R5HighUp.Window
open R5HighEmbed (encode digit_graph)
open R5HighUp (priceIndex Fees Entry)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n r : ℕ} {J : Oracle K r B} {v : Env B}

def paid (blank : Code K 1) (cost : Active.Registry K n) : Tables K (n+6) := fun i =>
  alt ((untable blank).both (bareDue i)) (high cost i)

def scan (blank : Code K 1) (cost : Active.Registry K n) : Tables K (n+6) := fun i =>
  seek (paid blank cost i)

def point (blank : Code K 1) (cost : Active.Registry K n) : Tables K (n+6) :=
  scan blank (safe cost)

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {z : Obj B} {e : Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B) {cost : Active.Registry K n} {blank : Code K 1}

open Classical in
def cut (u : (f.book T).grid.E) (x : Obj B) :=
  if (f.book T).grid.mid < u ∧ ¬(f.book T).middle x then R5WFreeze.clear e.R f.tar.names x
  else (f.book T).physical.L.point u x

theorem correct : f.Correct T (cut f T) := by
  constructor
  · exact fun _ => if_neg (fun h => (f.book T).grid.before.not_gt h.1)
  intro u x m
  refine if_neg fun h => h.2 (((f.book T).mid x).mp ?_)
  exact (((f.book T).physical.later (f.book T).history u ⟨⟨_,h.1⟩⟩ x).mp m) _ h.1

def Low (p : Code K 1) := ∀ (t : Time K B) x j,
  p.eval (R5HighRoot.Syntax.empty K B) (args j x t z) ↔ j < R5WFreeze.clear e.R f.tar.names x

def ReadsAt (p : Tables K (n+6)) (u : (f.book T).grid.E) (x : Obj B) (j : Num B.V) :=
  (p (ofLex u.val).1).eval (earlier (T z) (ofLex u.val).1 (ofLex u.val).2)
    (args j x (ofLex u.val).2 z)

theorem payment (clear : Book.Clear f.tar) (u : (f.book T).grid.E) (x : Obj B) (j : Num B.V) :
    (j < R5WFreeze.clear e.R f.tar.names x ∧ (f.book T).grid.bill (toLex (.inl j)) ≤ u.val ∨
      Positive f T u x j) ↔ j < f.tar.len x ∧ (f.book T).grid.bill (f.tar.cost f.ranks x j) ≤ u.val := by
  rw [← (f.book T).blank clear x j]
  constructor
  · rintro (⟨⟨l,k⟩,p⟩|⟨v,⟨l,k⟩,p⟩)
    · exact ⟨l,by rw [k]; exact p⟩
    exact ⟨l,by rw [k,Grid.bill,Grid.free,if_neg (fun t => Sum.inr_ne_inl (toLex.injective t))]; exact p⟩
  rintro ⟨l,k⟩
  generalize eq : f.tar.cost f.ranks x j = q at k
  obtain ⟨i|p,rfl⟩ := toLex.surjective q
  · obtain rfl := (R5HighPrice.Table.physical eq).1
    exact .inl ⟨⟨l,rfl⟩,k⟩
  rw [Grid.bill,Grid.free,if_neg (fun t => Sum.inr_ne_inl (toLex.injective t))] at k
  exact .inr ⟨p,⟨l,eq⟩,k⟩

theorem paid_eval (low : Low f blank) (c : Active.Registry K n) (u : (f.book T).grid.E)
    (x : Obj B) (j : Num B.V) :
    ReadsAt f T (paid blank c) u x j ↔
      j < R5WFreeze.clear e.R f.tar.names x ∧ (f.book T).grid.bill (toLex (.inl j)) ≤ u.val ∨
        ReadsAt f T (high c) u x j := by
  rw [ReadsAt,paid,alt_eval,R5HighBody.both_eval,untable_eval,low,bareDue_eval u]
  rfl

theorem scan_eval (st : Stored B T) (clear : Book.Clear f.tar) (low : Low f blank)
    (u : (f.book T).grid.E) (x : Obj B)
    (p : ∀ j, ReadsAt f T (high cost) u x j ↔ Positive f T u x j) (j : Num B.V) :
    ReadsAt f T (scan blank cost) u x j ↔ (f.book T).physical.L.point u x = j := by
  apply seek_point _ _ _ _ st
  exact fun k => (paid_eval f T low cost u x k).trans
    ((or_congr Iff.rfl (p k)).trans (payment f T clear u x k))


theorem clear_eval (low : Low f blank) (read : Active.Reads (f.book T) cost z)
    (u : (f.book T).grid.E) (x : Obj B) (late : (f.book T).grid.mid < u)
    (out : ¬ (f.book T).middle x) (j : Num B.V) :
    ReadsAt f T (point blank cost) u x j ↔ R5WFreeze.clear e.R f.tar.names x = j := by
  have a (k : Num B.V) : ReadsAt f T (paid blank (safe cost)) u x k ↔
      k < R5WFreeze.clear e.R f.tar.names x := by
    have b : (f.book T).grid.bill (toLex (.inl k)) ≤ u.val := by
      unfold Grid.bill
      split
      · exact ((f.book T).grid.bounds _).1
      exact ((f.book T).grid.blank_lt k true).le.trans late.le
    have h : ReadsAt f T (high (safe cost)) u x k ↔ (f.book T).middle x ∧ Positive f T u x k :=
      safe_eval f T read u x k
    rw [paid_eval f T low,h,and_iff_left b,or_iff_left (fun l => out l.1)]
  unfold ReadsAt at a ⊢
  rw [point,scan,seek_eval]
  simp only [a]
  constructor
  · exact fun h => le_antisymm (le_of_not_gt h.1) (le_of_not_gt fun l => lt_irrefl _ (h.2 _ l))
  rintro rfl
  exact ⟨lt_irrefl _,fun _ l => l⟩

theorem point_eval (st : Stored B T) (clear : Book.Clear f.tar) (low : Low f blank)
    (read : Active.Reads (f.book T) cost z) :
    R5HighUp.PointAt (point blank cost) (f.book T).history z (cut f T) := by
  intro u i t x j
  unfold cut
  split
  · next h => exact clear_eval f T low read u x h.1 h.2 j
  next h =>
    refine scan_eval f T st clear low (cost:=safe cost) u x (fun k => ?_) j
    exact (safe_eval f T read u x k).trans (and_iff_right_of_imp fun p =>
      Classical.byContradiction fun out => h ⟨after f T p,out⟩)

/-- 保留原物理表在废记录上的值时，需要补上的支付测试。
只在中切后、未实选处要求累计阈值，不要求分别读出每个价格键。 -/
def Off (c : Active.Registry K n) := ∀ (u : (f.book T).grid.E), (f.book T).grid.mid < u →
  ∀ x, ¬ (f.book T).middle x → ∀ j, ReadsAt f T (high c) u x j ↔ Positive f T u x j

theorem full (st : Stored B T) (clear : Book.Clear f.tar) (low : Low f blank)
    (read : Active.Reads (f.book T) cost z) (off : Off f T cost) :
    R5HighUp.Point (scan blank cost) (f.book T).history z (f.book T).physical.L := by
  intro u i t x j
  refine scan_eval f T st clear low u x (fun k => ?_) j
  by_cases m : (f.book T).middle x
  · have h (a : Fin (n+2)) (s : Time K B) :
        (cost _ a rfl).eval (earlier (T z) (priceIndex a) t) (args k x s z) ↔
        k < f.tar.len x ∧ f.tar.cost f.ranks x k = toLex (.inr (toLex (a,s))) :=
      read _ _ rfl _ _ _ m _
    change (high cost i).eval (earlier (T z) i t) (args k x t z) ↔ _
    rw [high_eval]
    simp only [h]
    have eq : toLex (i,t) = u.val := toLex_ofLex _
    rw [eq]
    constructor
    · rintro ⟨a,s,l,p⟩
      exact ⟨toLex (a,s),p,l⟩
    rintro ⟨p,d,l⟩
    obtain ⟨⟨a,s⟩,rfl⟩ := toLex.surjective p
    exact ⟨a,s,l,d⟩
  by_cases late : (f.book T).grid.mid < u
  · exact off u late x m k
  refine iff_of_false ?_ (fun p => late (after f T p))
  intro q
  obtain ⟨a,s,l,_⟩ := (high_eval (T z) cost i t k x z).mp q
  exact late (((f.book T).grid.high_gt (toLex (a,s)) true).trans_le l)

end
end R5HighPoint
