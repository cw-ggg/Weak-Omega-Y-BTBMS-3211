import R5ZFeeStarSheet
/-! 在同一对升一片与星号片的真实后体上逐列连接已入账部分与末高转交。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open OmegaY.Expansion.Dynamics (Expr)
variable {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {A B : Table} {q d x i j m : ℕ} {h H : Addr} {a b : Row} {f : α → β}
  {R : Receipts α} {T : Receipts β} {read : β → List ℕ}
local notation "μ" => push q d

def total (R : Receipts α) (A : Table) (x : ℕ) := R.paid A x (fun _ => True) (parents A x)

def charged (R : Receipts α) (A : Table) (q : ℕ) := (sites A q A.n).map (total R A)

/-- 未付过的旧低位、实际终末低位及末高的三项投影输入分别核对。 -/
structure Inputs (A B : Table) (q d x : ℕ) (h : Addr) (R : Receipts α) (T : Receipts β)
    (f : α → β) (read : β → List ℕ) : Prop where
  active : ∀ ⦃a b P G t⦄, GroupAt A B x q d a b P G → h = P.tip q t →
    Current read B q d t T.name (posted T.toSheet B (x+d)) P G a.2 (move q d b)
  old : ∀ b ∈ rows A x, b.1.deg = 0 → ¬ LastPaid A x b.2 b.1 →
    T.old B (x+d) (b.1.map (push q d)) = letter f (R.old A x b.1)
  low : ∀ ⦃m H⦄, LastPaid A x m H → H.deg = 0 →
    T.settleLow B (x+d) (H.map (push q d)) = letter f (R.settleLow A x H)
  high : ∀ ⦃m H⦄, LastPaid A x m H → 0 < H.deg →
    T.name (x+d) = f (R.name x) ∧ T.atRow (x+d) (H.map (push q d)) = data q d f (R.atRow x H)

namespace Inputs
variable (y : Inputs A B q d x h R T f read) (s : Relabel f) (c : CopyAt A B q d x)
include y s

theorem aligned (c : CopyAt A B q d x) : Aligned A x q d (posted R.toSheet A x)
    (posted T.toSheet B (x+d)) f := by
  intro b v
  unfold move
  by_cases e : LastPaid A x b.2 b.1
  · rw [posted,if_pos ((peak_iff c).mpr e),posted,if_pos e]
    by_cases z : b.1.deg = 0
    · simp [z,y.low e z,reduce]
    simp [z,reduce]
  rw [posted,if_neg (mt (peak_iff c).mp e),posted,if_neg e]
  by_cases z : b.1.deg = 0
  · simp [Sheet.nominal,z,y.old b v z e,reduce]
  simp [Sheet.nominal,z,s.pure,reduce]

theorem suffix (p : LastPaid A x m H) :
    ending T (x+d) (μ m) (H.map (μ)) = (ending R x m H).map (shift q d f) := by
  by_cases e : H.deg = 0
  · simp [ending,e]
  obtain ⟨k,t⟩ := y.high p (Nat.pos_of_ne_zero e)
  simp only [ending,Addr.deg_map,e,if_false,Receipts.owed,k,t,due s]

theorem receipt (w : Window A B q d h) (c : CopyAt A B q d x)
    (l : x ≤ q+d) (u : T.Accepted B) (o : Monotone read) :
    total T B (x+d) = (total R A x).map (shift q d f) := by
  obtain ⟨g,e⟩ := c.root
  obtain ⟨H,⟨i,t⟩,k⟩ := max_on (s:={h | ∃ i, A h i x}) (A.fits x).finite ⟨g,q,e⟩
  obtain ⟨m,_,z',u'⟩ := last_on (P:=col A x H) ⟨i,Table.lt t,t⟩
  have p : LastPaid A x m H := ⟨⟨z',fun ⦃_⦄ a => u' _ (Table.lt a) a⟩,
    fun ⦃_ _⦄ a => k _ ⟨_,a⟩⟩
  have z := sheet_rates w c l u o y.active
  rw [total,total,paid_eq T ((peak_iff c).mpr p),paid_eq R p,
    z.column_eq w c l (y.aligned s c) s.strict,y.suffix s p,map_credit (shift_strict _ _ s.strict)]
end Inputs

theorem charged_eq (w : Window A B q d h) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (s : Relabel f) (u : T.Accepted B) (o : Monotone read)
    (p : ∀ x ∈ sites A q A.n, Inputs A B q d x h R T f read) :
    charged T B (q+d) = (charged R A q).map (List.map (shift q d f)) := by
  have k := w.slide
  rw [← a] at k
  have v : B.n = A.n+d := by omega
  obtain ⟨_,c⟩ := body_copy k rfl v
  rw [charged,charged,v,sites_shift k,List.map_map,List.map_map]
  apply List.map_congr_left
  intro x t
  have l := (mem_sites.mp t).1
  exact (p x t).receipt s w (c x t) (by omega) u o

/-- §10.6 的真实试写对。只在两个局部试片上给定价源，整表无须通过返回。 -/
theorem star {s : Expr} (w : First (code s) q d j) (b : SlotMax (code s) (q+d) q h) :
    let z := q+d
    ∃ (u v : Expr) (n : ℕ), s.val.take (z+1) = s.val.take z ++ [n+1] ∧
      u.val = s.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d h ∧
      ∀ (R : Receipts α) (T : Receipts β) (f : α → β) (read : β → List ℕ),
        Relabel f → T.Accepted (code v) → Monotone read →
        (∀ x ∈ sites (code u) q (code u).n, Inputs (code u) (code v) q d x h R T f read) →
        charged T (code v) z = (charged R (code u) q).map (List.map (shift q d f)) := by
  obtain ⟨u,n,a,e,l,H,p,t⟩ := raise_word w
  obtain ⟨V,k,m⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (m (code_order u)).represent
  have y := window_of_first w (code_order s) b k t (code_order v)
  have r : (code v).n = q+d+d+1 := by simpa only [Nat.add_sub_cancel_left] using k.width
  have g : (code u).n = q+d+1 := by
    have o := Table.bound b.bit
    rw [code_n] at o ⊢
    change q+d < s.val.length at o
    change u.val.length = _
    rw [e,List.length_append,List.length_singleton,List.length_take];omega
  exact ⟨u,v,n,a,e,l,l.copy y.slide (by omega),g,r,y,
    fun _ _ _ _ => charged_eq y g r⟩
end R5Z.Failure.FeeStar
