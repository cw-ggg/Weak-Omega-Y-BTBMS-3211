import R5ZRenameYFullOrder
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZRenameYFull
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a : ℕ} {f g : ℕ → ℕ}
variable {R : Word → Word → Prop} {w z l c pre post : Word}

variable {L : ℕ}

theorem Track.common (p : Track R s t n f g) (a : Grid s n f) (b : Grid t n g) :
    ∃ u, Reduced u s n f ∧ Reduced u t n g := by
  obtain ⟨u,x⟩ := a.reduce;obtain ⟨v,y⟩ := b.reduce
  have eq := eq_digits x.size y.size (fun i h => (x.digit i h).trans ((p.digit i h).trans (y.digit i h).symm))
  subst v;exact ⟨_,x,y⟩

theorem Track.pred_digits (p : Track R s t n f g) (a : Grid s n f) (b : Grid t n g)
    (d₀ : 0 < d) (l : r+d < n) (y : f (r+d) = f r+k) (z : g (r+d) = g r+L)
    (pu : Prediction (code s) (code u) (f r) k) (pv : Prediction (code t) (code v) (g r) L) :
    ∀ i, i < n+d → num u.val (image f r d k i) = num v.val (image g r d L i) := by
  obtain ⟨o,c,e⟩ := p.common a b
  obtain ⟨w,h,uw⟩ := reduce_prediction a c d₀ l y pu
  obtain ⟨w',h',vw⟩ := reduce_prediction b e d₀ l z pv
  obtain rfl := unique_prediction uw vw
  exact fun i l => (h.digit i l).symm.trans (h'.digit i l)

theorem link_one (p : Strong s) : Linked (code s) 1 (code s).n :=
  one_link p.upper ((p.pre (by decide : 1 < 2)).mpr (base_peak 0).bit)

theorem link_prediction (p : Strong s) (a : 2 ≤ r) (y : Prediction (code s) (code t) r d) :
    Linked (code t) 1 (code t).n := by
  intro j b l
  have w := y.width;have u := y.inside
  rcases le_or_gt j (r+d) with k|k
  · exact (y.pre (Nat.lt_succ_of_le k)).mpr (link_one p b (by omega))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
  exact (y.slide.late (by omega : i < (code s).n) (by omega) a).mpr (link_one p (by omega) (by omega))

theorem Track.pred_walk (p : Track R s t n f g) (a : Grid s n f) (b : Grid t n g)
    (h : Strong s) (h' : Strong t) (r₀ : 2 ≤ r)
    (d₀ : 0 < d) (l : r+d < n) (y : f (r+d) = f r+k) (z : g (r+d) = g r+L)
    (pu : Prediction (code s) (code u) (f r) k) (pv : Prediction (code t) (code v) (g r) L)
    (c : f (r+1) = f r+1) (e : g (r+1) = g r+1) :
    Walk R (u.val.take (f r+k+1)) (u.val.drop (f r+k+1)) (v.val.drop (g r+L+1)) := by
  have m := r₀.trans (a.mono.le_apply (x:=r));have m' := r₀.trans (b.mono.le_apply (x:=r))
  have x₀ : image f r d k (r+d+1) = f r+k+1 := by
    rw [show r+d+1=r+1+d by omega,copied (Nat.le_succ _),c];omega
  have y₀ : image g r d L (r+d+1) = g r+L+1 := by
    rw [show r+d+1=r+1+d by omega,copied (Nat.le_succ _),e];omega
  rw [←x₀,←y₀]
  apply suffix_walk (thin_predict h.toThin pu (by omega)) (link_prediction h m pu)
    (grid_image a l y pu) (grid_image b l z pv) (by omega) (by rw [x₀];omega)
    (fun i _ => p.pred_digits a b d₀ l y z pu pv i)
  intro i k₀ l₀
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
  have t₀ : r < j := by omega
  rw [show j+d+1=j+1+d by omega,copied t₀.le,copied t₀.le,copied (by omega : r ≤ j+1),copied (by omega : r ≤ j+1)]
  exact (p.steps j (by omega)).copy h.toThin h'.toThin pu pv m m' (a.mono t₀) (b.mono t₀)

theorem pred_pre (p : Prediction (code s) (code u) r d) :
    u.val.take (r+d+1) = s.val.take (r+d+1) := by
  have w := p.width;have a := p.inside
  have e : Dynamics.take u (r+d+1) = Dynamics.take s (r+d+1) := code_injective (by
    rw [code_take,code_take];exact p.pre.cuts (by omega) (by omega))
  exact congrArg Subtype.val e

theorem pred_tail (p : Prediction (code s) (code u) r d) :
    u.val < s.val ↔ u.val.drop (r+d+1) < s.val.drop (r+d+1) := by
  rw [←R5Z.Thin.lex_left (u.val.take (r+d+1)) (u.val.drop (r+d+1)),List.take_append_drop,pred_pre p,List.take_append_drop]

open R5Z.Cantor R5Z.Cantor.Codec

theorem Track.compare (p : Track R s t n f g) (a : Grid s n f) (b : Grid t n g)
    (inc : Increasing Y.score Y.score R) (h : Strong s) (h' : Strong t) (r₀ : 2 ≤ r)
    (d₀ : 0 < d) (l : r+d < n) (y : f (r+d) = f r+k) (z : g (r+d) = g r+L)
    (pu : Prediction (code s) (code u) (f r) k) (pv : Prediction (code t) (code v) (g r) L)
    (c : f (r+1) = f r+1) (e : g (r+1) = g r+1)
    (c' : f (r+d+1) = f (r+d)+1) (e' : g (r+d+1) = g (r+d)+1) :
    u.val < s.val ↔ v.val < t.val := by
  have q := p.pred_walk a b h h' r₀ d₀ l y z pu pv c e
  rw [pred_pre pu] at q
  have j := suffix_walk h.toThin (link_one h) a b l (le_trans (by omega : 2 ≤ r+d+1) a.mono.le_apply)
    (fun i _ => p.digit i) (fun i _ => p.steps i)
  rw [c',e',y,z] at j
  rw [pred_tail pu,pred_tail pv];exact q.order inc j
end R5ZRenameYFull
