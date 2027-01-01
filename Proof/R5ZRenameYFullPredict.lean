import R5ZRenameYFullGrid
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

def image (f : ℕ → ℕ) (r d k i : ℕ) := if i < r+d then f i else f (i-d)+k

theorem prior (w : f (r+d) = f r+k) (l : i ≤ r+d) : image f r d k i = f i := by
  rcases l.eq_or_lt with rfl|l
  · simp [image,w]
  exact if_pos l

theorem copied (h : r ≤ i) : image f r d k (i+d) = f i+k := by
  rw [image,if_neg (by omega),Nat.add_sub_cancel]

theorem grid_image (q : Grid s n f) (l : r+d < n) (w : f (r+d) = f r+k)
    (p : Prediction (code s) (code t) (f r) k) : Grid t (n+d) (image f r d k) := by
  have width := p.width;rw [code_n,code_n] at width
  have u := p.inside;rw [code_n] at u
  refine ⟨strictMono_nat_of_lt_succ ?_,(prior w (Nat.zero_le _)).trans q.zero,
    (copied (by omega : r ≤ n)).trans (by rw [q.size,width]),?_,?_⟩
  · intro i
    rcases lt_or_ge i (r+d) with b|b
    · rw [prior w b.le,prior w b];exact q.mono (Nat.lt_succ_self _)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    rw [show j+d+1=j+1+d by omega,copied (by omega : r ≤ j),copied (by omega : r ≤ j+1)]
    exact Nat.add_lt_add_right (q.mono (Nat.lt_succ_self _)) _
  · intro i b
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    rw [show j+d+1=j+1+d by omega,copied (by omega : r ≤ j),copied (by omega : r ≤ j+1),q.tail _ (by omega)];omega
  intro i a j H y c e z bit
  have bj := bound bit;rw [code_n] at bj
  rcases lt_or_ge i (r+d) with b|b
  · rw [prior w b.le] at c;rw [prior w b] at e z
    rcases le_or_gt j (f r+k) with h|h
    · exact q.free (b.trans l) c e z ((p.pre (Nat.lt_succ_of_le h)).mp bit)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ j)
    have x₀ : x < (code s).n := by rw [code_n];omega
    have lim : f (i+1) ≤ f r+k := (q.mono.monotone b).trans_eq w
    rcases lt_or_ge i r with a₁|a₁
    · have f₀ : f (i+1) ≤ f r := q.mono.monotone a₁
      exact q.free (b.trans l) c e (by omega) ((p.slide.late x₀ (by omega) (e.trans_le f₀)).mp bit)
    rw [←push_right (by omega : f r ≤ x)] at bit
    have v := p.slide.middle x₀ (by omega) ((q.mono.monotone a₁).trans c.le) (e.trans_le lim) bit
    exact q.free (b.trans l) c e lim ((p.pre (Nat.lt_succ_self _)).mp v)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
  rw [copied (by omega : r ≤ x)] at c
  rw [show x+d+1=x+1+d by omega,copied (by omega : r ≤ x+1)] at e z
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ a)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ j)
  have y₀ : f r ≤ f x := q.mono.monotone (by omega)
  have y₁ : f x < f (x+1) := q.mono (Nat.lt_succ_self _)
  rw [←push_right (by omega : f r ≤ v),←push_right (by omega : f r ≤ u)] at bit
  obtain ⟨_,g,hit,_⟩ := p.slide.back (by rw [code_n];omega : u < (code s).n) (by omega : v < u)
    (Group.last p.slide.strict v) bit
  exact q.free (by omega : x < n) (by omega) (by omega) (by omega) hit

theorem reduce_prediction (q : Grid s n f) (a : Reduced u s n f) (b : 0 < d) (l : r+d < n)
    (w : f (r+d) = f r+k) (p : Prediction (code s) (code t) (f r) k) :
    ∃ v, Reduced v t (n+d) (image f r d k) ∧ Prediction (code u) (code v) r d := by
  obtain ⟨v,h⟩ := (grid_image q l w p).reduce
  refine ⟨v,h,b,by rw [code_n,a.size];exact l,by rw [code_n,code_n,a.size,h.size],?_,?_⟩
  · have lim := p.inside;rw [code_n] at lim
    have wid := p.width;rw [code_n,code_n] at wid
    have e : Dynamics.take v (r+d+1) = Dynamics.take u (r+d+1) := by
      apply eq_digits (n:=r+d+1) (List.length_take.trans (min_eq_left (by change _ ≤ len v;rw [h.size];omega)))
        (List.length_take.trans (min_eq_left (by change _ ≤ len u;rw [a.size];omega)))
      intro i y
      change num (v.val.take _) _ = num (u.val.take _) _
      have z := Nat.le_of_lt_succ y
      rw [num_take _ y,num_take _ y,h.digit i (by omega),prior w z,a.digit i (by omega)]
      exact same_num p.pre (by omega) (by omega) (Nat.lt_succ_of_le ((q.mono.monotone z).trans_eq w))
    have u₀ := congrArg code e;rw [code_take,code_take] at u₀
    exact (take_same _ _).symm.trans (by rw [u₀];exact take_same _ _)
  have eq : push (f r) k ∘ f = image f r d k ∘ push r d := by
    funext i;unfold Function.comp
    rcases lt_or_ge i r with c|c
    · rw [push_left c,push_left (q.mono c),prior w (by omega)]
    rw [push_right c,push_right (q.mono.monotone c),copied c]
  have z := a.span.join p.slide (fun _ h => (q.mono h).trans_eq (q.size.trans (code_n _).symm))
  rw [eq] at z;rw [code_n,a.size]
  exact h.span.cancel_right z (by intro i j;unfold push;split <;> omega)

theorem unique_prediction (p : Prediction (code s) (code t) r d)
    (q : Prediction (code s) (code u) r d) : t = u := by
  have b := p.inside
  obtain ⟨x,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (code s).n ≠ 0)
  have a := p.slide;have c := q.slide;rw [e] at a c
  exact code_injective ((slide_same a c (by omega) (p.pre.trans q.pre.symm)).eq
    (by rw [p.width,e];omega) (by rw [q.width,e];omega))
end R5ZRenameYFull
