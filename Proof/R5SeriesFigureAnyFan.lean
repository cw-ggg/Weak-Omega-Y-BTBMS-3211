import R5SeriesFigureAnyLex

/-! 共尾性与前缀性把无界下标选择化为按目标宽度的一次展开。 -/
set_option autoImplicit false
set_option maxHeartbeats 920000
namespace R5Series.Figure.All
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Translator (EqualRank)
open Nest (raw_inj rank_lt)
variable {K j i N n m r : ℕ} {p q : Data} {z x : Cut} {y : GeneratedExpr}

structure Fan (K i : ℕ) (p : Data) : Prop where
  real : ∃ y x, p = raw y x
  wide : 3 ≤ i
  length : p.1.length = i+2+1
  good : ∀ n, Good K (next p n)
  long : ∀ n, i+n ≤ width (next p n)

theorem mother (K : ℕ) : Fan K 3 (raw (eight (K+1)) (Ord.V (K+1) 2)) := by
  refine ⟨⟨_,_,rfl⟩,le_rfl,(OmegaY.Normalization.Scale.code_n _).symm.trans (high_size _),?_,?_⟩
  · intro n;rw [raw_next,← raw_seed];exact good_seed _ _
  intro n;rw [raw_next,← raw_seed,width_seed]

theorem upper (g : Good K p) (w : width p = i+1) (l : 3 ≤ i) (h : 0 < top p i) : Fan K i p := by
  have d := g.earlier (by omega) (show i < width p by omega)
  have a : ∃ y x, p = raw y x := by obtain ⟨_,_,v,_⟩ := g;exact ⟨_,_,v⟩
  exact ⟨a,l,by rw [g.len,w],fun n => (g.release w l h n).good,fun n => (g.release w l h n).long d⟩

theorem Bare.fan (s : Bare K i r p) : Fan K i p := by
  obtain ⟨a,d⟩ := s.pos
  have v : ∃ y x, p = raw y x := by obtain ⟨_,_,_,h,_⟩ := s;exact ⟨_,_,h⟩
  refine ⟨v,by omega,s.size,fun n => (s.child n).1,fun n => ?_⟩
  rw [(s.child n).2];exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

theorem zero (f : Fan K i p) : (next p 0).1 = p.1.take (i+2) := by
  obtain ⟨y,x,rfl⟩ := f.real
  have s : y.val.val.length = i+2+1 := f.length
  rw [raw_next]
  change (OmegaY.Expansion.Dynamics.next y.val 0).val = _
  rw [OmegaY.Expansion.Dynamics.next_zero,s,Nat.add_sub_cancel];rfl

theorem Fan.pre (f : Fan K i p) (n : ℕ) : (next p n).1.take (i+2) = p.1.take (i+2) := by
  have u := f.length
  obtain ⟨y,x,rfl⟩ := f.real
  have h : (next (raw y x) 0).1 <+: (next (raw y x) n).1 := by
    rw [raw_next,raw_next];exact OmegaY.Expansion.Dynamics.next_prefix _ (Nat.zero_le _)
  obtain ⟨t,b⟩ := h
  rw [zero f] at b
  rw [← b,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self]

theorem Fan.initial (f : Fan K i p) (n : ℕ) (w : Good K (cut p i)) :
    cut (next p n) i = cut p i := ((f.good n).pre f.wide).of_word w (f.pre n)

theorem fixed_at (g : Good K (raw y x)) : OmegaY.PTO.rho y = R x := by
  obtain ⟨a,b,e,t⟩ := g
  obtain ⟨rfl,rfl⟩ := raw_inj e
  exact t.eq rfl

theorem Fan.steady (f : Fan K i p) (d : n ≤ m) : (next p n).2 ≤ (next p m).2 := by
  obtain ⟨y,x,rfl⟩ := f.real
  have t (k : ℕ) := f.good k
  simp only [raw_next] at t ⊢
  have u : OmegaY.PTO.rho (OmegaY.PTO.child y n) ≤ OmegaY.PTO.rho (OmegaY.PTO.child y m) :=
    OmegaY.PTO.child_mono _ d
  rw [fixed_at (t n),fixed_at (t m)] at u
  exact le_of_not_gt fun a => u.not_gt ((rank_lt _ _).mpr a)

theorem Fan.same (f : Fan K i p) (d : n ≤ m) (a : i ≤ N) (b : N ≤ width (next p n)) :
    cut (next p m) N = cut (next p n) N := by
  have k := f.wide.trans a
  apply ((f.good m).pre k).of_word ((f.good n).pre k)
  have h : (next p n).1 <+: (next p m).1 := by
    obtain ⟨y,x,rfl⟩ := f.real
    rw [raw_next,raw_next];exact OmegaY.Expansion.Dynamics.next_prefix _ d
  obtain ⟨t,e⟩ := h
  change (next p m).1.take _ = (next p n).1.take _
  rw [← e,List.take_append_of_le_length (by rw [(f.good n).len];omega)]

theorem full (p : Data) (w : width p ≤ N) : (cut p N).2 = p.2 := by
  apply cols_inj (p:=cut p N) (q:=p)
  rw [cols_cut,List.take_of_length_le w]

theorem Fan.bound (f : Fan K i p) (w : width q = N) (a : i ≤ N)
    (s : q.2 = z.val.val) (h : q.2 < p.2) :
    q.2 ≤ (cut (next p (N-i)) N).2 := by
  obtain ⟨y,x,rfl⟩ := f.real
  rw [s] at h
  obtain ⟨n,e⟩ := R5PointAnchor.cofinal ((rank_lt x z).mpr h)
  have u : q.2 ≤ (next (raw y x) n).2 := by
    rw [s,raw_next]
    exact le_of_not_gt fun a => e.not_gt ((rank_lt _ _).mpr a)
  have l := f.long (N-i)
  have b := cut_le (u.trans (f.steady (le_max_left n (N-i)))) N
  rw [full _ w.le,f.same (le_max_right _ _) a (by omega)] at b
  exact b

end R5Series.Figure.All
