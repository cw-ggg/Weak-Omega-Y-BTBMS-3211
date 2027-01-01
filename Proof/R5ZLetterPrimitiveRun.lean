import R5ZLetterTrial

/-! 只试单个数的冠计算。使用真实分列比较，出冠时剔除等像，保留严格未满的尾部。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v : Expr} {a b : Word} {x : ℕ}

theorem direct_roof (p : NoTwo s) : DirectStrong s t ↔ OpenRoot s t := by
  rw [DirectStrong,if_neg p.high]
  refine ⟨?_,fun ⟨_,f⟩ => ⟨_,f.root_rows⟩⟩
  rintro ⟨_,h⟩
  obtain ⟨r,⟨_,m⟩,_⟩ := open_exists p
  obtain rfl := Nat.succ.inj (h.left.symm.trans m.left)
  rw [code_injective (h.unique m.root_rows)];exact ⟨_,m⟩

theorem roof_probe (p : Roof s) (k : s.val = 1 :: a) (n : a ≠ []) :
    ∃! v, DirectStrong s v := by
  have y := p.cases.resolve_left (by rw [k];simp [n])
  simp only [direct_roof y];exact open_exists y

theorem trial_test (p : Roof s) (k : s.val = 1 :: a) (n : a ≠ []) (f : DirectStrong s v) :
    Trial t a ↔ ¬ Dynamics.Lex t v := by
  have z : s.val ≠ [1] := by rw [k];simp [n]
  have h := p.cases.resolve_left z
  rw [trial_iff k]
  refine ⟨?_,fun y => .inr ⟨h,_,(direct_roof h).mp f,y⟩⟩
  intro b
  obtain ⟨_,r,g,e⟩ := b.resolve_left z
  rwa [(roof_probe p k n).unique f ((direct_roof h).mpr g)]

theorem scan_step (k : Scan t (a ++ x :: b)) (y : ℕ) (l : 3 ≤ y) :
    Trial t (a ++ [y]) ↔ y ≤ x := by
  obtain ⟨m,z⟩ := k.2.2.2 a x b rfl
  have f : Clean a := fun _ h => k.1 _ (List.mem_append_left _ h)
  have r := k.1 x (List.mem_append_right _ List.mem_cons_self)
  refine ⟨fun b => le_of_not_gt (fun m => z (trial_first b f (by omega) m)),trial_first m f l⟩

theorem scan_stop (k : Scan t a) (y : ℕ) (l : 3 ≤ y) : ¬Trial t (a ++ [y]) :=
  fun b => k.2.2.1 (trial_first b k.1 (by decide) l)

def Primitive (t s : Expr) := if t.val = [1,2] then s = t else
  ∃ (p : Expr) (h : Word), p.val = 1 :: h ∧ Scan t h ∧
    ((DirectStrong p t ∧ s = p) ∨ (¬DirectStrong p t ∧ s.val = p.val ++ t.val.tail))

theorem direct_short (k : Roof s) : DirectStrong s t ↔ OpenRoot s t := by
  rcases k.cases with f|f
  · have p : 2 ∉ s.val := by rw [f];simp
    have g : (code s).n = 1 := by rw [code_n];unfold len;rw [f];rfl
    rw [DirectStrong,if_neg p]
    constructor <;> rintro ⟨x,u⟩ <;> have := u.cut <;> have := u.left <;> omega
  exact direct_roof f

theorem primitive_crown (u : Strong t) : Primitive t s ↔ Crown t s := by
  have h : t.val ≠ [1,2] := by intro e;have := u.wide;unfold len at this;rw [e] at this;contradiction
  rw [Primitive,if_neg h]
  constructor
  · rintro ⟨p,w,z,b,y⟩
    have g := (scan_iff z).mp b
    rw [direct_short g.1] at y
    exact ⟨_,g,y⟩
  rintro ⟨p,k,f⟩
  obtain ⟨w,z,_⟩ := k.1
  exact ⟨_,_,z,k.scan z,by rw [direct_short k.1];exact f⟩

theorem primitive_iff (u : Strong t) (q : Relative t) : Primitive t s ↔ Generated s ∧ rank s = rank t :=
  (primitive_crown u).trans (crown_iff u q)

theorem primitive_total (u : Strong t) (q : Relative t) : ∃! s, Primitive t s := by
  refine ⟨_,(primitive_crown u).mpr (crown_normal u q),?_⟩
  exact fun _ f => ((normal_iff _ _).mpr ((primitive_iff u q).mp f)).symm

theorem primitive_sound (u : t.val = [1,2] ∨ Strong t) (q : Relative t) (f : Primitive t s) :
    Generated s ∧ rank s = rank t := by
  rcases u with h|h
  · rw [Primitive,if_pos h] at f;subst s
    have e : t = (OmegaY.PTO.root 0).val := Subtype.ext h
    exact ⟨e.symm ▸ (OmegaY.PTO.root 0).property,rfl⟩
  exact (primitive_iff h q).mp f

theorem primitive_exists (u : t.val = [1,2] ∨ Strong t) (q : Relative t) : ∃! s, Primitive t s := by
  rcases u with h|h
  · simp only [Primitive,h,if_true];exact ⟨_,rfl,fun _ e => e⟩
  exact primitive_total h q

theorem primitive_order (u : Strong t) (q : Relative t) (h : Strong v) (g : Relative v)
    (f : Primitive t s) (b : Primitive v r) : Dynamics.Lex s r ↔ Dynamics.Lex t v := by
  rw [←(normal_iff _ _).mpr ((primitive_iff u q).mp f),←(normal_iff _ _).mpr ((primitive_iff h g).mp b)]
  exact normal_order u.toThin q h.toThin g

theorem primitive_inverse (e : Epsilon s) :
    DirectStrong s t ↔ Strong t ∧ Relative t ∧ Primitive t s := by
  rw [direct_strong e,strong_iff e]
  exact and_congr_right fun u => and_congr_right fun q => (normal_iff t s).trans (primitive_iff u q).symm
end R5Z.Letter
