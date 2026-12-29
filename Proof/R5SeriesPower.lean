import R5SeriesAdd

/-! 外根和内根的底行挂接。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table Ordinal
open OneY.Normalization (push)
open scoped Ordinal
noncomputable section
variable {A B : Table} {d e x a n i j : ℕ} {h g : Addr}

def Attached (A : Table) (d e : ℕ) :=
  ∀ ⦃h i j⦄, d ≤ i → i < e → e ≤ j → j < A.n → (A h i j ↔ h = G ∧ i = d)

theorem wt_power (c : Cross A d 1) (l : d < e) (z : Attached A d e) :
    wt d A = wt d (A.take e) * ω ^ wt e A := by
  induction A using (wf e).induction with
  | h A ih =>
    rcases le_or_gt A.n e with y|y
    · rw [take_long y,wt_empty y,opow_zero,mul_one]
    obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt y))
    have xe : e ≤ x := by omega
    rcases active_or A e x with b|⟨g,i,s,t⟩
    · have p : A.Peak x G d := by
        refine ⟨(z le_rfl l xe (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro h i t
        rcases lt_or_ge i d with v|v
        · exact ⟨(c v (l.le.trans xe) t).1.le,fun _ => v.le⟩
        rcases lt_or_ge i e with u|u
        · obtain ⟨rfl,rfl⟩ := (z v u xe (bound t)).mp t
          exact ⟨le_rfl,fun _ => le_rfl⟩
        exact (b u t).elim
      have r : Attached (A.take x) d e := by
        intro h i j s u m t
        rw [take_n] at t
        rw [take_bit,and_iff_right (lt_min_iff.mp t).1]
        exact z s u m (lt_min_iff.mp t).2
      rw [wt_single p w c,wt_blank w xe b,ih _ (.take w xe) (c.take x) r,
        take_take _ xe,opow_succ,mul_assoc]
    obtain ⟨h,a,p⟩ := (split_last A x).resolve_left (fun b => b t)
    have ae : e ≤ a := by
      by_contra! r
      have v := c.active p (l.le.trans s) t
      have eq := ((z v r xe p.bound).mp p.bit).1
      exact (p.above t (r.trans_le s)).not_ge (eq.trans_le (minG t))
    have pos := wt_pos (A:=A.take e) (d:=d) (by rw [take_n]; omega)
    rw [wt_limit p w (l.le.trans ae),wt_limit p w ae,
      (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
      (isNormal_mul_right pos).map_iSup bddAbove_of_small]
    apply congrArg iSup
    funext n
    have q : Attached (term p n) d e := by
      intro g i j v k m b
      obtain ⟨r,u,t',a'⟩ := inherited p ae m (b.trans_eq (term_n p n))
      exact (a' k).trans (z v k u (t'.trans p.bound))
    rw [ih _ (term_step p w ae n) (c.next p (l.le.trans ae) n) q,term_cut p n xe]

def Linked (A : Table) (a x : ℕ) := ∀ ⦃i⦄, a < i → i < x → A G a i

theorem links (p : A.Peak x h a) (l : 0 < a) (s : p.down G a x)
    (u : Linked A a x) (n : ℕ) : Linked (term p n) a (term p n).n := by
  induction n with
  | zero =>
    intro i y t
    simp only [term_n,border,zero_mul,add_zero] at t
    exact (term_pre p 0 t).mpr (u y t)
  | succ n ih =>
    intro i y t
    have ax := p.left
    rcases lt_or_ge i x with b|b
    · exact (term_pre p _ b).mpr (u y b)
    have first : term p (n+1) G a x := take_bit.mpr
      ⟨b.trans_lt ((term_n p _ ) ▸ t), ((tiles p _).start (Nat.lt_succ_self _)).mpr s⟩
    rcases b.eq_or_lt with rfl|b
    · exact first
    have eq : push a (x-a) (i-(x-a)) = i := by rw [push_right (by omega)]; omega
    have k : i-(x-a) < (term p n).n := by
      rw [term_n,border,Nat.succ_mul] at t; rw [term_n,border];omega
    have z := (periodic p n).carry k (ih (by omega) k)
    rw [eq,push_at,Nat.add_sub_of_le ax.le,map_left (by exact (valid s)) (show G.size ≤ a from l)] at z
    exact Table.trans first z

theorem wt_tower (p : A.Peak x h a) (l : 0 < a) (c : Cross A a 1)
    (u : Linked A a x)
    (z : ∀ {g i}, a ≤ i → (p.down g i x ↔ g = G ∧ i = a)) (n : ℕ) :
    wt a (term p (n+1)) = wt a (A.take x) * ω ^ wt a (term p n) := by
  have connected := links p l ((z le_rfl).mpr ⟨rfl,rfl⟩) u (n+1)
  have v : Attached (term p (n+1)) a x := by
    intro g i j r t f b
    refine ⟨fun q => (z r).mp (first_link p f t q r),?_⟩
    rintro ⟨rfl,rfl⟩
    exact connected (p.left.trans_le f) b
  rw [wt_power (c.next p le_rfl _) p.left v,term_cut p _ le_rfl,
    shift_rank p n c (fun r t => ⟨((z r).mp t).1,l⟩)]

end
end R5Series
