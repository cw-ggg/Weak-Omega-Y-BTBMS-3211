import R5SeriesClip

/-! 单向实秩比较中的良基归纳与双头归约。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child Live rank_limit smaller)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Layer (EndPoint Points After)
open Grid (H GH)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {e r x n a i j k d m v : ℕ} {h g : Addr} {f : ℕ → ℕ}
  {u : Family} {δ : Bool} {P : Points} {cs : List TBMS.Native.Column} {y : Cut}

def Sound (δ : Bool) (A : Table) := ∀ {P : Points} {cs : List TBMS.Native.Column} {y : Cut},
  Trace δ A cs P → (code y).columns = cs → Rel δ (wt 2 A) (R y)

def Smaller (δ : Bool) (A : Table) := ∀ {B}, wt 2 B < wt 2 A → Sound δ B

theorem Rel.lim {f g : ℕ → Ordinal.{0}} (h : ∀ n, Rel δ (f n) (g n)) :
    Rel δ (⨆ n, f n) (⨆ n, g n) := by
  cases δ
  · exact Ordinal.iSup_le fun n => (show g n ≤ f n from h n).trans (Ordinal.le_iSup _ n)
  exact Ordinal.iSup_le fun n => (show f n ≤ g n from h n).trans (Ordinal.le_iSup _ n)

theorem Rel.mul {a b c d : Ordinal.{0}} (q : Rel δ a b) (l : Rel δ c d) :
    Rel δ (a * ω ^ c) (b * ω ^ d) := by
  cases δ <;> simp only [Rel,if_true,Bool.false_eq_true,if_false] at * <;> gcongr <;> exact omega0_pos

theorem Rel.eq {a b : Ordinal.{0}} (e : a = b) : Rel δ a b := by subst b;cases δ <;> exact le_refl _

theorem Trace.agree (t : Trace δ A cs P) (p : (code y).columns = cs) : Ready (code y).columns :=
  Trace.ready (P:=P) (A:=A) (δ:=δ) (by rw [p];exact t)

theorem Trace.num (t : Trace δ A cs P) (p : P i j) : 2 ≤ i ∧ (i = 2 ↔ j = 0) := by
  rcases (t.info p).2.2 with ⟨rfl,rfl⟩|⟨l,u,_⟩ <;> omega

theorem link (t : Trace δ (A.take e) cs P) (p : EndPoint A e r) : Linked A 2 e := by
  intro i l u
  exact (take_bit.mp (t.chain l (lt_min u (u.trans p.mark.bound)))).2

theorem bare_solve (w : A.n = e+1) (c : Cross A 2 1) (t : Trace δ (A.take e) cs P)
    (p : EndPoint A e 2) (eq : (code y).columns = cs ++ [Grid.dbl 0 0]) (h : Smaller δ A) :
    Rel δ (wt 2 A) (R y) := by
  have f := R4Prefix.columns (R5PointAnchor.gen y) (y:=TBMS.Native.Expr.ofColumns cs)
    (by rw [eq,TBMSY.Band.list_columns];exact List.prefix_append _ _)
  obtain ⟨x,q,_⟩ := R5PointAnchor.of_path f
  have b : (code x).columns = cs := by rw [q,TBMSY.Band.list_columns]
  have v := t.agree b
  have s := h (wt_take p.mark.left.le p.mark.bound) t b
  have o : code y = (code x).snoc R5PointAnchor.duo := by
    apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,b];rfl
  have l : Live (code y) := ⟨_,_,_,_,o⟩
  rw [wt_limit p.mark w le_rfl,rank_limit l]
  apply Rel.lim
  intro n
  induction n with
  | zero => rw [term_zero,R5PointAnchor.double_zero o v];exact s
  | succ n ih =>
    have z {g i} (a : 2 ≤ i) : p.mark.down g i e ↔ g = G ∧ i = 2 := by
      constructor
      · intro u;exact ⟨(p.bound a u).1,(p.bound a u).2.antisymm a⟩
      rintro ⟨rfl,rfl⟩;exact p.site
    rw [R5PointAnchor.double_step o v,wt_tower p.mark (by decide) c (link t p) z]
    exact s.mul ih

theorem adjust (w : A.n = e+1) (c : Cross A 2 1) (s : Mark δ A e 2 f 2 u)
    (p : A.Peak e H 2) (l : 2 ≤ (u 0).1) :
    ∃ B, B.n = e+1 ∧ Cross B 2 1 ∧ B.take e = A.take e ∧ wt 2 B ≤ wt 2 A ∧
      EndPoint B e (u 0).1 ∧ (δ = true → B = A) := by
  have z := s.reaches (by decide : 0 < 2) (by decide)
  rw [s.lines.zero] at z
  cases δ with
  | false =>
    obtain ⟨B,t,b,k,m,y⟩ := clip w c p l z
    exact ⟨B,t,b,k,m,y,by simp⟩
  | true =>
    refine ⟨A,w,c,rfl,le_rfl,⟨p,l,(p.right_iff l).mpr ⟨z,GH⟩,?_⟩,fun _ => rfl⟩
    intro g i h v
    obtain ⟨o,y⟩ := (p.right_iff h).mp v
    obtain rfl := (Grid.dichotomy c p.left.le o y.le).resolve_right y.ne
    exact ⟨rfl,s.nearest rfl (by decide : 0 < 2) (by decide) (by rw [s.lines.zero];exact o)⟩

end
end R5Series.Rows
