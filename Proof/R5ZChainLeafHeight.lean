import R5ZChainHZY

/-! 在真实普通末头中展开带宿主的独立高度。不要求外层壳为空。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.HZY.Height
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5WReselectReview (Cut)
open R5PointAnchor (code child Live Spine)
open R5Series (Exit)
open R5TriProbe (R)
noncomputable section
variable {x y z : Cut} {b : Expr} {c : Column} {r i : ℕ}

def J (d : ℕ) (x : Cut) := (Exit.mk d).word (code x)

def put (b : Expr) (c : Column) (r : ℕ) (x : Cut) :=
  b.snoc (c.snoc r (J (b.columns.length+1) x))

theorem shift (x : Cut) (m : ℕ) {k d : ℕ} (l : k ≤ d) : raise k m (J d x) = J (d+m) x :=
  R5Series.Socket.shift_word l m _

theorem positive {a : Expr} {k t : ℕ} {s : Stack} (o : OK s k t a) {p : Focus}
    (e : locate i a = some p) : 0 < p.root := by
  induction o generalizing p i with
  | nil => simp [locate] at e
  | @snoc _ _ _ a c _ _ f _ _ sub =>
    cases c with
    | nil => simp [locate] at e
    | snoc u v h =>
      have m : (v,h) ∈ (u.snoc v h).entries := by simp [Column.entries]
      rw [locate] at e
      split at e
      · next q g => obtain rfl := Option.some.inj e;change 0 < q.root;exact sub _ m g
      obtain rfl := Option.some.inj e;exact (f _ m).1

theorem located {a : Expr} {k t : ℕ} {s : Stack} (o : OK s k t a) (g : Spine a) (ne : a ≠ .nil) (d : ℕ) :
    ∃ p, locate d ((Exit.mk d).word a) = some p ∧ d < p.root ∧
      ¬ (p.special = true ∧ p.level = 0) := by
  cases g with
  | nil => contradiction
  | @active a c v h sp =>
    cases o with
    | snoc _ _ f z =>
      have m : (v,h) ∈ (c.snoc v h).entries := by simp [Column.entries]
      have u : 0 < v := (f _ m).1
      rw [Exit.word,Exit.column,locate,Exit.cols,List.length_map,
        show d+a.columns.length+1 = a.columns.length+1+d by omega,
        Exit.locate_eq _ sp (Nat.succ_pos _)]
      cases e : locate (a.columns.length+1) h with
      | none =>
        refine ⟨_,rfl,by dsimp;omega,?_⟩
        simp [u.ne']
      | some p =>
        have l := positive (z _ m) e
        refine ⟨_,rfl,?_,by simp [above]⟩
        change d < p.root+d;omega

theorem live (v : Live (code x)) (n : ℕ) :
    Raw.fs (put b c r x) n = some (put b c r (child x n)) := by
  have o := generated_ok (R5PointAnchor.gen x)
  have sp : Spine (code x) := R5PointAnchor.spine_std x.val.property
    (R5PointAnchor.live_std v).1 (R5PointAnchor.live_std v).2
  let d := b.columns.length+1
  obtain ⟨p,e,f,h⟩ := located o sp v.ne d
  have run' := (Exit.mk d).run_eq sp (Exit.ok_good o) (i:=d) (a:=.nil) (k:=0) (by simp [Expr.columns])
    v.ne (R5PointAnchor.fs x n)
  have m (t : Expr) : Expr.nil.append t = t := by apply cols_inj;simp [Expr.columns_append,Expr.columns]
  rw [m,m] at run'
  rw [put,Raw.fs,run,Nat.zero_add,J,e]
  simp only [if_neg h]
  rw [if_pos (Or.inr f),run']
  rfl

theorem split {u : Expr} (e : code x = u.snoc .nil) (n : ℕ) :
    Raw.fs (put b c r x) n = some (b.snoc (TBMS.Floor.refine c r
      (List.replicate (if c = .nil then n+1 else n) (J (b.columns.length+1) (child x 0))))) := by
  rw [put,J,e,Exit.word,Exit.column,Exit.z,Raw.fs,run,Nat.zero_add]
  rw [show R5PointAnchor.bare (b.columns.length+1) = TBMSY.BTBMS.marker (b.columns.length+1) from rfl,
    locate_marker _ (Nat.succ_pos _),J,R5PointAnchor.drop _ e]
  simp [Raw.dropLast]
end
end R5ZChain.HZY.Height
