import R5SeriesSingleRun

/-! 在原始数据上合并两个保秩的部分互译程序。 -/
set_option autoImplicit false
namespace R5Translator
open R5Series
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)

/-- 只按秩说明两边属于同一对标准式。 -/
def EqualRank (s : List ℕ) (t : BTBMS.Forest) : Prop :=
  ∃ x : GeneratedExpr, ∃ y : Cut, x.val.val = s ∧ y.val.val = t ∧ rho x = R y

theorem EqualRank.identify {s s' : List ℕ} {t t' : BTBMS.Forest}
    (p : EqualRank s t) (q : EqualRank s' t') : s = s' ↔ t = t' := by
  obtain ⟨x,y,rfl,rfl,a⟩ := p
  obtain ⟨u,v,rfl,rfl,b⟩ := q
  have xy := image R5WEquality.iso a
  have uv := image R5WEquality.iso b
  constructor
  · intro e
    have eq : x = u := Subtype.ext (Subtype.ext e)
    rw [← xy,← uv,eq]
  · intro e
    have eq : y = v := Subtype.ext (Subtype.ext e)
    have xu : x = u := R5WEquality.iso.injective (xy.trans (eq.trans uv.symm))
    rw [xu]

/-- 第一个程序成功时无需运行第二个。 -/
def prefer {α β : Type} (f g : α → Option β) (x : α) : Option β :=
  match f x with
  | some y => some y
  | none => g x

theorem prefer_iff {α β : Type} {f g : α → Option β} {x : α} {y : β}
    (same : ∀ z, f x = some z → g x = some y → z = y) :
    prefer f g x = some y ↔ f x = some y ∨ g x = some y := by
  unfold prefer
  cases e : f x with
  | none => simp
  | some z =>
    simp only [Option.some.injEq]
    exact ⟨Or.inl,fun h => h.elim id (same z e)⟩

theorem program_rank {s : List ℕ} {t : BTBMS.Forest}
    (h : Program.toOrdinary s = some t) : EqualRank s t := by
  obtain ⟨a,rfl,rfl⟩ := (Program.graph s t).mp h
  exact ⟨Program.Y a,Program.B a,Program.weak_val a,Program.ordinary_val a,Program.ranks a⟩

theorem single_rank {s : List ℕ} {t : BTBMS.Forest}
    (h : Single.toOrdinary s = some t) : EqualRank s t := by
  obtain ⟨k,a,rfl,rfl⟩ := (Single.graph s t).mp h
  exact ⟨Single.y k a,Single.b k a,Single.y_eq k a,Single.b_eq k a,Single.rank_pair k a⟩

def toOrdinary := prefer Program.toOrdinary Single.toOrdinary
def toWeak := prefer Program.toWeak Single.toWeak

theorem forward (s : List ℕ) (t : BTBMS.Forest) : toOrdinary s = some t ↔
    Program.toOrdinary s = some t ∨ Single.toOrdinary s = some t :=
  prefer_iff fun _ p q => ((program_rank p).identify (single_rank q)).mp rfl

theorem backward (s : List ℕ) (t : BTBMS.Forest) : toWeak t = some s ↔
    Program.toWeak t = some s ∨ Single.toWeak t = some s := by
  apply prefer_iff
  intro z p q
  exact ((program_rank ((Program.inverse z t).mpr p)).identify
    (single_rank ((Single.inverse s t).mpr q))).mpr rfl

theorem inverse (s : List ℕ) (t : BTBMS.Forest) : toOrdinary s = some t ↔ toWeak t = some s := by
  rw [forward,backward,Program.inverse,Single.inverse]

theorem graph (s : List ℕ) (t : BTBMS.Forest) : toOrdinary s = some t ↔
    (∃ a, s = Program.weak a ∧ t = Program.ordinary a) ∨
      (∃ k a, s = Single.weak k a ∧ t = Single.ordinary k a) := by
  rw [forward,Program.graph,Single.graph]

theorem translated {s : List ℕ} {t : BTBMS.Forest} (h : toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ y : Cut, x.val.val = s ∧ y.val.val = t ∧ rho x = R y ∧
      ∀ f : Before ≃r below, f x = y ∧ f.symm y = x := by
  obtain ⟨x,y,hs,ht,r⟩ := ((forward s t).mp h).elim program_rank single_rank
  refine ⟨x,y,hs,ht,r,fun f => ⟨image f r,?_⟩⟩
  rw [← image f r,RelIso.symm_apply_apply]

end R5Translator
