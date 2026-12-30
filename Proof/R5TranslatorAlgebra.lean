import R5TranslatorReduce

/-! 全双裸头、混合代换及区间幂式、有限和与后继的统一程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Translator
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
open R5Series.Figure R5Series.Figure.Nest
open BTBMS (Forest)
variable {K j : ℕ} {p : Data} {s : List ℕ} {x : Forest}

theorem Translation.assoc (f g h : Translation) : (f.merge g).merge h = f.merge (g.merge h) := by
  have a : ((f.merge g).merge h).toOrdinary = (f.merge (g.merge h)).toOrdinary := by
    funext s;apply Option.ext;intro t
    simp only [merge_iff,or_assoc]
  have b : ((f.merge g).merge h).toWeak = (f.merge (g.merge h)).toWeak := by
    funext t;apply Option.ext;intro s
    simp only [merge_symm_iff,or_assoc]
  exact (show ∀ p q : Translation, p.toOrdinary = q.toOrdinary → p.toWeak = q.toWeak → p = q by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl;rfl) _ _ a b

def algebra := R5Global.Power.run Closure.core

def fallback := (stems.merge peaks).merge R5Global.nil

theorem algebra_graph (s : List ℕ) (x : Forest) : algebra.toOrdinary s = some x ↔
    R5Global.Power.Domain Closure.core (s,x) := R5Global.Power.graph _ _ _

theorem algebra_inverse (s : List ℕ) (x : Forest) : algebra.toOrdinary s = some x ↔
    algebra.toWeak x = some s := algebra.inverse s x

theorem algebra_translated (h : algebra.toOrdinary s = some x) :
    ∃ y : GeneratedExpr, ∃ z : Cut, y.val.val = s ∧ z.val.val = x ∧ rho y = R z ∧
      ∀ i : Before ≃r below, i y = z ∧ i.symm z = y := algebra.translated _ _ h

theorem wider (h : wide.toOrdinary p.1 = some p.2) : Succeeds algebra p :=
  R5Global.Power.pair _ (R5Global.Power.power _ (Closure.fromWide h))

theorem previous (h : extended.toOrdinary p.1 = some p.2) : Succeeds algebra p := wider (keeps h)

theorem inherited (h : R5Global.Power.sums.toOrdinary p.1 = some p.2) : Succeeds algebra p := by
  apply R5Global.Power.pair
  exact Closure.mono Closure.includes ((R5Global.Power.graph _ _ _).mp h)

theorem all_doubles (a : Good K p) : Succeeds algebra p :=
  wider ((wide_graph _).mpr (.inl ⟨_,a⟩))

theorem all_stems (a : Floor.Full p) : Succeeds algebra p :=
  wider ((wide_graph _).mpr (.inr (.inl a)))

theorem optimal (b : Last j p) (m n : ℕ) : Covered algebra (source j p) m n ↔ n ≤ m+1 := by
  refine ⟨necessary b _,fun h u v => ?_⟩
  have a := all_stems (.inl ⟨_,(interval b m u (v.trans h)).2.1⟩)
  exact ⟨a.1,a.2.1⟩

theorem correct (b : Last j p) (m : ℕ) :
    let q := track (source j p) (m :: List.replicate (m+2) 0)
    let t := Floor.single (cut p j)
    q.1 = t.1 ∧ t.2 < q.2 ∧ algebra.toOrdinary q.1 = some t.2 ∧ algebra.toWeak t.2 = some q.1 ∧
      EqualRank q.1 t.2 ∧ ¬ EqualRank q.1 q.2 := by
  obtain ⟨a,h,v,_,_,e⟩ := Floor.correction b m
  have f := all_stems (p:=((track (source j p) (m :: List.replicate (m+2) 0)).1,
    (Floor.single (cut p j)).2)) ((Floor.full_graph _ _).mp v)
  exact ⟨a,h,f.1,f.2.1,f.2.2,e⟩

theorem total : R5Global.Total algebra ↔
    ∀ a : GeneratedExpr, Reduce.left a.val.val → ∃ x, fallback.toOrdinary a.val.val = some x := by
  rw [algebra,Closure.core,wide,Translation.assoc,Reduce.remove];rfl

theorem total_back : R5Global.Total algebra ↔
    ∀ b : Cut, Reduce.right b.val.val → ∃ s, fallback.toWeak b.val.val = some s := by
  rw [algebra,Closure.core,wide,Translation.assoc,Reduce.remove_back];rfl

end R5Translator
