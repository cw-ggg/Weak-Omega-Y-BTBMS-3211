import R5TranslatorFamilies

/-! 先读双裸头，再尝试混合代换、单头及原有各族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Translator
open R5Series.Figure R5Series.Figure.Nest
open BTBMS (Forest)
variable {K j : ℕ} {p : Data} {s : List ℕ} {x : Forest}

def wide := doubles.merge (stems.merge peaks)

def New (p : Data) := (Floor.Full p ∧ ¬ Common.Prior p) ∨ ((∃ K, Good K p) ∧ ¬ All.Old p)

theorem wide_graph (p : Data) : wide.toOrdinary p.1 = some p.2 ↔ (∃ K, Good K p) ∨ Floor.Full p ∨
    peaks.toOrdinary p.1 = some p.2 := by
  rw [wide,Translation.merge_iff,Translation.merge_iff,Floor.full_graph,
    show doubles.toOrdinary = All.toOrdinary from rfl,All.graph]

theorem wide_inverse (s : List ℕ) (x : Forest) :
    wide.toOrdinary s = some x ↔ wide.toWeak x = some s := wide.inverse s x

theorem keeps (e : extended.toOrdinary s = some x) : wide.toOrdinary s = some x := by
  apply (wide_graph (s,x)).mpr
  rcases (extended_iff s x).mp e with a|a
  · exact .inr (.inl (Common.prior_stems (.inl a)))
  exact .inr (.inr a)

theorem on_double (h : Good K p) : extended.toOrdinary p.1 = some p.2 → All.Old p := by
  intro e
  apply (All.common h).mp
  exact ((extended_iff _ _).mp e).elim (fun d => Common.prior_stems (.inl d)) (Common.fromPeaks h)

theorem new_iff (p : Data) : New p ↔ wide.toOrdinary p.1 = some p.2 ∧
    extended.toOrdinary p.1 ≠ some p.2 := by
  rw [wide_graph];constructor
  · rintro (⟨f,b⟩|⟨⟨k,a⟩,b⟩)
    · exact ⟨.inr (.inl f),fun e => b ((Common.onFull f).mp e)⟩
    exact ⟨.inl ⟨k,a⟩,fun e => b (on_double a e)⟩
  rintro ⟨h,b⟩
  have t (a : Floor.Full p) : New p := .inl ⟨a,fun v => b (Common.prior_extended v)⟩
  rcases h with a|f|e
  · by_cases o : All.Old p
    · exact t o.full
    exact .inr ⟨a,o⟩
  · exact t f
  exact (b ((extended_iff _ _).mpr (.inr e))).elim

def Succeeds (g : Translation) (p : Data) := g.toOrdinary p.1 = some p.2 ∧
  g.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

theorem success (g : Translation) (e : g.toOrdinary p.1 = some p.2) : Succeeds g p :=
  ⟨e,(g.inverse _ _).mp e,g.sound e⟩

theorem missing (g : Translation) (h : EqualRank p.1 p.2) (a : g.toOrdinary p.1 ≠ some p.2) :
    g.toOrdinary p.1 = none ∧ g.toWeak p.2 = none := by
  constructor
  · by_contra u
    obtain ⟨x,e⟩ := Option.ne_none_iff_exists'.mp u
    exact a (e.trans (congrArg some ((g.sound e).identify h |>.mp rfl)))
  by_contra u
  obtain ⟨s,e⟩ := Option.ne_none_iff_exists'.mp u
  have f := (g.inverse _ _).mpr e
  exact a ((g.inverse _ _).mpr (e.trans (congrArg some (((g.sound f).identify h).mpr rfl))))

theorem exact_new (p : Data) : New p ↔ Succeeds wide p ∧ extended.toOrdinary p.1 = none ∧
    extended.toWeak p.2 = none := by
  rw [new_iff]
  exact ⟨fun ⟨h,b⟩ => ⟨success wide h,missing extended (wide.sound h) b⟩,
    fun ⟨h,b,_⟩ => ⟨h.1,by rw [b];simp⟩⟩

theorem new_doubles (K j n : ℕ) :
    let q := All.sample (seed K (j+1)) n
    width q = 3+j+1+n+1 ∧ New q := by
  obtain ⟨w,h,_,_,a,_⟩ := All.new_pairs K j n
  exact ⟨w,.inr ⟨(All.graph _ _).mp h,fun t => by
    have d := (Floor.pair t.full).1;rw [a] at d;contradiction⟩⟩

theorem new_terminals (h : Floor.Added p) : New p := by
  obtain ⟨f,b⟩ := (Floor.exactly p).mpr h
  refine .inl ⟨f,?_⟩
  rintro (⟨k,a⟩|⟨k,rfl⟩|⟨k,m,rfl⟩)
  · exact b ⟨k,Block.of_inside a⟩
  · exact b ⟨k,.cap⟩
  exact b ⟨k,.row m⟩

end R5Translator
