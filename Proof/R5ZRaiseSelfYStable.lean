import R5ZStableY
import R5ZReletterY
import R5ZCantorReindex
import R5ZRaiseJointY

/-! 普通叶保序换名与自有表自返。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZStableY
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Letter (Word Blocks)
variable {w z d : Word} {f : Word → Option Word}

theorem on_support (a : RealHead w) (k : Increasing Y.score Y.score (Used w f))
    (e : rename f w = some z) : Queries.On Y Y f (supportLeaves w) := by
  constructor
  · intro x m
    obtain ⟨y,h⟩ := rename_defined.mp ⟨_,e⟩ x m
    have p := (word_ready.valid (native_names a.1)).fixed x m
    exact ⟨p,_,h,k.fixed ⟨m,h⟩ p⟩
  exact fun _ m _ n l _ _ p q => (k.lt ⟨m,p⟩ ⟨n,q⟩).mp l

theorem rename_test (a : RealHead w) (k : Increasing Y.score Y.score (Used w f))
    (e : rename f w = some z) : RealHead z ∧ stable w = stable z ∧ visible w = visible z ∧
    bit w = bit z ∧ rank w = rank z := by
  obtain ⟨r,v,b,t,s⟩ := renamed_rank a k e
  exact ⟨r,s.symm,v.symm,b.symm,t.symm⟩

theorem compress_natural (a : RealHead w) (k : Increasing Y.score Y.score (Used w f))
    (e : rename f w = some z) : compress w = compress z := by
  have r := (rename_test a k e).1
  obtain ⟨d,h,_⟩ := compressed r.1
  rw [h]
  have v := word_ready.valid (native_names r.1)
  exact R5ZReletterY.compose a (on_support a k e) e (Queries.Reletter.indexed words_ok v) h
    (fun _ m => Queries.Reletter.same_index v (aligned a.1 k e) m words)

theorem stable_run (a : RealHead w) (s : stable w = true) :
    (book w).high = [] ∧ (book w).old = supportLeaves w ∧
    ∃ d, compress w = some d ∧ promote w = some (book w,[d]) ∧ RealHead d ∧
      stable d = true ∧ visible d = visible w ∧ bit d = bit w ∧ rank d = rank w ∧
      rename (words.high (supportLeaves w)) d = some w := by
  obtain ⟨l,o,d,c,p⟩ := self_of_stable a s
  obtain ⟨r,v,b,t,g⟩ := renamed_rank a (lower_increasing a.1) c
  obtain ⟨_,h,_,_,_,_,u⟩ := compressed a.1
  obtain rfl := Option.some.inj (h.symm.trans c)
  exact ⟨l,o,_,c,p,r,g.trans s,v,b,t,u⟩

theorem self_iff (a : RealHead w) : stable w = true ↔
    ∃ d, compress w = some d ∧ promote w = some (book w,[d]) ∧
      rename (words.high (supportLeaves w)) d = some w := by
  constructor
  · intro s
    obtain ⟨_,_,d,c,p,_,_,_,_,_,u⟩ := stable_run a s
    exact ⟨_,c,p,u⟩
  rintro ⟨_,c,p,_⟩;exact (stable_compress a).mpr ⟨_,c,p⟩

theorem test_iff (a : RealHead w) : stable w = true ↔
    promote w = (compress w).map (fun d => (book w,[d])) := by
  rw [stable_compress a]
  obtain ⟨_,c,_⟩ := compressed a.1
  simp only [c,Option.some.injEq,Option.map_some,exists_eq_left']

end R5ZRaiseSelfY
