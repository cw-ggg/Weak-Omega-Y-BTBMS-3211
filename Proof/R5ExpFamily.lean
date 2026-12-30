import R5ExpBack

/-! 指数有两项的严格新增点族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Exponents
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open R5Global.Power (sample startCap tag Window liftY)
open BTBMS (Forest)
variable (g : Translation) {p : Data}

def examplePair (K n : ℕ) : Data := put (startCap K n) (sample K 0)

theorem form (K n : ℕ) : (examplePair K n).1 =
    [1,K+4,2,K+6] ++ List.replicate n 3 ++ [2,K+6] := by
  change (sample K n).1 ++ (sample K 0).1.drop 2 = _
  rw [Power.form,Power.form];rfl

theorem fits (K n : ℕ) : Fits (startCap K n).1 (sample K 0).1 := by
  have d : tag (startCap K n).1 = K := by rw [Power.before];simp [tag]
  refine ⟨Power.can _ _,?_,?_⟩
  · rw [d]
    exact (Power.sound (p:=stamp K) (stamp_rank _) (stamp_window _)).2
  change (sample K 0).1 < (sample K n).1 ++ [3]
  rw [Power.form,Power.form,List.append_assoc,List.replicate_zero]
  apply List.Lex.append_left
  cases n with
  | zero => exact .nil
  | succ n => rw [List.replicate_succ];exact .nil

theorem base_family (K n : ℕ) : Range g (startCap K n) := by
  induction n with
  | zero => exact seed g K
  | succ n ih => exact .cap ih (Power.can K n).1

theorem family (K n : ℕ) : Range g (examplePair K n) :=
  .put (base_family g K n) (lift g (seed g K) (Power.seed_window K)) (fits K n)

theorem removed (K n : ℕ) : Power.Narrow (examplePair K n).1 ∧ Band (examplePair K n).1 := by
  have a := Power.rank _ (Power.preRange K n)
  have b := Power.rank _ (Power.family K 0)
  have h := (sound a b (fits K n)).2.1.1
  have v : 2 ∈ (examplePair K n).1.drop 3 := by
    rw [form,List.append_assoc];change 2 ∈ (K+6) :: (List.replicate n 3 ++ [2,K+6]);simp
  refine ⟨⟨⟨h,?_,?_⟩,?_⟩,band_put a b (fits K n)⟩
  · intro e;rw [e] at v;contradiction
  · intro t e
    have f := congrArg List.getLast? e
    rw [form,List.getLast?_append,List.getLast?_append] at f;simp at f
  intro e
  obtain ⟨s,_,w,_⟩ := rank nil (family nil K n)
  rw [← w] at e v
  exact ((Level.global s).mp e).2.2 v

theorem skip (K n : ℕ) : Power.Skip (examplePair K (2*n+1)).1 := by
  rw [form,List.replicate_succ]
  exact ⟨⟨n+1,by simp;omega⟩,rfl⟩

theorem absent (K n : ℕ) : ¬ Power.Domain Combined.source (examplePair K (2*n+1)) := by
  intro h
  have c := (removed K (2*n+1)).1
  have e := Power.only _ h c
  exact Power.avoid (skip K n) c.1 (Closure.old Combined.source e)

theorem result (K n : ℕ) : let p := examplePair K n
    (run g).toOrdinary p.1 = some p.2 ∧ (run g).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 :=
  pair _ (power _ (family g K n))

theorem new_pairs (K n : ℕ) : let p := examplePair K (2*n+1)
    (run g).toOrdinary p.1 = some p.2 ∧ (run g).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 ∧
      Power.sums.toOrdinary p.1 = none ∧ Power.sums.toWeak p.2 = none := by
  let p := examplePair K (2*n+1)
  obtain ⟨a,b,r⟩ := result g K (2*n+1)
  have no : ¬ Power.Domain Combined.source p := absent K n
  refine ⟨a,b,r,?_,?_⟩
  · by_contra e
    obtain ⟨x,d⟩ := Option.ne_none_iff_exists'.mp e
    have v : p.2 = x := (r.identify (Power.sums.sound d)).mp rfl
    exact no ((Power.graph _ p.1 p.2).mp (by rw [v];exact d))
  by_contra e
  obtain ⟨s,d⟩ := Option.ne_none_iff_exists'.mp e
  have z := (Power.sums.inverse _ _).mpr d
  have v : p.1 = s := (r.identify (Power.sums.sound z)).mpr rfl
  exact no ((Power.graph _ p.1 p.2).mp (by rw [v];exact z))

theorem proper : {p | Power.Domain Combined.source p} ⊂ {p | Domain Combined.source p} :=
  ⟨fun _ h => extend _ h,fun h => absent 0 0 (h (power _ (family _ 0 (2*0+1))))⟩

theorem strict : {s | Rest s} ⊂ {s | Power.Narrow s} := by
  refine ⟨fun _ h => narrower h,fun h => ?_⟩
  exact (h (removed 0 0).1).2.1 (removed 0 0).2

theorem strictB : {x | RestB x} ⊂ {x | Power.NarrowB x} := by
  constructor
  · intro x v
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    exact (Power.narrow_iff e).mp (narrower ((rest_iff e).mpr v))
  intro h
  obtain ⟨s,x,w,_,r⟩ := rank nil (family nil 0 0)
  have c := removed 0 0
  rw [← w] at c
  exact ((rest_iff r).mpr (h ((Power.narrow_iff r).mp c.1))).2.1 c.2

def sums := run Combined.source

end R5Global.Exponents
