import R5ExpTierBack

/-! 换种子给出的第二个严格新增无穷族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global.Exponents.Tier
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open R5Global.Power (sample startCap tag Window liftY Can low)
variable (g : Translation) {p : Data}

def examplePair (K n : ℕ) := move (sample K n)

theorem form (K n : ℕ) : (examplePair K n).1 = [1,K+5,2,K+6] ++ List.replicate n 3 := by
  change changeY (tag (sample K n).1+1) (sample K n).1 = _
  rw [Power.form];simp [changeY,low,tag]

theorem valid (K n : ℕ) : Can (sample K n).1 := by
  have h := (Power.sound (Power.rank _ (Power.preRange K n)) (Power.can K n)).2
  have k : tag (sample K n).1 = tag (startCap K n).1 := by rw [Power.form,Power.before];simp [tag]
  unfold Can;rw [k];exact h

theorem family (K n : ℕ) : Range g (examplePair K n) := by
  have h := Exponents.lift g (base_family g K n) (Power.can K n)
  exact .move (inherit_range g h) (valid K n)

theorem skip (K n : ℕ) : Power.Skip (examplePair K (2*n+1)).1 := by
  rw [form,List.replicate_succ];exact ⟨⟨n,by simp;omega⟩,rfl⟩

theorem removed (K n : ℕ) : Exponents.Rest (examplePair K (2*n+1)).1 ∧
    Lower (examplePair K (2*n+1)).1 := by
  have l := moved (Power.rank _ (Power.family K (2*n+1))) (valid K _)
  change Lower (examplePair K (2*n+1)).1 at l
  have d : tag (examplePair K (2*n+1)).1 = K+1 := by rw [form];simp [tag]
  refine ⟨⟨⟨l.1.1,?_,?_⟩,?_,?_⟩,l⟩
  · rw [form];simp
  · intro t e
    have u := congrArg List.getLast? e
    rw [form,List.replicate_succ',← List.append_assoc,List.getLast?_append,List.getLast?_append] at u
    simp at u
  · intro b
    have u := b.2
    rw [d,form] at u
    exact u.not_gt (.cons (.cons (.cons (.rel (show K+6 < K+7 by omega)))))
  rw [d,form];simp [low]

theorem absent (K n : ℕ) : ¬ Exponents.Domain Combined.source (examplePair K (2*n+1)) := by
  intro h
  have c := (removed K n).1
  have e := Exponents.necessary _ h c
  exact Power.avoid (skip K n) c.1 (Closure.old Combined.source e)
theorem result (K n : ℕ) : let p := examplePair K n
    (run g).toOrdinary p.1 = some p.2 ∧ (run g).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 :=
  pair _ (power _ (family g K n))

theorem new_pairs (K n : ℕ) : let p := examplePair K (2*n+1)
    (run g).toOrdinary p.1 = some p.2 ∧ (run g).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 ∧
      Exponents.sums.toOrdinary p.1 = none ∧ Exponents.sums.toWeak p.2 = none := by
  let p := examplePair K (2*n+1)
  obtain ⟨a,b,r⟩ := result g K (2*n+1)
  have no : ¬ Exponents.Domain Combined.source p := absent K n
  refine ⟨a,b,r,?_,?_⟩
  · by_contra e
    obtain ⟨x,d⟩ := Option.ne_none_iff_exists'.mp e
    have v : p.2 = x := (r.identify (Exponents.sums.sound d)).mp rfl
    exact no ((Exponents.graph _ p.1 p.2).mp (by rw [v];exact d))
  by_contra e
  obtain ⟨s,d⟩ := Option.ne_none_iff_exists'.mp e
  have z := (Exponents.sums.inverse _ _).mpr d
  have v : p.1 = s := (r.identify (Exponents.sums.sound z)).mpr rfl
  exact no ((Exponents.graph _ p.1 p.2).mp (by rw [v];exact z))

theorem proper : {p | Exponents.Domain Combined.source p} ⊂ {p | Domain Combined.source p} :=
  ⟨fun _ h => extend _ h,fun h => absent 0 0 (h (power _ (family _ 0 (2*0+1))))⟩

theorem strict : {s | Rest s} ⊂ {s | Exponents.Rest s} := by
  refine ⟨fun _ h => h.1,fun h => ?_⟩
  exact (h (removed 0 0).1).2 (removed 0 0).2

theorem strictB : {x | RestB x} ⊂ {x | Exponents.RestB x} := by
  refine ⟨fun _ h => h.1,fun h => ?_⟩
  obtain ⟨s,x,w,_,r⟩ := rank nil (family nil 0 (2*0+1))
  have c := removed 0 0
  rw [← w] at c
  exact (h ((Exponents.rest_iff r).mp c.1)).2 ((lower_iff r).mp c.2)

def sums := run Combined.source

end R5Global.Exponents.Tier
