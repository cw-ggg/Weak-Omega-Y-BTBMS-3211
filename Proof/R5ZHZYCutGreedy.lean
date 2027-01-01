import R5ZHZYCutLetters
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
theorem hit_iff (h : Read u s) (eq : E.columns[u]? = some (physical u s)) :
    Hop E v u p ↔ Hit s v p := by
  refine ⟨?_,fun l => ⟨_,h,eq,l⟩⟩
  rintro ⟨q,r,f,l⟩
  rwa [← unique r.good h.good (Option.some.inj (f.symm.trans eq))]

theorem Hit.lt (h : Hit s v p) (g : Good u s) : p < u := by
  obtain ⟨i,hi,rfl,_⟩ := h
  exact (g _ (List.getElem_mem hi)).1

theorem Hop.lt (h : Hop E v u p) : p < u := by
  obtain ⟨_,r,_,l⟩ := h
  exact l.lt r.good

theorem path_le (h : Path E v u p) : p ≤ u := by
  induction h with
  | refl => exact le_rfl
  | tail _ l ih => exact l.lt.le.trans ih

theorem weaken (h : Path E v u p) (l : r ≤ v) : Path E r u p := by
  refine Relation.ReflTransGen.mono ?_ _ _ h
  rintro i j ⟨s,rs,eq,k,hk,hp,hv⟩
  exact ⟨s,rs,eq,k,hk,hp,l.trans hv⟩

theorem bound_eq (s : Row) (i : ℕ) : bound s i = ν ((letters s).take i) := by
  rw [bound,price,letters,letters,List.map_take]

theorem bound_mono (s : Row) (l : i ≤ j) (h : j ≤ s.length) : bound s i ≤ bound s j := by
  have hl : j ≤ (letters s).length := by simpa [letters] using h
  rw [bound_eq,bound_eq,←raw_prefix_le_cursor_iff _ _ _ (l.trans hl)]
  exact l.trans ((raw_prefix_le_cursor_iff _ _ _ hl).mpr le_rfl)
def StrictHop (E : Expr) (v : Word) (u p : ℕ) := ∃ s, Read u s ∧
  E.columns[u]? = some (physical u s) ∧ ∃ i, ∃ hi : i < s.length, s[i].1 = p ∧ v < bound s (i+1)

theorem response (sh : Shape E) (good : Good u q)
    (h : R4Adjacent.Response E u (physical u q).entries i p) : StrictHop E (price q) i p := by
  obtain ⟨lt,C,eq,hit⟩ := h
  obtain ⟨s,r,rfl⟩ := sh i C eq
  have g : Good (i+(u-i)) q := by rwa [Nat.add_sub_of_le lt.le]
  rw [entries_physical,entries_physical] at hit
  have hc := retain_cursor r.good g
  rw [Nat.add_sub_of_le lt.le] at hc
  rw [hc,List.getElem?_map,Option.map_map,List.getElem?_drop,Nat.add_zero] at hit
  obtain ⟨a,h,e⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨s,r,eq,_,hi,Nat.succ.inj e,?_⟩
  rw [bound_eq,price,← not_le,← raw_skip_donor_iff _ _ _ (by simpa [letters] using hi)]
  exact lt_irrefl _

theorem adjacent (g : Generated E) (sh : Shape E) (r : Read u s)
    (eq : E.columns[u]? = some (physical u s)) (hi : i+1 < s.length) :
    Relation.ReflTransGen (StrictHop E (bound s (i+1))) s[i].1 s[i+1].1 := by
  have atP (k : ℕ) (hk : k < s.length) :
      ((physical u s).entries[k]?).map Prod.fst = some (s[k].1+1) := by
    rw [entries_physical,List.getElem?_map,List.getElem?_eq_getElem hk]; rfl
  have h := R4Adjacent.generated g u _ eq i _ _ (atP i (by omega)) (atP _ hi)
  rw [entries_physical,←List.map_take,←entries_physical] at h
  exact Relation.ReflTransGen.mono (fun _ _ => response sh
    (show Good u (s.take (i+1)) from fun a ha => r.good a (List.mem_of_mem_take ha))) _ _ h
theorem along (g : Generated E) (sh : Shape E) (r : Read u s)
    (eq : E.columns[u]? = some (physical u s)) (hi : i < s.length) (hj : j < s.length)
    (ij : i ≤ j) (le : v ≤ bound s (i+1)) : Path E v s[i].1 s[j].1 := by
  induction j,ij using Nat.le_induction with
  | base => exact .refl
  | succ j ij ih =>
    refine (ih (by omega)).trans (Relation.ReflTransGen.mono ?_ _ _ (adjacent g sh r eq hj))
    rintro a b ⟨q,h,m,k,hk,hp,hv⟩
    exact ⟨q,h,m,k,hk,hp,(le.trans (bound_mono s (Nat.succ_le_succ ij) (by omega))).trans hv.le⟩

structure First (s : Row) (v : Word) (i : ℕ) : Prop where
  lt : i < s.length
  before : bound s i < v
  atHead : v ≤ bound s (i+1)

theorem greedy (g : Generated E) (sh : Shape E) (r : Read u s)
    (eq : E.columns[u]? = some (physical u s)) (ne : v ≠ []) (hp : p < u)
    (h : Path E v u p) : ∃ i, ∃ f : First s v i, Path E v (s[i]'f.lt).1 p := by
  rcases h.cases_head with he | ⟨z,hop,tail⟩
  · exact (hp.ne' he).elim
  obtain ⟨j,hj,rfl,ok⟩ := (hit_iff r eq).mp hop
  have ex : ∃ i, i < s.length ∧ v ≤ bound s (i+1) := ⟨j,hj,ok⟩
  have spec := Nat.find_spec ex
  have le := Nat.find_min' ex ⟨hj,ok⟩
  refine ⟨_,⟨spec.1,?_,spec.2⟩,(along g sh r eq spec.1 hj le spec.2).trans tail⟩
  cases e : Nat.find ex with
  | zero =>
    obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil ne
    exact List.nil_lt_cons a t
  | succ i => exact lt_of_not_ge fun u => Nat.find_min ex (show i < Nat.find ex by omega) ⟨by omega,u⟩
end R5ZHZYCut
