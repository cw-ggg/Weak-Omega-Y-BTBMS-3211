import R5ZFrontYEntriesWrite
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZFrontYEntries.Write
open R5Z R5Z.Fee R5Z.Outer R5ZZoneYRun R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5ZTipStruct (Grade Tree Packet)
open R5ZStableEntryY (copyRow level_mono)
variable {s : Expr} {q u z n d m x : ℕ} {hs ts : List TreeY} {r : Rows}
    {D : R5ZTipStruct.Codec Letter.Word} {S : Letter.Word → Prop}

theorem earlier (e : kids q n u z hs = some r) (sl : Slice s z r)
    (a : q < x) (b : u ≤ x) (t : Boundary s x (z+r.length)) : Boundary s x z := by
  rcases front e with rfl|⟨v,rfl⟩
  · exact t
  right;rw [sl.cons.1,start];split
  · exact Edge.exit (by intro y i;obtain rfl := List.mem_singleton.mp i;exact a)
  rcases b.eq_or_lt with rfl|l
  · exact Edge.child (by intro y i;obtain rfl := List.mem_singleton.mp i;exact a)
  exact Edge.exit (by intro y i;simp at i
                      rcases i with rfl|rfl;exact l;exact a)

theorem start_cap (u q : ℕ) : Cap (start q u) := by
  intro a h;rw [start] at h;split at h
  · obtain rfl := List.mem_singleton.mp h;exact le_rfl
  simp at h
  rcases h with rfl|rfl
  · exact first_lt.le
  exact le_rfl

/-- Each tip actually found in a sequence of trees is present in the enclosing
    output, including repetitions at arbitrary depth along low packets. -/
def InOutput (ts hs : List TreeY) := ∀ a ∈ hs, ∀ v, On v a → Occurs v ts

theorem InOutput.low {v : YTip} {ls : List TreeY} (o : InOutput ts (.mk v (.mk ls []) :: hs)) :
    InOutput ts ls := by
  intro a j t i
  apply o _ List.mem_cons_self
  simp only [On,Tree.walk,R5ZTipStruct.Packet.walk,List.append_nil,List.singleton_append,
    List.mem_cons,←List.flatMap_def,List.mem_flatMap]
  exact .inr ⟨_,j,i⟩

variable {K : Type} [LinearOrder K] {key : YTip → K} {fuel : ℕ}

theorem place (im : Images (dst key fuel) m ts S) (e : kids q n u z hs = some r)
    (o : InOutput ts hs) (v : 2 < q) (a : q ≤ u) (b : u < z) (sl : Slice s z r)
    (next : ∀ x ≥ z, Boundary s x (z+r.length))
    (tail : Plan s ts (dst key fuel) m (z+r.length)) : Plan s ts (dst key fuel) m z := by
  induction n generalizing u z r hs with
  | zero => cases hs <;> cases e;exact tail
  | succ n ih =>
    cases hs with
    | nil => cases e;exact tail
    | cons c hs =>
      obtain ⟨g,bod,vs,ls,f,l,t,rfl,p,h,j,rfl⟩ := split_kids e
      have oc : Occurs (.even g bod (vs.map bare)) ts :=
        o _ List.mem_cons_self _ (by simp [On,Tree.walk])
      obtain ⟨_,ns,_,fin,ex⟩ := im _ _ _ oc
      obtain rfl := Option.some.inj (p.symm.trans (recover fin ex).1)
      obtain ⟨w,tv,_⟩ := fin.1.1.2
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ z by omega)
      obtain ⟨head,rem⟩ := sl.cons
      obtain ⟨body,rest⟩ := rem.cut
      obtain ⟨left,right⟩ := rest.cut
      simp only [List.length_cons,List.length_append] at tail next
      rw [show ∀ i j k : ℕ, 2+d+(i+(j+k)+1) = 2+d+1+i+j+k by intros;omega] at tail next
      have rt := ih j (fun _ m => o _ (.tail _ m)) a (by omega) right (fun _ y => next _ (by omega)) tail
      have bd (x : ℕ) (l : 2+d ≤ x) := earlier j right (by omega : q < x)
        (by omega) (next _ l)
      have lt := ih h o.low (by omega) (by omega) left (fun _ y => bd _ (by omega)) rt
      have stop := earlier h left (by omega) le_rfl (bd _ le_rfl)
      refine .put (Block.literal (by rw [head];exact start_cap _ _) oc p tv ⟨?_,?_,stop⟩) lt
      · have h₀ : 3 ≤ len w := by
          obtain ⟨ys,m,_⟩ := fin.1.1.1;rw [len,tv,m];simp
        rw [shift_eq (d:=d) (f:=f) tv,forecast_len,code_n];omega
      · rwa [←shift_eq (d:=d) (f:=f) tv]

/-- Roots and private replicas both have an actual record above B. -/
theorem paid {vs : Rows} (a : ∀ u ∈ vs, Other u) (sl : Slice s z vs)
    (tail : Plan s ts D m (z+vs.length)) : Plan s ts D m z := by
  induction vs generalizing z with
  | nil => exact tail
  | cons v vs ih =>
    apply Plan.put (.other (by rw [sl.cons.1];exact a _ List.mem_cons_self))
    exact ih (fun _ t => a _ (.tail _ t)) sl.cons.2 (by
      rw [show z+1+vs.length = z+(v::vs).length by simp;omega];exact tail)

theorem high (q i k : ℕ) : ∀ u ∈ [entry 2 (R5ZStableEntryY.level i)] ::
    List.replicate k (copyRow q), Other u := by
  intro a h
  have p (n : ℕ) : secondRow < R5ZStableEntryY.level n :=
    public_lt.trans_le (level_mono.monotone (Nat.zero_le n))
  rcases List.mem_cons.mp h with rfl|h
  · exact .inl ⟨_,List.mem_cons_self,p i⟩
  obtain rfl := (List.mem_replicate.mp h).2
  exact .inl ⟨_,.tail _ (.head _),p 1⟩

theorem roots_plan (im : Images (dst key fuel) m ts S) (e : roots n z hs = some r)
    (sub : hs ⊆ ts) (v : 2 < z) (sl : Slice s z r) (endAt : z+r.length = len s) :
    Plan s ts (dst key fuel) m z := by
  induction hs generalizing z r with
  | nil => cases e;rw [show z = len s from endAt];exact .done
  | cons a hs ih =>
    obtain ⟨(_|⟨_|_,charges,kids'⟩|⟨_,_,_⟩),⟨_|_,_|_⟩⟩ := a <;> try contradiction
    simp only [roots_cons,rootsStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,_,p,_,_,h,t,g,rfl⟩ := e
    obtain ⟨first,rest⟩ := sl.cut
    obtain ⟨kid,tail⟩ := rest.cut
    rw [List.length_append,List.length_append,←Nat.add_assoc,←Nat.add_assoc] at endAt
    have plan := ih g (fun _ j => sub (.tail _ j)) (by omega) tail endAt
    apply paid (high _ _ _) first
    apply place im h _ v le_rfl (by rw [List.length_cons];omega) kid _ plan
    · intro a j y b
      exact ⟨_,sub List.mem_cons_self,.odd 0 charges kids',by simp [On,Tree.walk],.high j b (.self _)⟩
    intro x l
    rcases front_roots g with rfl|⟨i,r,rfl⟩
    · exact .inl endAt
    right;rw [tail.cons.1];apply Edge.exit
    intro a k;obtain rfl := List.mem_singleton.mp k;exact v.trans_le ((Nat.le_add_right _ _).trans l)

theorem plan {H : Letter.Word} (w : Written s H) (im : Images (dst key fuel) m ts S)
    (e : write n ts = some H) : Plan s ts (dst key fuel) m 3 := by
  obtain ⟨r,g,u⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨_,_,j⟩ := Option.bind_eq_some_iff.mp u
  dsimp only at j;split at j
  next eq =>
    cases j
    rw [read_eq w.eq] at eq
    subst r
    have b := w.input.strong.wide
    apply roots_plan im g (List.Subset.refl _) (by decide)
    · refine ⟨by rw [after_len,code_n];omega,?_⟩
      intro i p;simp [after]
    rw [after_len,code_n];omega
  contradiction
end R5ZFrontYEntries.Write
