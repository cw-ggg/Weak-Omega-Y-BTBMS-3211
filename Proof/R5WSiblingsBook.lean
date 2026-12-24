import R5WSiblingsText
import R5WHistoryPhysical

/-! The same decoder, least history and exterior keys for the combined checks. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WSiblings
open R5WInternal R5WCode OneY.PairPTO.ACA Second R5KProgram R5WHistory R4Forest
open OmegaY.PTO.Gap Thin Reduct R5WDescent R5WSeed Function R5WRead R5WBlocks
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open scoped R5WCode
noncomputable section
variable {m : Nat} {D : Decoder m} {T : BitTest (good m)}

abbrev exterior (D : Decoder m) := R5WBlocks.audit D (siblings m)

theorem tight (c : Certified D T) (l : D.Linear) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (exterior E) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k :=
  R5WBlocks.tight (siblings m) c l

theorem std_decreasing (D : Decoder m) {E : BTBMS.Forest} (s : BTBMS.IsStd E) :
    Decreasing StdM D (code E) := by
  rw [Decreasing,length]
  intro i a j b l p q
  have u := (root_iff a).mp p
  have v := (root_iff b).mp q
  have src := BTBMS.Closure.std_inL s
  exact fun h => ((text_le_iff src src v u (Nat.le_add_left j i) (Nat.le_add_right i j)).mp
    (text_pair s u v l.le)).not_gt ((outer_lt_iff D src src u v).mp h)

abbrev frameAudit (D : Decoder m) := (exterior D).and (physicalAudit m)

def initial (D : Decoder m) : Extra m where
  check A _ := (frameAudit D).check A (R5WHistory.origin A m)
  pr := (frameAudit D).pr.pre (origin_pr m)
  std := by
    intro _ _
    rw [origin_std,← R5WColors.enc_top]
    have s := R5WColors.top_std m
    exact ⟨⟨guard_std D _,std_decreasing D s⟩,inspect_std (BTBMS.Closure.std_inL s)⟩

def unitCheck (m : Nat) : Extra m :=
  ⟨fun _ x => x = x,Raw.PR.id.eq Raw.PR.id,fun _ _ => rfl⟩

def checks (D : Decoder m) (Q : Extra m := unitCheck m) :=
  (frameAudit D).and ((initial D).and Q)

/-- Only the history program changes.  All requirements are imposed in one tightening. -/
theorem joint_tight (c : Certified D T) (l : D.Linear) (Q : Extra m := unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,o,a,b,u,v,w,t⟩ := tighten D (checks D Q) c l
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,?_⟩
  have eq : EntryLT B E = EntryLT B D := by funext x y; rw [EntryLT,EntryLT,b]
  simpa only [checks,Extra.and,frameAudit,initial,exterior,audit,Guard,Triple,Decreasing,
    OuterLT,ltCol,EarlierCol,eq] using h

theorem available (m : Nat) (Q : Extra m := unitCheck m) :
    ∃ (E : Decoder m) (T : BitTest (good m)),
      Certified E T ∧ E.Linear ∧ Verified E (checks E Q) := by
  obtain ⟨D,T,c,l⟩ := R5WInternal.available m
  obtain ⟨E,d,e,v,_⟩ := joint_tight c l Q
  exact ⟨E,T,d,e,v⟩

theorem projects {Q : Extra m} (v : Verified D (checks D Q)) :
    Verified D (exterior D) ∧ Verified D (physicalAudit m) ∧ Verified D Q := by
  have sub {P : Extra m} (h : ∀ {M : Type} [LinearOrder M] [Zero M] {Y : Nat → M → M → Prop}
      (B : RawModel Y) (x : M), (checks D Q).check B x → P.check B x) : Verified D P := by
    intro M _ _ Y B i ne e
    obtain ⟨tr,w⟩ := v B i ne e
    exact ⟨tr,fun j l => h _ _ (w j l)⟩
  exact ⟨sub (fun _ _ r => r.1.1),sub (fun _ _ r => r.1.2),sub (fun _ _ r => r.2.2)⟩

theorem layer_iff (m k : Nat) (Q : Extra m := unitCheck m) :
    (∃ D : Decoder m, D.SafeWords k) ↔
      ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧
        Verified D (checks D Q) ∧ NoOld D k := by
  rw [R5WInternal.layer_iff]
  constructor
  · rintro ⟨D,T,c,l,n⟩
    obtain ⟨E,u,v,w,_,_,_,t⟩ := joint_tight c l Q
    exact ⟨E,T,u,v,w,(safe_iff u v).mp (t k ((safe_iff c l).mpr n))⟩
  rintro ⟨D,T,c,l,_,n⟩
  exact ⟨D,T,c,l,n⟩

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {Q : Extra m} {d h : Num V → Num V}

theorem all_frames (b : Book R H D (checks D Q) d h) (i j : Num V) (l : j ≤ time R (h i)) :
    let x := state R m (h i) j
    Inspect R x ∧ Guard R D x ∧ Decreasing R D x ∧ (R.zero < j → Q.check R x) := by
  rcases R.cases_num j with e|⟨k,e⟩
  · rw [e,(b.start i).2.1]
    have a := (b.finalCheck i).2.1
    exact ⟨a.2,a.1.1,a.1.2,fun l => (lt_irrefl _ l).elim⟩
  rw [e] at l ⊢
  have a := (b.next i k ((next R).mp l)).2.2.2.2.1
  exact ⟨a.1.2,a.1.1.1,a.1.1.2,fun _ => a.2.2⟩

theorem same_book {P : Extra m} {g : Num V → Num V}
    (a : Book R H D P d g) (b : Book R H D Q d h) : g = h := by
  funext i
  exact le_antisymm (le_of_not_gt fun l => (a.least i).2 _ l (b.least i).1)
    (le_of_not_gt fun l => (b.least i).2 _ l (a.least i).1)

/-- One and the same least history witnesses the physical and exterior checks,
    the extra test, the scan at every step, and the exterior forest. -/
theorem verified_forest (names : BareRun.Named H) (c : Certified D T)
    (v : Verified D (checks D Q)) (old : Admissible H (OldInduction.old H ∘ d))
    (ok : ∀ i, Marked R D (d i)) {J : Type} (size : Old V → J) :
    ∃ h, Book R H D (checks D Q) d h ∧ Book R H D (physicalAudit m) d h ∧
      Book R H D (exterior D) d h ∧ Book R H D Q d h ∧
      (∀ i j, j ≤ time R (h i) → let x := state R m (h i) j
        Inspect R x ∧ Guard R D x ∧ Decreasing R D x ∧ (R.zero < j → Q.check R x)) ∧
      (∃ g : Scan.Grid H R roots len,
        Admissible H (fun z => g.row (state R m (h (R.left z)) (R.right z))) ∧
        ∀ i t, t < time R (h i) →
          let x := state R m (h i) (R.S t)
          let y := state R m (h i) t
          ∃ j, j < total R y ∧ (∀ k < j, k < total R y ∧ k < total R x ∧ EqualSlice R x y k) ∧
            (j < total R x → OuterLT R D (recAt R x j) (recAt R y j))) ∧
      Nonempty (Addresses H d (member H R d)) ∧
      ∃ (K : Type) (_ : LinearOrder K) (key : Old V → K), Realizes R d H D key ∧
        ∃ F : Forest H D d (⟨member H R d,fun _ => (),key,size⟩ : Table (Old V) Unit K J),
          F.len = total R ∘ d ∧ F.kid = kid H R d ∧
          (∀ i j, (letI := numOrder H; j < F.len i) → member H R d (F.kid i j)) := by
  obtain ⟨ve,vp,vq⟩ := projects v
  obtain ⟨h,b,rows⟩ := tracked R names c v old ok
  obtain ⟨f,a,forest⟩ := R5WBlocks.verified_forest R names c ve old ok size
  obtain ⟨p,u⟩ := histories R names c vp old ok
  obtain ⟨q,w⟩ := histories R names c vq old ok
  have ef := same_book R a b
  have ep := same_book R u b
  have eq := same_book R w b
  subst f p q
  exact ⟨h,b,u,a,w,all_frames R b,rows,addresses H R d names,forest⟩

end
end R5WSiblings
