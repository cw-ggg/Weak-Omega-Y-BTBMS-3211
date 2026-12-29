import R5HighUpReflect
import R5HighFuseOrder

/-! 反射时保留正在求值的键。对任意小域，从低行和本行早键决定当前格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct Function OneY.PairPTO.ACA.Second
open HeadClock.OldDef (Base Obj)
open BoundedDef HeadClock HullTriangle
open R5HighAux (index)
open R5HighAux.Old (Tables Oracle Stored Solves Code digits inputs earlier Time)
open R5HighFuse (Form Vec Within All Dom Club Legal Prev Terms Args PureDef)
variable {K r m k : ℕ} {B : Base} {U X : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {Γ : Set (X → U)}

def prior (T : R5HighFuse.Tables V k r) (i : Fin r) (v : Vec V k) :
    R5HighFuse.Tables V k (i.val+1) :=
  fun j w x => (index i j = i → Prev w v) ∧ T (index i j) w x

theorem slice_prior (T : Oracle K r B) (i : Fin r) (t : Time K B) :
    slice (earlier T i t) = prior (slice T) i (digits B t) := by
  funext j w x
  apply propext
  have h (u : Time K B) : Prev (digits B u) (digits B t) ↔ u < t := by
    simp only [Prev,digits,comp_apply,HeadClock.OldDef.ordObj,(obj_inj B.H).eq_iff,← lt_iff]
    rfl
  constructor
  · rintro ⟨u,rfl,l,e⟩
    exact ⟨fun a => (h u).mpr (l a),u,rfl,e⟩
  rintro ⟨l,u,rfl,e⟩
  exact ⟨u,rfl,fun a => (h u).mp (l a),e⟩

variable {T : R5HighFuse.Tables V k r} {i : Fin r}

include H in
theorem priorOuter (t : R5HighFuse.External T) (f : Form k (i.val+1) m)
    (e : Fin k → Fin m) {s : X → Vec V m} (p : Terms Γ s) :
    Def V Γ (fun z => f.holds (All V) (prior T i (s z ∘ e)) (s z)) := by
  induction f generalizing X with
  | eq i j => exact eq_old_def (p i) (p j)
  | mem i j => exact mem_old_def (p i) (p j)
  | row j u x =>
    let G := Set.range fun l => fun z => s z l
    have a : Args G s := fun l => .inl ⟨l,rfl⟩
    have d := R5HighFuse.prev_def (NatPlus.wObj H)
      (s:=fun z => s z ∘ u) (t:=fun z => s z ∘ e) (fun l => a (u l)) (fun l => a (e l))
    have b := (R5HighFuse.constPure (Γ:=G) (NatPlus.wObj H) (index i j = i)).imp d
    refine Def.and (b.outer (H:=H) ?_) (t (index i j) (s:=fun z => s z ∘ u)
      (x:=fun z => s z x) (fun l => p (u l)) (p x))
    rintro _ ⟨l,rfl⟩
    exact p l
  | neg _ ih => exact (ih e p).neg
  | and _ _ ih jh => exact (ih e p).and (jh e p)
  | ex f ih =>
    change Def V Γ (fun z => ∃ x, True ∧ f.holds (All V) (prior T i (s z ∘ e)) (Fin.cons x (s z)))
    simp only [true_and]
    refine exOld H ?_
    intro Y Δ π w x u
    exact ih (Fin.succ ∘ e) (R5HighFuse.terms_cons (x:=x) (s:=s ∘ π) u (fun j => w.term (p j)))

theorem priorReflect (b : R5HighFuse.Base H) (t : R5HighFuse.External T)
    (f : Form k (i.val+1) m) (e : Fin k → Fin m) :
    Club (fun δ => ∀ s, Within (b.level δ) s →
      (f.holds (All V) (prior T i (s ∘ e)) s ↔
        f.holds (Dom (b.level δ)) (prior T i (s ∘ e)) s)) := by
  induction f with
  | eq | mem | row => exact (Club.trivial H).mono (fun _ _ _ _ => Iff.rfl)
  | neg _ ih => exact (ih e).mono fun _ h _ m => not_congr (h _ m)
  | and _ _ ih jh => exact ((ih e).both (jh e)).mono fun _ h _ m => and_congr (h.1 _ m) (h.2 _ m)
  | @ex n f ih =>
    let P := fun (s : Vec V n) x => f.holds (All V) (prior T i (s ∘ e)) (Fin.cons x s)
    have d : R5HighFuse.Base.Test V P := by
      intro Y Δ s x a c
      exact priorOuter (H:=H) t f (Fin.succ ∘ e) (R5HighFuse.terms_cons (x:=x) c a)
    refine ((ih (Fin.succ ∘ e)).both (b.witness d)).mono ?_
    intro δ h s m
    constructor
    · rintro ⟨x,_,a⟩
      obtain ⟨y,l,c⟩ := h.2 _ m ⟨x,a⟩
      exact ⟨y,l,(h.1 _ (Form.cons_in l m)).mp c⟩
    rintro ⟨x,l,a⟩
    exact ⟨x,trivial,(h.1 _ (Form.cons_in l m)).mpr a⟩

def coord (K : ℕ) (j : Fin (K+1)) : Fin (K+3) := ⟨j.val,by omega⟩

theorem assign_coord (v : Vec B.V (K+1)) (x z : Obj B) : assign v x z ∘ coord K = v := by
  funext j
  change inputs v x z j.val = v j
  simp only [inputs,dif_pos j.isLt]

theorem legal_key {a : Obj B} {v : Vec B.V (K+1)} (h : Legal a v) :
    ∃ t : Time K B, digits B t = v :=
  ⟨toLex fun j => asOrd B.H (v j) (h.2 j),rfl⟩

theorem slice_key (T : Oracle K r B) (i : Fin r) (t : Time K B) (x : Obj B) :
    slice T i (digits B t) x ↔ T i t x := by
  simp only [slice,R5HighAux.Old.digits_inj.eq_iff,exists_eq_left]

abbrev Rules (K r : ℕ) := ∀ i : Fin r, Form (K+1) (i.val+1) (K+3)

def StageEquations (R : Rules K r) (T : Oracle K r B) (z a : Obj B) :=
  ∀ i v x, Legal a v → Dom a x → (slice T i v x ↔
    (R i).holds (Dom a) (prior (slice T) i v) (assign v x z))

theorem stages (P : Tables K r) :
    ∃ R : Rules K r, ∀ {B : Base} (b : Ready B)
      (T : Obj B → Oracle K r B) (z : Obj B), Stored B T → Solves P z (T z) →
      Club (fun δ => Dom (b.fuse.level δ) z → StageEquations R (T z) z (b.fuse.level δ)) := by
  choose R h using fun i => asForm (P i) (clip K)
  refine ⟨R,?_⟩
  intro B b T z st sol
  have c := Club.finite fun i => priorReflect b.fuse (readable st z) (R i) (coord K)
  refine c.mono ?_
  intro δ d mz i v x l mx
  obtain ⟨t,rfl⟩ := legal_key l
  have q := d i _ (assign_in l.1 mx mz)
  rw [assign_coord,← slice_prior,h,assign_eq] at q
  rw [slice_key,sol i t x,q,slice_prior]

end R5HighUp
