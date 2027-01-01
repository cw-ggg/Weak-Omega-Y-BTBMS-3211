import R5ZHZYPanel
/-! 从有旧界的实切中选取严格递增的共尾列。枚举允许重复与空位。 -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYClock
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {A : Raw (Tests V)} {S : Old V → Prop} {g : Old V}

def higher (H : HeadData V) (S : Old V → Prop) (g x : Old V) (n : Num V) :=
  ∃ y, At H g n y ∧ S y ∧ Mem (part V) x y

def jump (H : HeadData V) (S : Old V → Prop) (g x y : Old V) :=
  letI := numOrder H
  ∃ n, At H g n y ∧ S y ∧ Mem (part V) x y ∧ ∀ j, j < n → ¬ higher H S g x j

theorem higher_def (p : Def V {old} S) {x : X → Old V} {n : X → Num V}
    (a : Term Γ (old ∘ x)) (b : Term Γ (nat ∘ n)) :
    Def V Γ (fun z => higher H S g (x z) (n z)) := by
  refine exOld H ?_
  intro Y Δ π m y d
  exact (at_def H (g:=fun _ => g) (j:=n ∘ π) (r:=y) (Term.const _) (m.term b) d).and
    ((p.comp y (by rintro _ rfl;exact d)).and (Def.mem (m.term a) d))

theorem jump_def (p : Def V {old} S) {x y : X → Old V}
    (a : Term Γ (old ∘ x)) (b : Term Γ (old ∘ y)) :
    Def V Γ (fun z => jump H S g (x z) (y z)) := by
  letI := numOrder H
  refine Def.existsNum H ?_
  intro Y Δ π m n t
  refine (at_def H (g:=fun _ => g) (j:=n) (r:=y ∘ π) (Term.const _) t (m.term b)).and
    ((p.comp (y ∘ π) (by rintro _ rfl;exact m.term b)).and
      ((Def.mem (m.term a) (m.term b)).and (allNum H ?_)))
  intro Z Θ ρ l j k
  exact (Def.mem k (l.term t)).imp (higher_def (H:=H) (g:=g) p (x:=x ∘ π ∘ ρ) (n:=j)
    ((m.trans l).term a) k).neg

theorem jump_run (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Def V {old} S) (start : ∃ x, S x)
    (move : ∀ x, S x → ∃ y, S y ∧ Mem (part V) x y)
    (cover : ∀ y, S y → ∃ i, At H g i y)
    (single : ∀ i x y, At H g i x → At H g i y → x = y) :
    ∃ d : Num V → Old V, Eval V {nat} old d ∧ (∀ i, S (d i)) ∧ ∀ i, jump H S g (d i) (d (A.S i)) := by
  letI := numOrder H
  obtain ⟨a,ma⟩ := start
  let r : Rule V := ⟨fun x => x = a,jump H S g⟩
  have inside (i x) (w : r.Reach H A i x) : S x := by
    obtain ⟨_,t,u⟩ := w
    rcases h.pred i with rfl|⟨j,rfl⟩
    · exact (show x = a from (t _ _ u).1 rfl).symm ▸ ma
    obtain ⟨_,_,_,_,v,_⟩ := (t _ _ u).2 j rfl
    exact v
  have tick (i x) (w : r.Reach H A i x) : ∃! y, r.step x y := by
    obtain ⟨y,sy,lt⟩ := move x (inside i x w)
    obtain ⟨j,l⟩ := cover y sy
    obtain ⟨n,⟨v,t,sv,u⟩,low⟩ := leastNum H (P:=higher H S g x)
      (higher_def p (x:=fun _ => x) (n:=id) (Term.const _) (.inl rfl)) ⟨j,y,l,sy,lt⟩
    refine ⟨v,⟨n,t,sv,u,low⟩,?_⟩
    rintro z ⟨m,e,sz,b,k⟩
    obtain rfl := le_antisymm (le_of_not_gt fun h => k n h ⟨_,t,sv,u⟩)
      (le_of_not_gt fun h => low m h ⟨_,e,sz,b⟩)
    exact single _ _ _ e t
  have small {Y : Type} {Δ : Set (Y → U)} {j : Y → Num V} {z : Y → Old V}
      (u : Term Δ (nat ∘ j)) (v : Term Δ (old ∘ z)) : Def V Δ (fun x => r.Reach H A (j x) (z x)) := by
    refine Rule.low (r:=fun _ => r) ?_ names h (i:=j) (y:=z) u v
    exact ⟨eq_old_def (x:=Prod.snd) (y:=fun _ => a) (Term.snd _ _) (Term.const _),
      jump_def p (x:=fun y : (Y × Old V) × Old V => y.1.2) (y:=Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)⟩
  obtain ⟨d,v,w,_,l⟩ := r.run names h @small ⟨a,rfl,fun _ e => e⟩ tick
  exact ⟨d,v,fun i => inside _ _ ((w i _).mpr rfl),l⟩
/-- 第 i 步以后，枚举中严格在 i 之前的实切均已被覆盖。 -/
theorem covered_prefix (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Def V {old} S) (single : ∀ i x y, At H g i x → At H g i y → x = y)
    (ordS : ∀ x, S x → Head.Ord (part V) x)
    {d : Num V → O H} (v : Eval V {nat} old (obj H ∘ d))
    (l : ∀ i, jump H S g (obj H (d i)) (obj H (d (A.S i)))) :
    letI := numOrder H
    ∀ i j, j < i → ¬ higher H S g (obj H (d i)) j := by
  letI := numOrder H
  have t : Term {nat} (nat (V:=V)) := .inl rfl
  have small : Def V {nat} (fun i => ∀ j, j < i → ¬ higher H S g (obj H (d i)) j) := by
    refine v.bind (olds H) (S:=fun z => ∀ j, j < z.1 → ¬ higher H S g z.2 j) (allNum H ?_)
    intro Y Δ π m j k
    exact (Def.mem k (m.term (t.fst _))).imp
      (higher_def (x:=Prod.snd ∘ π) (n:=j) p (m.term (Term.snd _ _)) k).neg
  apply names.frame.induction _ (small.reals H)
  intro i ih j lt
  rcases h.pred i with rfl|⟨k,rfl⟩
  · exact (h.zero j ((h.agree _ _).mpr lt)).elim
  obtain ⟨n,e,s,b,w⟩ := l k
  have kn : k ≤ n := le_of_not_gt fun a => ih k ((h.agree _ _).mpr (h.step k)) n a ⟨_,e,s,b⟩
  rintro ⟨y,r,u,m⟩
  rcases (((h.lt_succ _ _).mp lt).trans kn).eq_or_lt with rfl|a
  · obtain rfl := single _ _ _ r e
    exact (show d (A.S k) < d (A.S k) from m).false
  exact w j a ⟨_,r,u,(ordS y u).1 _ m _ b⟩

structure Sample (H : HeadData V) (P : O H → Prop) where
  seq : Num V → O H
  read : Eval V {nat} mark seq
  real : ∀ i, P (seq i)
  strict : letI := numOrder H; StrictMono seq
  covers : ∀ x, P x → ∃ i, x ≤ seq i
variable {M : Bare.Ground V}
local notation "H₀" => M.toHeadData

theorem sample (names : BareRun.Named H₀) (h : letI := numOrder H₀; KeyDecode.Numbers A)
    {P : O H₀ → Prop} (p : Def V {mark} P) (ne : ∃ x, P x)
    (move : ∀ x, P x → ∃ y, P y ∧ x < y) (q : O H₀) (bd : ∀ x, P x → x < q) :
    Nonempty (Sample H₀ P) := by
  let H := H₀
  letI := numOrder H
  let S := fun y => ∃ x, P x ∧ obj H x = y
  have u : Def V {old} S := by
    have t : Term {old} (old (V:=V)) := .inl rfl
    refine exOrd ?_
    intro Y Δ π m x a
    exact (p.comp x (by rintro _ rfl;exact a)).and (eq_old_def (x:=obj H ∘ x) (y:=π) a (m.term t))
  obtain ⟨a,pa⟩ := ne
  obtain ⟨g,f,b⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) (obj H q)
    ⟨obj H a,bd _ pa⟩
  have cover : ∀ y, S y → ∃ i, At H g i y := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,l⟩ := (b (obj H x)).mp (bd x hx)
    obtain ⟨j,rfl⟩ := NatPlus.numbers H i (f.domain l)
    exact ⟨j,l⟩
  have single : ∀ i x y, At H g i x → At H g i y → x = y := fun _ _ _ w z => f.single w z
  have more : ∀ x, S x → ∃ y, S y ∧ Mem (part V) x y := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,l⟩ := move _ hx
    exact ⟨_,⟨y,hy,rfl⟩,l⟩
  obtain ⟨d,v,w,l⟩ := jump_run names h u ⟨_,a,pa,rfl⟩ more cover single
  choose r pr eq using w
  have t : obj H ∘ r = d := funext eq
  rw [← t] at v l
  have read : Eval V {nat} mark r := by
    apply (Def.comp v (fun z : Num V × O H => (z.1,obj H z.2)) ?_).congr
    · exact fun _ => (obj_inj H).eq_iff
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = nat := hj
    exact (show Term {nat} (nat (V:=V)) from .inl rfl).fst _
  refine ⟨r,read,pr,?_,?_⟩
  · refine strictThrough names h (R:=fun i j => r i < r j) ?_ (fun i => (l i).choose_spec.2.2.1)
      (fun _ _ _ => lt_trans)
    intro i
    exact read.bind (bounded H) (S:=fun z => r i < z.2)
      (lt_mark (x:=fun _ => r i) (y:=Prod.snd) (Term.const _) (Term.snd _ _))
  intro x hx
  obtain ⟨i,e⟩ := cover _ ⟨x,hx,rfl⟩
  have c := covered_prefix names h u single (by rintro _ ⟨y,_,rfl⟩;exact ord H y) v l
  exact ⟨A.S i,le_of_not_gt fun j => c _ _ (h.step i) ⟨_,e,⟨x,hx,rfl⟩,j⟩⟩
end
end R5ZHZYClock
