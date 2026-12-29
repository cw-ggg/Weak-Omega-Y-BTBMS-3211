import R5HighUpJoin
import R5HighAuxMask
import R5HighFuseReflect

/-! 真实整表方程转为统一有限元公式，取同一个反射层。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct Function OneY.PairPTO.ACA.Second
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Tables Oracle Stored Solves Code digits inputs equations)
open R5HighFuse (Form Vec Within All Dom Club)
variable {K r m : ℕ} {B : Base} {T : Obj B → Oracle K r B}

/-- 固定共同参数，非法键取假。 -/
def slice (T : Oracle K r B) : R5HighFuse.Tables B.V (K+1) r :=
  fun i u x => ∃ t, digits B t = u ∧ T i t x

theorem readable (s : Stored B T) (z : Obj B) : R5HighFuse.External (slice (T z)) := by
  intro i X Γ u x a b
  exact s.bounded (u:=u) (x:=x) (z:=fun _ => z) i a b (BoundedDef.Term.const z.val)

def bump (e : ℕ → Fin m) (x : ℕ) : ℕ → Fin (m+1) :=
  update (fun i => (e i).succ) x 0

theorem bump_eq (e : ℕ → Fin m) (x : ℕ) {A : Type} (s : Fin m → A) (y : A) :
    Fin.cons y s ∘ bump e x = update (s ∘ e) x y := by
  funext j
  by_cases h : j = x
  · subst j; simp [bump]
  simp [bump,update_of_ne h]

/-- 旧部纯矩阵只读等号、成员及对象量词。 -/
theorem matrixForm (k r : ℕ) {p : Formula} (a : Matrix false p) (e : ℕ → Fin m) :
    ∃ f : Form k r m, ∀ {U : Type} {V : ℕ → U → U → Prop}
      (T : R5HighFuse.Tables V k r) (s : Vec V m),
      f.holds (All V) T s ↔ EdgeCode.Sat (part V) p (s ∘ e) := by
  induction a generalizing m with
  | eq x y => exact ⟨.eq (e x) (e y),fun _ _ => Iff.rfl⟩
  | mem x y => exact ⟨.mem (e x) (e y),fun _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨f,h⟩ := ih e
    exact ⟨.neg f,fun t s => not_congr (h t s)⟩
  | both _ _ ih jh =>
    obtain ⟨f,h⟩ := ih e
    obtain ⟨g,l⟩ := jh e
    exact ⟨.and f g,fun t s => and_congr (h t s) (l t s)⟩
  | exists' x _ _ ih =>
    obtain ⟨f,h⟩ := ih (bump e x)
    refine ⟨.ex f,?_⟩
    intro U V t s
    change (∃ a, True ∧ f.holds (All V) t (Fin.cons a s)) ↔ _
    simp only [true_and,h,bump_eq,EdgeCode.Sat,Formula.Real]
  | bd x y ne _ ih =>
    obtain ⟨f,h⟩ := ih (bump e x)
    refine ⟨.ex (.and (.mem 0 (e y).succ) f),?_⟩
    intro U V t s
    change (∃ a, True ∧ Mem (part V) a (s (e y)) ∧ f.holds (All V) t (Fin.cons a s)) ↔ _
    simp only [true_and,h,bump_eq,EdgeCode.Sat,bounded,bel,Formula.Real,
      update_self,update_of_ne ne.symm,comp_apply,Mem]

theorem asForm (p : Code K r) (e : ℕ → Fin m) :
    ∃ f : Form (K+1) r m, ∀ {B : Base} (t : Oracle K r B) (s : Vec B.V m),
      f.holds (All B.V) (slice t) s ↔ p.eval t (s ∘ e) := by
  induction p generalizing m with
  | basic p a u =>
    obtain ⟨f,h⟩ := matrixForm (K+1) r a (e ∘ u)
    exact ⟨f,fun t s => h (slice t) s⟩
  | read i u x => exact ⟨.row i (e ∘ u) (e x),fun _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨f,h⟩ := ih e
    exact ⟨.neg f,fun t s => not_congr (h t s)⟩
  | both _ _ ih jh =>
    obtain ⟨f,h⟩ := ih e
    obtain ⟨g,l⟩ := jh e
    exact ⟨.and f g,fun t s => and_congr (h t s) (l t s)⟩
  | ex p ih =>
    obtain ⟨f,h⟩ := ih (HeadClock.OldDef.Hist.cons 0 (Fin.succ ∘ e))
    refine ⟨.ex f,?_⟩
    intro B t s
    refine exists_congr fun y => (and_iff_right trivial).trans ((h t _).trans ?_)
    have a : (Fin.cons y s ∘ HeadClock.OldDef.Hist.cons 0 (Fin.succ ∘ e)) =
        HeadClock.OldDef.Hist.cons y (s ∘ e) := by
      funext i
      cases i <;> rfl
    rw [a]
    rfl

/-- s 的前 K+1 位是键，再两位是数据和降列参数。 -/
def assign (v : Vec B.V (K+1)) (x z : Obj B) : Vec B.V (K+3) :=
  fun i => inputs (B:=B) v x z i.val

def clip (K i : ℕ) : Fin (K+3) := ⟨min i (K+2),by omega⟩

theorem assign_eq (v : Vec B.V (K+1)) (x z : Obj B) :
    assign v x z ∘ clip K = inputs v x z := by
  funext i
  by_cases h : i ≤ K+2
  · simp [assign,clip,min_eq_left h]
  simp [assign,clip,min_eq_right (show K+2 ≤ i by omega),inputs,
    show ¬i < K+1 by omega,show i ≠ K+1 by omega]

theorem assign_in {a x z : Obj B} {v : Vec B.V (K+1)} (b : Within a v)
    (c : Dom a x) (d : Dom a z) : Within a (assign v x z) := by
  intro i
  simp only [assign,inputs]
  split
  · apply b
  split <;> assumption

/-- 先消去掩蔽，整表在全域上的方程有统一的有限元公式，非法键也在式内。 -/
theorem fixedForms (P : Tables K r) :
    ∃ f : Fin r → Form (K+1) r (K+3), ∀ {B : Base} (T : Oracle K r B) z,
      Solves P z T ↔ ∀ i v x, slice T i v x ↔
        (f i).holds (All B.V) (slice T) (assign v x z) := by
  obtain ⟨q,h⟩ := equations P
  choose f hf using fun i => asForm (q i) (clip K)
  refine ⟨f,?_⟩
  intro B T z
  rw [h]
  refine forall_congr' fun i => forall_congr' fun v => forall_congr' fun x => ?_
  rw [hf,assign_eq]
  have e : inputs (B:=B) v x z ∘ Fin.val = v := by
    funext j
    simp only [comp_apply,inputs,dif_pos j.isLt]
  change ((∃ t, digits B t = inputs v x z ∘ Fin.val ∧ T i t (inputs v x z (K+1))) ↔ _) ↔ _
  rw [e,show inputs v x z (K+1) = x by simp [inputs]]
  rfl

/-- 在一个任意高的旧层上，所有整表方程及独立给定的有限族同时反射。
这里保留的是原表在小域的限制，尚未把它们编成旧集合。 -/
theorem joint (P : Tables K r) :
    ∃ f : Fin r → Form (K+1) r (K+3), ∀ {B : Base} (b : Ready B)
      (T : Obj B → Oracle K r B) (z : Obj B), Stored B T → Solves P z (T z) →
      ∀ {I : Type} [Fintype I] {m : I → ℕ} (q : ∀ i, Form (K+1) r (m i))
        (s : HullClosure.Cut B.H), ∃ δ, s < δ ∧
          let a := b.fuse.level δ
          Dom a z ∧ (∀ i v x, Within a v → Dom a x →
            (slice (T z) i v x ↔ (f i).holds (Dom a) (slice (T z)) (assign v x z))) ∧
          ∀ i u, Within a u → ((q i).holds (All B.V) (slice (T z)) u ↔
            (q i).holds (Dom a) (slice (T z)) u) := by
  obtain ⟨f,eq⟩ := fixedForms P
  refine ⟨f,?_⟩
  intro B b T z st sol I _ m q s
  have ext := readable st z
  obtain ⟨u,w⟩ := b.fuse.above z
  have cf := Club.finite (fun i => Form.reflect b.fuse ext (f i))
  have cq := Club.finite (fun i => Form.reflect b.fuse ext (q i))
  obtain ⟨δ,l,h,t⟩ := (cf.both cq).above b.fuse (max s u)
  have a := b.fuse.mono ((le_max_right s u).trans l.le) w
  refine ⟨δ,(le_max_left s u).trans_lt l,a,?_,t⟩
  intro i v x mv mx
  exact ((eq _ _).mp sol i v x).trans (h i _ (assign_in mv mx a))

end R5HighUp
