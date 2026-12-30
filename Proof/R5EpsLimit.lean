import R5EpsRun
/-! ε 后继和 ε 极限的双侧语法分界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}

def Limit (o : Ordinal.{0}) := 1 < o ∧ ω ^ o = o ∧ ∀ a, a < o → epsilonAbove a < o

def LastY (w : List ℕ) := Deep w ∧ w.getLast? ≠ some 4

def LastB (f : Forest) := Level.RawClean f ∧ (.snoc .nil 1 .nil) ∉ (R4Validity.enc f).columns.tail ∧
  (R4Validity.enc f).columns.getLast? ≠ some (.snoc (.snoc .nil 1 .nil) 1 .nil)
instance (w : List ℕ) : Decidable (LastY w) := by unfold LastY;infer_instance
instance (f : Forest) : Decidable (LastB f) := by unfold LastB;infer_instance

theorem last_four (m : Inner K (raw s x)) (d : Deep s.val.val) (h : s.val.val.getLast? = some 4) :
    ∃ t y, Inner K (raw t y) ∧ Deep t.val.val ∧ raw s x = four (raw t y) ∧ R x = epsilonAbove (R y) := by
  obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp h
  have l : 2 < w.length := by
    have l : 2 < s.val.val.length := (Figure.Gate.Zero.lower m.1).1
    rw [e,List.length_append,List.length_singleton] at l
    have u : Figure.Affine.num s.val.val 2 = 2 := (Figure.Gate.Zero.lower m.1).2.1
    by_contra! v
    rw [e,Figure.Affine.num,show (2:ℕ) = w.length by omega,List.getElem?_concat_length] at u
    change 4 = w.length at u;omega
  obtain ⟨t,y,b,f,z⟩ := Figure.Gate.Zero.prefix_short m.1 l (by rw [e,List.length_append];omega)
  rw [e,List.take_left] at f
  have a := (Beyond.inner b).mpr (z.trans_lt ((Beyond.inner m.1).mp m))
  have v : Deep t.val.val := by
    rw [Deep,Clean,f];rw [Deep,Clean,e,List.drop_append_of_le_length l] at d
    exact ⟨fun i => d.1 (List.mem_append_left _ i),fun i => d.2 (List.mem_append_left _ i)⟩
  have r := cert a v
  have g : s.val.val = (four (raw t y)).1 := by rw [e,← f];rfl
  have u : raw s x = four (raw t y) := Prod.ext g ((m.1.1.equal r.top).mp g)
  obtain ⟨_,_,k⟩ := door r
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (u.trans k.eq)
  exact ⟨_,_,a,v,u,k.rank⟩

theorem predecessor (h : 1 < o) (d : ω ^ o = o) (k : ¬ Limit o) :
    ∃ a, Base a ∧ a < o ∧ epsilonAbove a = o := by
  obtain ⟨b,j⟩ := not_forall.mp (show ¬ ∀ b, b < o → epsilonAbove b < o from fun r => k ⟨h,d,r⟩)
  obtain ⟨l,t⟩ := Classical.not_imp.mp j
  have e := (epsilonAbove_le l d).antisymm (le_of_not_gt t)
  rcases lt_or_ge b 1 with m|m
  · exact ⟨1,.inl rfl,h,(epsilonAbove_le h d).antisymm (e.symm.trans_le
      (epsilonAbove_le (m.trans (epsilonAbove_lt _)) (epsilonAbove_fixed _)))⟩
  by_cases u : Base b
  · exact ⟨b,u,l,e⟩
  obtain ⟨a,v,z,w⟩ := bracket (zero_lt_one.trans_le m) u
  exact ⟨_,v,z.trans l,(epsilonAbove_le (z.trans l) d).antisymm
    (e.symm.trans_le (epsilonAbove_le w (epsilonAbove_fixed _)))⟩

theorem limit_iff (m : Inner K (raw s x)) (h : 1 < R x) : LastY s.val.val ↔ Limit (R x) := by
  constructor
  · rintro ⟨d,r⟩
    have b := ((deep m).mp d).resolve_left h.ne'
    by_contra k
    obtain ⟨a,t,l,e⟩ := predecessor h b k
    obtain ⟨v,z,rfl,f⟩ := Short.exists K t.pos (l.trans ((Figure.Nest.rank_lt _ _).mpr m.1.2))
    have u := (Beyond.inner f).mpr (l.trans ((Beyond.inner m.1).mp m))
    have y := cert u ((deep u).mpr t)
    obtain ⟨_,_,j⟩ := door y
    obtain rfl := Figure.Gate.Anchor.eq_rank (j.rank.trans e)
    have w : s.val.val = (four (raw v z)).1 := (m.1.1.equal y.top).mpr (by rw [j.eq];rfl)
    exact r (by simp [w,four])
  intro k
  have d := (deep m).mpr (.inr k.2.1)
  refine ⟨d,fun t => ?_⟩
  obtain ⟨_,_,_,_,_,e⟩ := last_four m d t
  exact (k.2.2 _ ((epsilonAbove_lt _).trans_eq e.symm)).ne e.symm

theorem last_iff (m : Inner K (raw s x)) : LastY s.val.val ↔ LastB x.val.val := by
  have e : LastB x.val.val ↔ DeepB x ∧ (code x).columns.getLast? ≠ some duo := by
    rw [LastB,Level.clean,DeepB,and_assoc]
    apply and_congr_right;intro h
    change (bare 1 ∉ (code x).columns.tail ∧ _) ↔ _
    refine and_congr ⟨fun u _ t => ⟨fun v => h.2 (v ▸ t),fun v => u (v ▸ t)⟩,?_⟩ Iff.rfl
    intro t u;exact (t _ u).2 rfl
  rw [LastY,e,← agree m]
  apply and_congr_right;intro d
  constructor
  · intro r v
    obtain ⟨a,b⟩ := List.getLast?_eq_some_iff.mp v
    have k := (agree m).mp d
    have l : a ≠ [] := by
      obtain ⟨cs,j⟩ := k.1.1
      intro u;rw [u,j,List.nil_append] at b;cases b
    let z := TBMS.Native.Expr.ofColumns a
    have f : z.columns = a := TBMSY.Band.list_columns _
    obtain ⟨y,u,w⟩ := R5PointAnchor.of_path (x:=x) (b:=z)
      (R4Prefix.columns (R5PointAnchor.gen x) ⟨[duo],by rw [f,b]⟩)
    have v0 : (code y).columns = a := by rw [u,f]
    have g : DeepB y := by
      rw [DeepB,Ordinary.Clean,v0]
      obtain ⟨⟨⟨cs,t⟩,_⟩,j⟩ := k
      rw [b,List.tail_append_of_ne_nil l] at j
      refine ⟨⟨?_,fun h => (j _ (List.mem_append_left _ h)).1 rfl⟩,fun _ h => j _ (List.mem_append_left _ h)⟩
      rw [b] at t
      cases a with
      | nil => contradiction
      | cons c a => rw [List.cons_append] at t;exact ⟨_,by rw [(List.cons.inj t).1]⟩
    obtain ⟨t,j,_⟩ := Figure.Gate.represent (Ordinary.positive g.1) (w.trans_lt ((Figure.Nest.rank_lt _ _).mpr m.1.2))
    have z' := (Beyond.inner j).mpr (w.trans_lt ((Beyond.inner m.1).mp m))
    have o := cert z' ((agree z').mpr g)
    obtain ⟨_,_,p⟩ := door o
    have eq : code x = (code y).snoc duo := TBMSY.BTBMS.NER.Raw.Scope.cols_inj (by rw [b,TBMS.Native.Expr.columns,v0])
    obtain rfl := R5PointAnchor.code_inj (eq.trans p.col.symm)
    have h : s.val.val = (four (raw t y)).1 := (m.1.1.equal o.top).mpr (by rw [p.eq];rfl)
    exact r (by simp [h,four])
  intro r k
  obtain ⟨_,_,b,c,f,_⟩ := last_four m d k
  obtain ⟨_,_,p⟩ := door (cert b c)
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (f.trans p.eq)
  exact r (by simp [p.col,TBMS.Native.Expr.columns])

end R5Global.Layers.Eps
