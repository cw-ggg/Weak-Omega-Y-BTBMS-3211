import R5BeyondFull
/-! 将末 8、末 9 和跌落后的短指标一并植入高层。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Figure.Gate.Fall (Shape)
open Figure.Gate.Fall.Side (weak ordinary)
theorem graphY : (weak.inner K w).map Prod.snd = some f ↔ Shape K true (w,f) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,y⟩,h,rfl⟩
    obtain ⟨a,e⟩ := (weak.inner_iff _ _ _).mp h
    change v = w at e;subst v;exact a
  exact fun h => ⟨_,(weak.inner_iff _ _ _).mpr ⟨h,rfl⟩,rfl⟩

theorem graphB : (ordinary.inner K f).map Prod.fst = some w ↔ Shape K true (w,f) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,y⟩,h,rfl⟩
    obtain ⟨a,e⟩ := (ordinary.inner_iff _ _ _).mp h
    change y = f at e;subst y;exact a
  exact fun h => ⟨_,(ordinary.inner_iff _ _ _).mpr ⟨h,rfl⟩,rfl⟩

def reader : Layers.Reader where
  readY K w := (weak.inner K w).map Prod.snd
  readB K f := (ordinary.inner K f).map Prod.fst
  inverse _ _ _ := graphY.trans graphB.symm
  sound := fun h => Higher.local_short (graphY.mp h).short

def point (q : ℕ → Data) (h : ∀ k, Local k (q k)) : Reader where
  readY k u := if u = (q k).1 then some (q k).2 else none
  readB k f := if f = (q k).2 then some (q k).1 else none
  inverse k u f := by
    by_cases m : u = (q k).1 <;> by_cases n : f = (q k).2 <;> simp_all [eq_comm]
  sound := by
    intro k w f e;split at e
    · next u => rw [u,← Option.some.inj e];exact h k
    contradiction

def eightAt (K : ℕ) : Data := (Ladder.word 8 K,Ladder.top 8 K)
def nineAt (K : ℕ) : Data := (Ladder.word 9 K,Nine.ordinary K .mother)
noncomputable abbrev N (K : ℕ) := R (Ord.peak (K+1))

theorem eight_raw (K : ℕ) : eightAt K = raw (eight (K+1)) (Ord.V (K+1) 2) :=
  Prod.ext (high_val (by omega : 1 ≤ 8 ∧ 8 ≤ K+1+9)).symm (Higher.height K).symm

theorem nine_raw (K : ℕ) : nineAt K = raw (R5Series.nine (K+1)) (Ord.peak (K+1)) :=
  Prod.ext (Nine.value K).symm (Nine.b_eq K .mother).symm

theorem eight_here (K : ℕ) : Local K (eightAt K) := by rw [eight_raw];exact Higher.eight_local _

theorem gap_nine (K : ℕ) : Higher.M K < N K ∧ N K < Y K := by
  rw [N,← nine_eq]
  refine ⟨nine_strict K 2,?_⟩
  rw [Y,R5Global.less,Nine.value,R5PointWeak.y_values];exact .cons (.cons (.rel (by decide : 2 < 3)))

theorem fixed_nine (K : ℕ) : ω ^ N K = N K := by
  rw [N,Ord.peakSup];exact fixed_sup (fun n => Ord.Vfixed _ (n+1))

theorem nine_here (K : ℕ) : Local K (nineAt K) := by
  rw [nine_raw];refine ⟨_,_,rfl,?_⟩
  have d : Level.root K < J K := by
    change rho (OmegaY.PTO.root (K+2)) < _
    rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];exact .cons (.cons .nil)
  have u := d.trans ((Higher.aboveJ K).trans (gap_nine K).1)
  have c : IsPrincipal (· + ·) (N K) := by rw [← fixed_nine K];exact isPrincipal_add_omega0_opow _
  rw [nine_eq,Power.power_eq (fixed (K:=K+2) (by omega)),c.add_eq_right u]
  exact (fixed_nine K).symm

def edges := (lift (point eightAt eight_here)).merge (lift (point nineAt nine_here))

def extra := edges.merge ((lift reader).merge R5Translator.falls)

def source := Higher.source.merge extra

def sums := run source

theorem old_sums (a : Higher.Hit Higher.sums p) : Higher.Success sums p := by
  have u := Higher.old Higher.source extra (p:=p) ((Higher.graph _ _ _).mp a)
  exact pair _ (extend _ ((Higher.graph _ _ _).mp u.1))

theorem outer (a : Shape K false p) : Range source p :=
  base _ ((Translation.merge_iff _ _ _ _).mpr (.inr ((Translation.merge_iff _ _ _ _).mpr
    (.inr ((Translation.merge_iff _ _ _ _).mpr (.inr a.pair.1))))))

theorem raised (a : Shape K true p) : Range source (send K p) := by
  apply base
  exact (Translation.merge_iff _ _ _ _).mpr (.inr ((Translation.merge_iff _ _ _ _).mpr
    (.inr ((Translation.merge_iff _ _ _ _).mpr (.inl ((fwd reader).mpr
      ⟨_,_,rfl,Higher.short_lt a.short,graphY.mpr a⟩))))))

end R5Global.Layers.Beyond
