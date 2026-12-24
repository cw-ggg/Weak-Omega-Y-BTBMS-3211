import R5WWindowsInternal
import R5WWindowsInduction

/-! 首后继层只给一个无时标的上界族。允许各递增列在同一记录上有不同终值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}
  {p : Num V → Set.Iio t} {Q : Num V → Old V → Prop}

def Meets (ds : List (Stream H)) (z : Old V) := ∃ d ∈ ds, ∃ i, Mem (part V) (d.seq i) z

/-- 不供给样本下标与行的对应。仅对可严格延长的非空旧集要求交点。 -/
def Envelope (M : Thin.Model true (n+1) V) (d : Num V → Old V) :=
  letI := numOrder M.toHeadData
  ∃ (N : Num V) (B : PacketTower.Data M.toHeadData (n+2) N) (j x : U),
    Levels.Through V B.c j ∧ Levels.Before V M.height j ∧ Mem V x (B.L j) ∧
    (∀ i, ∃ k, i ≤ k ∧ Mem V (d k).val x) ∧
    ∃ hit : Old V → Prop,
      ((∃ ds : List (Stream M.toHeadData), hit = Meets ds) ∨ (∃ d : Batch M.toHeadData, hit = d.hits)) ∧
      ∀ z : Old V, Rising z → (∀ y, Mem (part V) y z → Mem V y.val x) → hit z

theorem thin_of_filter {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData)
    (arith : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (f : ∀ b d, Losses b Q d → Envelope M d) : ThinRows M.toHeadData Q := by
  let H := M.toHeadData
  letI := numOrder H
  intro b d u rows incl
  obtain ⟨_,B,_,x,mj,sj,mx,h,hit,method,meet⟩ := f b d rows
  obtain ⟨v,t,l⟩ := bare_trace M B mj sj mx u
  obtain ⟨w,r⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => u) 6 v) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at r
  refine ⟨w,fun y my => ((r y).mp my).1,fun i => ?_,?_⟩
  · obtain ⟨k,e,q⟩ := h i
    exact ⟨k,e,(r _).mpr ⟨incl k,t _ (incl k) q⟩⟩
  by_contra fail
  have need (z) (s : Sub z w) (a : Rising z) := meet z a (fun y my => l _ ((r _).mp (s y my)).2)
  rcases method with ⟨ds,rfl⟩|⟨D,rfl⟩
  · obtain ⟨z,sub,a,out⟩ := obstruction fail ds
    obtain ⟨e,m,i,k⟩ := need z sub a
    exact out e m i k
  obtain ⟨z,sub,a,out⟩ := obstruction_internal names arith fail D
  exact out (need z sub a)

theorem ready_of_filter (mono : letI := numOrder M.toHeadData; Monotone p)
    (f : ∀ b d, Losses b (Bit P g p) d → Envelope M d) : Ready P g p :=
  .inr ⟨mono,thin_of_filter P.names P.h f⟩

/-- 定价段的共尾采样由实际时钟抽取，不另行要求给出采样函数。 -/
theorem paid_of_filter (run : P.run g)
    (f : ∀ u, (∃ x, u = paid F x false) ∨ u = last F →
      Nonempty (Set.Iio u) → (∀ i, i < u → ∃ l, i < l ∧ l < u) →
      ¬ Wide M.toHeadData (events F D) u →
      ∀ r : Num V → Set.Iio u, (letI := numOrder M.toHeadData; Monotone r) →
      ReadableAt D r → Cofinal M.toHeadData r →
      ∀ b d, Losses b (Bit P g r) d → Envelope M d) : Paid P g := by
  intro u l ne many small
  obtain ⟨r,m,a,c,_⟩ := R5WLimits.probe run ne many small
  exact ⟨r,a,c,ready_of_filter m (f u l ne many small r m a c)⟩
end R5WWindows
