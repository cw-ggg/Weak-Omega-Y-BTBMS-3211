import R5ZHZYTraceWindow
import R5ZHZYCover

/-! 直接生成 Scan 的三个旧图字段。实切及逐切判定由调用方提供。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock R5HighFuse R4Forest
open OneY.PairPTO.ACA Second R5WDescent R5WChoose R5WModelReview R5ZHZYCover
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  {T : Tab H r} {f : Rules r} {z : Old V} [LinearOrder K]
  {F : E → Fibre H K S} {A : Raw (Tests V)} {p : Ranking H}

section
variable [LinearOrder (Num V)] [OrderBot (Num V)]

def fixedBit (D : Tails (Num V) (Old V)) (p : Ranking H) (A : Raw (Tests V))
    (F : E → Fibre H K S) (a : Label H) (e : E) (n : Num V) (y : Old V) :=
  (greedy D p (F e) a).Reach H A n y ∨
    (¬(∃ v, (F e).candidate D a v) ∧ NatPlus.wObj H = y)

def mainBit (D : Tails (Num V) (Old V)) (p : Ranking H) (A : Raw (Tests V))
    (F : E → Fibre H K S) (e : E) (n : Num V) (y : Old V) :=
  (∃ a, (F e).leastBad D a ∧ (greedy D p (F e) a).Reach H A n y) ∨
    (¬(∃ a v, (F e).candidate D a v) ∧ NatPlus.wObj H = y)
end

theorem Run.choices (run : Run f z T) (h : letI := numOrder H; KeyDecode.Numbers A)
    (program : letI := numOrder H; letI := numBot (H:=H) h
      ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
        ∀ e a, Expressed T (Pairs H ((greedy D p (F e) a).Reach H A))) :
    Choice.Trace F p A h := by
  letI := numOrder H
  letI := numBot (H:=H) h
  intro D adm e a d eq
  exact run.graph (program D adm e a) eq

variable [LinearOrder E] {C : Events V E}
  {h : letI := numOrder H; KeyDecode.Numbers A}
  {D : letI := numOrder H; letI := numBot (H:=H) h; Tails (Num V) (Old V)}

theorem Run.main (run : Run f z T) (m : letI := numOrder H; letI := numBot (H:=H) h
    Panels T (mainBit D p A F)) :
    letI := numOrder H; letI := numBot (H:=H) h
    ∀ b d, (∀ e, (∃ a v, (F e).candidate D a v) → (F e).leastBad D (b e)) →
      R5WDescent.Readable C d → Output D p A F b d → ClosedAtLimits H d := by
  letI := numOrder H
  letI := numBot (H:=H) h
  intro b d low _ out
  refine run.closed m ?_
  intro e n y
  rw [out]
  refine or_congr ?_ (and_congr_left fun _ => not_congr ?_)
  · constructor
    · intro a
      obtain ⟨v,c,_⟩ := hit_bad h p (F e) (b e) y D ⟨n,a⟩
      exact ⟨_,low e ⟨_,v,c⟩,a⟩
    rintro ⟨a,s,g⟩
    obtain ⟨x,v,c,k⟩ := s.1
    have l := low e ⟨a,v,c⟩
    obtain ⟨w,r⟩ := l.1
    have eq := le_antisymm (s.2 _ w r) (l.2 a x ⟨v,c,k⟩)
    exact eq ▸ g
  constructor
  · exact fun ⟨v,c⟩ => ⟨_,v,c⟩
  intro nonempty
  obtain ⟨_,v,c,_⟩ := (low e nonempty).1
  exact ⟨v,c⟩

theorem Run.special (run : Run f z T) {kept : O H → E → Prop} {last : E}
    (m : letI := numOrder H; letI := numBot (H:=H) h
      ∀ a, kept a last → Panels T (fixedBit D p A F ↑a)) :
    letI := numOrder H; letI := numBot (H:=H) h
    ∀ a, kept a last → ∀ d, R5WDescent.Readable C d →
      Output D p A F (fun _ => ↑a) d → ClosedAtLimits H d := by
  letI := numOrder H
  letI := numBot (H:=H) h
  intro a k d _ out
  exact run.closed (m a k) out
end R5ZHZYTrace
