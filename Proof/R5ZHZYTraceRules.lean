import OneYTruth.BareGap.Supply
import OneYTruth.BareGap.Restriction
import R5HighFuseSolve

/-! 每块一个固定公式。查询的第一坐标为块号，第二坐标只接受旧序数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}

abbrev Rules (r : ℕ) := Program 1 r
abbrev Tab (H : HeadData V) (r : ℕ) := Fin r → O H → Old V → Prop
abbrev Time (H : HeadData V) (r : ℕ) := Fin r ×ₗ O H
abbrev atTime (i : Fin r) (q : O H) : Time H r := toLex (i,q)
abbrev vec (q : O H) : Vec V 1 := fun _ => obj H q

def spread (T : Tab H r) : Tables V 1 r :=
  fun i s x => ∃ q, obj H q = s 0 ∧ T i q x

theorem spread_at (T : Tab H r) (i : Fin r) (q : O H) (x : Old V) :
    spread T i (vec q) x ↔ T i q x := by simp [spread,vec,(obj_inj H).eq_iff]

theorem prev_one (s t : Vec V 1) : Prev s t ↔ Mem (part V) (s 0) (t 0) := by
  constructor
  · rintro ⟨i,_,m⟩
    rwa [Subsingleton.elim i 0] at m
  exact fun h => ⟨0,fun _ l => (Fin.not_lt_zero _ l).elim,h⟩

noncomputable def clause (f : Rules r) (z : Old V) (T : Tab H r) (i : Fin r)
    (q : O H) (x : Old V) :=
  (f i).holds (All V) (mask (spread T) i (vec q)) (input (vec q) x z)

def Solves (f : Rules r) (z : Old V) (T : Tab H r) :=
  ∀ i q x, T i q x ↔ clause f z T i q x

theorem locality {T S : Tab H r} {i : Fin r} {q : O H} (f : Rules r) (z x : Old V)
    (earlier : ∀ j y, atTime j y < atTime i q → ∀ a, T j y a ↔ S j y a) :
    clause f z T i q x ↔ clause f z S i q x := by
  have eq : mask (spread T) i (vec q) = mask (spread S) i (vec q) := by
    funext j s a
    apply propext
    refine and_congr_right fun m => exists_congr fun y => and_congr_right fun e => ?_
    apply earlier
    apply Prod.Lex.lt_iff.mpr
    rcases (show idx i j ≤ i from Nat.le_of_lt_succ j.isLt).lt_or_eq with l|l
    · exact .inl l
    refine .inr ⟨l,?_⟩
    change y < q
    rw [HeadClock.lt_iff, e]
    exact (prev_one _ _).mp (m l)
  unfold clause
  rw [eq]

structure Labels (V : ℕ → U → U → Prop) (r : ℕ) where
  tag : Fin r → Old V
  inj : Injective tag

theorem labels (H : HeadData V) (r : ℕ) : Nonempty (Labels V r) := by
  let a : ℕ → O H := fun n => (HeadClock.next H)^[n] (HeadClock.zero H)
  have l : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    unfold a
    rw [iterate_succ_apply']
    exact lt_next _ _
  exact ⟨⟨fun i => obj H (a i.val),fun _ _ h => Fin.ext (l.injective (obj_inj H h))⟩⟩

structure Job (H : HeadData V) (r : ℕ) where
  names : Labels V r
  f : Rules r
  z : Old V

namespace Job
variable (J : Job H r)

def Code (w : U) (i : Fin r) (q : O H) (x : Old V) := ∃ p : Old V,
  Graph.Pair V w (J.names.tag i).val p.val ∧ Graph.Pair V p.val (mark q) x.val

theorem space (i : Fin r) (q : O H) (x : Old V) : ∃ w : Old V, J.Code w.val i q x := by
  obtain ⟨p,e⟩ := Image.pair H.model (obj H q) x
  obtain ⟨w,h⟩ := Image.pair H.model (J.names.tag i) p
  exact ⟨w,p,(Image.pair_part H _ _ _).mp h,(Image.pair_part H _ _ _).mp e⟩

theorem single {i j : Fin r} {q y : O H} {x a : Old V} {w : U}
    (h : J.Code w i q x) (k : J.Code w j y a) : i = j ∧ q = y ∧ x = a := by
  obtain ⟨p,e,b⟩ := h
  obtain ⟨t,m,d⟩ := k
  obtain ⟨l,u⟩ := e.injective m
  obtain rfl : p = t := Subtype.ext u
  exact ⟨J.names.inj (Subtype.ext l),mark_inj (b.injective d).1,Subtype.ext (b.injective d).2⟩

def read (g : U) : Tab H r := fun i q x => ∃ w, Mem V w g ∧ J.Code w i q x

def Pass (g : U) (i : Fin r) (q : O H) := ∀ j y, atTime j y ≤ atTime i q →
  ∀ x, J.read g j y x ↔ clause J.f J.z (J.read g) j y x

def Has (u : U) (i : Fin r) (q : O H) := ∃ g, Mem V g u ∧ J.Pass g i q

def pool (u : U) : Tab H r := fun i q x =>
  ∃ g, Mem V g u ∧ J.Pass g i q ∧ J.read g i q x

def Write (i : Fin r) (q : O H) (u w : U) := ∃ j y, atTime j y ≤ atTime i q ∧
  ∃ x, J.Code w j y x ∧ clause J.f J.z (J.pool u) j y x

theorem lift {u v : U} {i : Fin r} {q : O H} (a : J.Has u i q)
    (b : ∀ w, Mem V w u → Mem V w v) : J.Has v i q := by
  obtain ⟨g,m,p⟩ := a
  exact ⟨g,b _ m,p⟩
end Job
end R5ZHZYTrace
